"""Build heavy numerical exclusions separately, with a resumable external budget.

Successful module oleans and a progress manifest are retained on any failure or
resource limit. Native computations are not accepted as theorem proofs.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import time


def process_snapshot():
    result = {}
    page_size = os.sysconf('SC_PAGE_SIZE')
    for path in Path('/proc').iterdir():
        if not path.name.isdecimal():
            continue
        try:
            fields = (path/'stat').read_text().rsplit(') ', 1)[1].split()
            result[int(path.name)] = (int(fields[1]), int(fields[21])*page_size)
        except (OSError, IndexError, ValueError):
            pass
    return result


def tree_rss(pid):
    snapshot = process_snapshot()
    family = {pid}
    while True:
        children = {child for child, (parent, _) in snapshot.items() if parent in family}
        expanded = family | children
        if expanded == family:
            break
        family = expanded
    family.add(os.getpid())
    return sum(snapshot.get(member, (0, 0))[1] for member in family)


def core_digest(root, source):
    """Include the imported repository sources in resume-cache invalidation."""
    seen = set()
    todo = [source]
    while todo:
        path = todo.pop()
        if path in seen or not path.is_file():
            continue
        seen.add(path)
        for module in re.findall(r'^import ([\w.]+)', path.read_text(), re.MULTILINE):
            dependency = root/(module.replace('.', '/')+'.lean')
            if dependency.is_file():
                todo.append(dependency)
    digest = sha256()
    for path in sorted(seen):
        digest.update(str(path.relative_to(root)).encode())
        digest.update(path.read_bytes())
    for name in ('lean-toolchain', 'lake-manifest.json'):
        path = root/name
        if path.is_file():
            digest.update(path.read_bytes())
    return digest.hexdigest()


def build(root, lake, seconds, memory_gib, manifest_path):
    directory = root/'proofs/LucysMoonlight'
    sources = [directory/'JointOrbit.lean',
               *sorted((directory/'NumericalExclusions').glob('Chunk*.lean')),
               directory/'NumericalExclusions.lean']
    if len(sources) != 35:
        raise ValueError('Expected the bridge, 33 chunks, and final theorem module')
    manifest_path.parent.mkdir(parents=True, exist_ok=True)
    prior = json.loads(manifest_path.read_text()) if manifest_path.exists() else {}
    progress = {'budget_seconds': seconds, 'budget_memory_gib': memory_gib,
                'modules': {}, 'status': 'running', 'elapsed_seconds': 0,
                'peak_process_tree_rss_bytes': 0}
    start = time.monotonic()
    ceiling = int(memory_gib*1024**3)
    chain = core_digest(root, sources[0])
    log_dir = manifest_path.parent/'numerical-exclusions-logs'
    log_dir.mkdir(exist_ok=True)

    def save():
        progress['elapsed_seconds'] = round(time.monotonic()-start, 3)
        temporary = manifest_path.with_suffix('.tmp')
        temporary.write_text(json.dumps(progress, indent=2)+'\n')
        temporary.replace(manifest_path)

    print(f'Budget: {seconds}s, {memory_gib} GiB across each compiler process tree', flush=True)
    for position, source in enumerate(sources, 1):
        relative = source.relative_to(root)
        name = str(relative)
        chain = sha256(chain.encode()+source.read_bytes()).hexdigest()
        output = root/'.lake/build/lib/lean'/relative.with_suffix('.olean')
        prior_module = prior.get('modules', {}).get(name, {})
        if prior_module.get('status') == 'complete' and prior_module.get('source_chain') == chain and output.is_file():
            progress['modules'][name] = prior_module
            print(f'[{position}/{len(sources)}] reused {relative}', flush=True)
            save()
            continue
        if time.monotonic()-start >= seconds:
            progress['status'] = 'time_limit'
            save()
            return 2
        output.parent.mkdir(parents=True, exist_ok=True)
        log_path = log_dir/(source.stem+'.log')
        module_start = time.monotonic()
        command = [lake, 'env', 'lean', '-s', '65536', '-j', '1',
                   '-o', str(output), str(relative)]
        print(f'[{position}/{len(sources)}] checking {relative}', flush=True)
        with log_path.open('w') as log:
            process = subprocess.Popen(command, cwd=root, stdout=log,
                                       stderr=subprocess.STDOUT, start_new_session=True)
            limit = None
            while process.poll() is None:
                rss = tree_rss(process.pid)
                progress['peak_process_tree_rss_bytes'] = max(progress['peak_process_tree_rss_bytes'], rss)
                if time.monotonic()-start >= seconds:
                    limit = 'time_limit'
                elif rss > ceiling:
                    limit = 'memory_limit'
                if limit:
                    try:
                        os.killpg(process.pid, signal.SIGTERM)
                    except ProcessLookupError:
                        pass
                    try:
                        process.wait(timeout=2)
                    except subprocess.TimeoutExpired:
                        os.killpg(process.pid, signal.SIGKILL)
                        process.wait()
                    break
                time.sleep(0.25)
        module = {'status': limit or ('complete' if process.returncode == 0 else 'error'),
                  'source_chain': chain, 'exit_code': process.returncode,
                  'elapsed_seconds': round(time.monotonic()-module_start, 3),
                  'log': str(log_path)}
        progress['modules'][name] = module
        if module['status'] != 'complete':
            progress['status'] = module['status']
            save()
            print(log_path.read_text()[-6000:], flush=True)
            print(json.dumps(progress), flush=True)
            return 2 if limit else 1
        save()
        print(f'  passed in {module["elapsed_seconds"]}s; completed oleans retained', flush=True)
    progress['status'] = 'complete'
    save()
    print((log_dir/'NumericalExclusions.log').read_text(), flush=True)
    print(json.dumps({key: value for key, value in progress.items() if key != 'modules'}), flush=True)
    return 0


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--seconds', type=float, default=600)
    parser.add_argument('--memory-gib', type=float, default=8)
    parser.add_argument('--manifest', type=Path)
    args = parser.parse_args()
    if not 0 < args.seconds <= 600 or not 0 < args.memory_gib <= 8:
        parser.error('Budget must be positive and at most 600 seconds / 8 GiB')
    root = Path(__file__).resolve().parents[2]
    manifest = args.manifest or root/'.lake/build/numerical-exclusions-progress.json'
    raise SystemExit(build(root, args.lake, args.seconds, args.memory_gib, manifest))
