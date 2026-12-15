"""Recover the explicit triples from Tomar's pinned certificate generator."""

import argparse
import re
import subprocess
import tempfile
from pathlib import Path


REVISION = 'ecc17abf9983c6b3f94d538a0374131e548f548a'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkout', type=Path, help='local clone of tejasvi/rank333-f2')
    repo = parser.parse_args().checkout.resolve()

    def git(*args):
        return subprocess.check_output(['git', '-C', repo, *args], text=True)

    def source(path):
        return git('show', f'{REVISION}:{path}')

    profile_dir = 'lean/E1G/'
    paths = [p for p in git('ls-tree', '-r', '--name-only', REVISION, profile_dir).splitlines()
             if p.startswith(profile_dir + 'ExtL479_') and p.endswith('.lean')]
    assert len(paths) == 10
    vt = int(re.search(r'def VT : Nat := 0x(\w+)', source(profile_dir + 'IP_l479cw.lean'))[1], 16)
    inputs = []
    certificates = []
    for path in paths:
        data = source(path)
        packed = int(re.search(r'def pl : Nat := (\d+)', data)[1])
        terms = [(vt >> (9 * ((packed >> (7 * i)) & 127))) & 511 for i in range(20)]
        inputs.append(','.join(map(str, terms)) + ' E:1,10')
        certificates.append(re.search(r'def cert : Nat := 0x(\w+)', data)[1])

    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        header = source('cpp/enum/gen7.h')
        signature = 'static void satw(const std::vector<Asg>& asg, Cert* c) {'
        assert header.count(signature) == 1
        observer = r"""
    for (const auto& e : asg) fprintf(stderr, "%d,%d,%d ", e.a, e.b, e.c);
    fprintf(stderr, "\n");
"""
        (tmp / 'gen7.h').write_text(header.replace(signature, signature + observer))
        (tmp / 'gen7c.cc').write_text(source('cpp/enum/gen7c.cc'))
        binary = tmp / 'gen7c'
        subprocess.run(['g++', '-std=c++17', '-O3', tmp / 'gen7c.cc', '-o', binary], check=True)
        run = subprocess.run([binary, '--sat'], input='\n'.join(inputs) + '\n',
                             text=True, capture_output=True, check=True)
    rows = [line.split() for line in run.stdout.splitlines()]
    assert len(rows) == len(paths)
    assert [row[0] for row in rows] == certificates
    assert [int(row[-1]) for row in rows] == [36, 36, 36, 216, 36, 36, 36, 36, 36, 36]
    triples = ''.join(line.rstrip() + '\n' for line in run.stderr.splitlines())
    assert triples == Path(__file__).with_name('representatives.txt').read_text()
    print('All ten certificate integers and all 540 explicit representatives reproduced.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without Python optimization so the checks execute.')
    main()
