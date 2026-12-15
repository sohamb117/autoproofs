"""Check the 18 disjoint pairs from the pinned Perminov formula and emit a Lean replay."""
import argparse
import hashlib
import math
import sys
from itertools import combinations, product
from pathlib import Path

import sympy

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from stabilizer_rank import first_scheme

DIGEST = "2e4a70d107754c0588d9e3325941f28778676a33d8fd8a946d3b763daea26945"
D_ROWS = [60,61,51,52,13,14,31,32,63,65,0,1,48,49,18,20,54,55]
Z_ROWS = [69,70,71,72,73,74,75,76,77,3,5,24,26,33,34,21,23,10,11,6,8,45,46,42,43,57,58]
ETA = (1,5,19)


def incidence(terms):
    sym = [(i,j) for i in range(3) for j in range(i,3)]
    d_rows, z_rows = [], []
    for c,a,b in terms:  # The control uses the cyclic axis (source B, source C, source A).
        v = [sum(a[3*i+j]*ETA[j] for j in range(3)) for i in range(3)]
        for i,j in combinations(range(3),2):
            d, z = [0]*18, [0]*27
            for s,w in [(i,v[j]),(j,-v[i])]:
                for k,l in product(range(3),repeat=2):
                    d[6*k+sym.index(tuple(sorted((s,l))))] += w*c[3*k+l]
                    z[9*s+3*k+l] += w*b[3*k+l]
            d_rows.append(d)
            z_rows.append(z)
    for s,l in product(range(3),repeat=2):
        row = [0]*27
        for k in range(3):
            row[9*s+3*k+l] = ETA[k]
        z_rows.append(row)
    return sympy.Matrix(d_rows)[D_ROWS,:], sympy.Matrix(z_rows)[Z_ROWS,:]


def table(name, data, width):
    # Closed kernel arithmetic extracts one packed row without repeatedly
    # normalizing a hundreds-of-elements Array literal.
    data = [int(x) for x in data]
    bias = max(0,-min(data))
    bits = max(1,(max(data)+bias).bit_length())
    out = [f"def {name}Row : Nat → Nat"]
    for i in range(0,len(data),width):
        row = sum((x+bias) << (bits*j) for j,x in enumerate(data[i:i+width]))
        out.append(f"  | {i//width} => {row}")
    out.append("  | _ => 0")
    out.append(f"def {name} (i : Nat) : Int := (({name}Row (i/{width}) >>> ((i%{width})*{bits})) % {1<<bits} : Nat) - ({bias} : Int)")
    return "\n".join(out)+"\n"


def nat_array(name, data):
    return f"def {name} : Array Nat := #[" + ",".join(map(str,data)) + "]\n"


def packed_rows(name, matrix, base):
    out = [f"def {name} : Nat → Int"]
    for i in range(matrix.rows):
        val = sum(int(matrix[i,j])*base**j for j in range(matrix.cols))
        out.append(f"  | {i} => {val}")
    out.append("  | _ => 0")
    return "\n".join(out)+"\n"


def witness(mat, scale, tag):
    whole = scale*mat
    assert all(x.is_Integer for x in whole)
    inv = whole.inv()
    den = math.lcm(*(int(x.q) for x in inv))
    back = den*inv
    assert whole*back == den*sympy.eye(mat.rows)
    maximum = max(abs(int(v)) for v in whole)
    inv_max = max(abs(int(v)) for v in back)
    base = 2*(mat.rows*maximum*inv_max+den)+1
    return (table("m"+tag,whole,mat.rows) + table("h"+tag,back,mat.rows) +
        packed_rows("packedH"+tag,back,base) +
        f"def scale{tag} : Int := {den}\ndef radix{tag} : Int := {base}\n" +
        f"def maxM{tag} : Int := {maximum}\ndef maxH{tag} : Int := {inv_max}\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path)
    parser.add_argument("--lean",type=Path)
    args = parser.parse_args()
    if hashlib.sha256(args.source.read_bytes()).hexdigest() != DIGEST:
        raise ValueError("expected the pinned 76eb8a06 source formula")
    terms = first_scheme(args.source)
    for x,y,p,q,r,s in product(range(3),repeat=6):
        value = sum(a[3*x+y]*b[3*p+q]*c[3*r+s] for a,b,c in terms)
        assert value == int(y==p and q==r and s==x)
    d,z = incidence(terms)
    dets = d.det(method="domain-ge"),z.det(method="domain-ge")
    assert dets == (2102692845120000000,4867628571924300000000000)
    dterms = {i//3 for i in D_ROWS}
    zterms = {i//3 for i in Z_ROWS if i<69}
    assert len(dterms)==len(zterms)==9 and dterms.isdisjoint(zterms)
    print("729 rational coefficients checked; D and Z determinants:", *dets)
    print("AC pairs:", sorted(dterms), "AB pairs:", sorted(zterms))
    if args.lean:
        data = ""
        for axis, tag, scale in [(0,"sa",2),(1,"sb",2),(2,"sc",1)]:
            entries = [scale*x for term in terms for x in term[axis]]
            assert all(x.denominator == 1 for x in entries)
            data += table(tag,entries,9)
        data += nat_array("dr",D_ROWS) + nat_array("zr",Z_ROWS)
        data += witness(d,4,"D") + witness(z,2,"Z")
        template = Path(__file__).with_name("Certificate.lean.in").read_text()
        args.lean.write_text(template.replace("-- INSERT DATA",data))


if __name__=="__main__":
    main()
