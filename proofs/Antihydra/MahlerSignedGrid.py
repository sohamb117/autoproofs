"""Emit certified nodal values for MahlerSignedScan.cpp (integer units 1e-8)."""
from fractions import Fraction as Q
from math import factorial, floor

GRID = 8192
UNIT = 10**8
PI = Q(3141592653589793, 10**15)
SQRT3 = Q(1732050807568877, 10**15)


def atan_bounds(n):
    """Alternating partial sums ending at indices 13 and 14 enclose atan(1/n)."""
    lo = sum(Q((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(14))
    return lo, lo + Q(1, 29*n**29)


def nodal_trig():
    # Machin's identity pi=16 atan(1/5)-4 atan(1/239).
    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    assert PI < 16*a-4*d and 16*b-4*c < PI+Q(1, 10**15)
    assert SQRT3**2 < 3 < (SQRT3+Q(1, 10**15))**2
    # Taylor approximants on [0,pi/4] have remainder < 1/21!.
    assert Q(1, factorial(21)) < Q(1, 10**19)
    octant = []
    for j in range(GRID//4+1):
        x = PI*j/GRID
        sine = sum(Q((-1)**k, factorial(2*k+1))*x**(2*k+1) for k in range(10))
        cosine = sum(Q((-1)**k, factorial(2*k))*x**(2*k) for k in range(11))
        octant.append((sine, cosine))
    return octant


def at_angle(octant, j):
    """Return sin(pi*j/GRID), cos(pi*j/GRID) with error < 2e-15 each."""
    quadrant, rem = divmod(j % (2*GRID), GRID//2)
    if 2*rem <= GRID//2:
        s, c = octant[rem]
    else:
        c, s = octant[GRID//2-rem]
    return ((s, c), (c, -s), (-s, -c), (-c, s))[quadrant]


def print_grid():
    octant = nodal_trig()
    c, d = (SQRT3-1)/2, Q(13, 10)*(SQRT3/2-Q(2, 3))
    for j in range(GRID+1):
        s1, c1 = at_angle(octant, j)
        s2, c2 = at_angle(octant, 2*j)
        # Coefficient and trig uncertainty total less than 1e-14 before rounding.
        half = c1 + Q(13, 10)*s1
        signed = c*c2 + d*s2
        print(floor(UNIT*half+Q(1, 2)), floor(UNIT*signed+Q(1, 2)))


def check(executable, grid_file, exponent):
    """Independently check all totals and crossings against a direct short orbit."""
    import re
    import subprocess
    from pathlib import Path
    from tempfile import TemporaryDirectory
    from mpmath import iv

    iv.dps = 45
    n, look = 1 << exponent, 96
    h, digits = 8, []
    for _ in range(n+look):
        digits.append(1-h%2)
        h = 3*h//2
    with TemporaryDirectory() as tmp:
        tape = bytearray(n//8+2)
        for i, e in enumerate(digits[:n+10]):
            tape[i//8] |= e << (i%8)
        filename = Path(tmp)/"tape"
        filename.write_bytes(tape)
        with open(grid_file) as grid:
            result = subprocess.check_output([executable,str(exponent),str(filename)],
                                             stdin=grid,text=True)
    lines = result.splitlines()
    bounds = [tuple(map(int,line.split()[1:])) for line in lines[2:4]]
    caps = []
    for line in lines[4:]:
        hit = re.fullmatch(r"(harmonic|signed) last above (-?\d+)\*n\+\((-?\d+)\) (\d+) (\d+)",line)
        assert hit, line
        caps.append((int(hit[1]=="signed"),*map(int,hit.groups()[1:])))
    totals = [iv.mpf(0),iv.mpf(0)]
    above = [0]*len(caps)
    weights = [2**j * 3**(look-1-j) for j in range(look)]
    c, d = (iv.sqrt(3)-1)/2, 13*(iv.sqrt(3)/2-iv.mpf(2)/3)/10
    for i in range(n):
        numerator = sum(w for w,e in zip(weights,digits[i:i+look]) if e)
        f = iv.mpf([numerator,numerator+2**look])/3**look
        angle = iv.pi*f
        totals[0] += UNIT*(-1)**digits[i]*(iv.cos(angle)+13*iv.sin(angle)/10)
        totals[1] += UNIT*(c*iv.cos(2*angle)+d*iv.sin(2*angle))
        for j,(idx,slope,intercept,_,_) in enumerate(caps):
            delta = totals[idx]-(slope*(i+1)+intercept)
            assert delta.a>0 or delta.b<0, (i,j)
            if delta.a>0:
                above[j] = i+1
    for (lo,hi),actual in zip(bounds,totals):
        assert lo<=actual.a and actual.b<=hi, (lo,hi,actual)
    for actual,(_,_,_,certain,possible) in zip(above,caps):
        assert certain<=actual<=possible
    print(f"Independent interval check passed for both sums and all {len(caps)} caps through {n}.")

if __name__ == "__main__":
    from argparse import ArgumentParser
    parser = ArgumentParser()
    parser.add_argument("--check",nargs=2,metavar=("EXECUTABLE","GRID_FILE"))
    parser.add_argument("--exponent",type=int,default=12,choices=range(3,17))
    args = parser.parse_args()
    if args.check:
        check(*args.check,args.exponent)
    else:
        print_grid()
