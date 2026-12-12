"""Regenerate the two signed bounds on the fourth--fifth tie. Python 3, stdlib only.

Run from any directory: python check_exterior.py (or supply the path to the v5 ZIP).
The only input read from Lean is the sparse integer weak-duality witness table.
No result uses floating point, a linear program solver, or a Lean executable.
"""
import functools
import io
import itertools
import math
import re
import sys
import zipfile
from collections import Counter
from pathlib import Path

WEDGES = sorted(itertools.combinations(range(7), 4), key=lambda w: w[::-1])
REFERENCE = [int(w[0] ^ w[1] ^ w[2] ^ w[3] == 0) for w in WEDGES]
MONOMIALS = list(itertools.combinations_with_replacement(range(6), 4))
INDEX = {m: i for i, m in enumerate(MONOMIALS)}


def primitive(c):
    g = math.gcd(*c) or 1
    return tuple(v // g for v in c)


def check_witnesses(path):
    if Path(path).suffix == ".txt":
        tables = [Path(path).read_text(encoding="utf8")]
    else:
        with zipfile.ZipFile(path) as bundle, zipfile.ZipFile(io.BytesIO(bundle.read("lean-v5.zip"))) as z:
            files = sorted(n for n in z.namelist() if re.fullmatch(r"src/Rank7UpperSigned\d+\.lean", n))
            tables = [z.read(name).decode("utf-8") for name in files]
    pattern = re.compile(r"def obj(\d+) : Cert := ⟨#\[([-0-9,]+)\],(\d+),\[(.*?)\]⟩")
    extract_price = re.compile(r"\((\d+),(?:\(\.row \(\.(directed|triple|omitPair) ([0-6 ]+)\)\)|\.(n|v))\)")
    seen = {}
    for table in tables:
        for num, vector, den, prices in pattern.findall(table):
            cost = tuple(map(int, vector.split(",")))
            den = int(den)
            if len(cost) != 35 or den <= 0:
                raise ValueError(f"Bad cost or denominator in {num}")
            cap = 0
            total = [0] * 35
            entries = list(extract_price.finditer(prices))
            if ",".join(entry.group() for entry in entries) != prices:
                raise ValueError(f"Could not account for every price in {num}: {prices}")
            for entry in entries:
                value, typ, indices, ex = entry.groups()
                value = int(value)
                rows = list(map(int, indices.split())) if indices else []
                if typ == "directed" and len(rows) == 2 and rows[0] != rows[1]:
                    row = [int(rows[0] not in w and rows[1] in w) for w in WEDGES]
                    rhs = 2
                elif typ == "triple" and len(rows) == 3 and rows == sorted(set(rows)):
                    row = [int(all(i in w for i in rows)) for w in WEDGES]
                    rhs = 1
                elif typ == "omitPair" and len(rows) == 2 and rows[0] < rows[1]:
                    row = [int(all(i not in w for i in rows)) for w in WEDGES]
                    rhs = 1
                elif ex in {"n", "v"}:
                    row = [-(int(0 in w and 1 in w) + int(ex == "n" and 0 in w and 2 in w)) for w in WEDGES]
                    rhs = -4 if ex == "n" else -2
                else:
                    raise ValueError(f"Illegal packing row in {num}")
                total = [a + value * b for a, b in zip(total, row)]
                cap += value * rhs
            if any(den * a > b for a, b in zip(cost, total)) or cap > den * sum(a*b for a,b in zip(cost, REFERENCE)):
                raise ArithmeticError(f"Invalid weak-duality witness {num}")
            seen[int(num)] = primitive(cost)
    if set(seen) != set(range(286)):
        raise ValueError("The v5 witness table is incomplete")
    return set(seen.values())


# Each vector represents twice the named linear form in variables
# (h, k, 2q-b, b-c, c-d, d). Homogeneity permits b=1 afterwards.
h = (2, 0, 0, 0, 0, 0)
k = (0, 2, 0, 0, 0, 0)
q = (0, 0, 1, 1, 1, 1)
b = (0, 0, 0, 2, 2, 2)
c = (0, 0, 0, 0, 2, 2)
d = (0, 0, 0, 0, 0, 2)


def add(*forms):
    return tuple(map(sum, zip(*forms)))


def subtract(a, b):
    return tuple(x-y for x,y in zip(a,b))


X, Y, L = add(h,k,q), add(k,q), add(h,k,k,q,q,q)
alpha, beta, gamma = add(b,X), add(b,Y), add(b,q)
prob = [alpha, beta, gamma, b, b, c, d]


@functools.cache
def product(*forms):
    """126 coefficients of an ordered product of four linear forms."""
    result = [0] * len(INDEX)
    terms = [[(i,v) for i,v in enumerate(form) if v] for form in forms]
    for choice in itertools.product(*terms):
        idx = INDEX[tuple(sorted(i for i,_ in choice))]
        result[idx] += math.prod(a for _,a in choice)
    return result


def columns(single, lam, mu, half_tail, half_middle=False, floor=0, improve=False):
    # Difference 2*707*(F-B), F being corrected gain and B a linear bound.
    # Factors in product() are doubled, so all columns share a harmless factor 16.
    out = []
    for w in WEDGES:
        v = int(0 in w and 1 in w)
        other = int(0 in w and 2 in w)
        n = v + other
        x = -int({0,1,2}.issubset(w))  # gain of this cost is 1 - triple occupancy
        z = int(w == (1,2,3,4))
        twice_tail = n if half_tail else 2*v
        twice_middle = v if half_middle else 2*n
        twice_floor = (5*n, 4*v, 4*n+2*v)[floor]
        extra = (4*n+2*v-3*twice_middle-2*x) if improve else 0
        terms = []
        def put(coeff, *forms):
            if coeff:
                terms.append((coeff, product(*forms)))
        put(1414, *(prob[i] for i in w))
        for j in (1,2):
            if 0 in w and j in w:
                rest = [prob[i] for i in w if i != 0 and i != j]
                put(-2*lam,h,q,*rest)
                if j == 1:
                    put(-2*mu,k,X,*rest)
        put(400*z,gamma,h,d,subtract(b,c))
        put(-2*(707-lam)*n,c,d,h,q)
        put(-2*(707-mu)*v,k,X,d,d)
        put((707-mu)*twice_tail,k,X,subtract(b,d),subtract(c,d))
        if single:
            put(707*twice_middle,c,d,b,L)
            put(707*twice_floor,d,d,d,d)
            put(707*extra,d,d,d,q)
            put(1414*x,c,X,Y,q)
            put(-2*lam*x,c,h,q,add(Y,q))
            put(-2*mu*x,c,k,X,q)
        else:
            put(1414*n,c,d,b,h)
            put(4242*n,c,d,b,q)
            put(3535*n,c,d,b,b)
            put(1414*v,k,b,c,d)
        out.append([sum(a*pol[i] for a,pol in terms) for i in range(len(INDEX))])
    return zip(*out)


def main():
    default = Path(__file__).resolve().parents[1] / "output/zenodo-v3.1/rank-seven-reproduction-v5.zip"
    if not default.is_file():
        default=Path(__file__).resolve().parent / "checks/signed_witnesses.txt"
    supplied = check_witnesses(sys.argv[1] if len(sys.argv) > 1 else default)
    used = Counter()
    branches = 0
    for single, lam, mu, half_tail in itertools.product((False,True),(0,150),(0,175),(False,True)):
        layouts = itertools.product((False,True),range(3),(False,True)) if single else [(False,0,False)]
        for layout in layouts:
            branches += 1
            for m, cost in zip(MONOMIALS, columns(single,lam,mu,half_tail,*layout), strict=True):
                key = primitive(cost)
                if key not in supplied:
                    raise ArithmeticError(f"Missing cost witness for {single,lam,mu,half_tail,layout,m}: {key}")
                used[key] += 1
    if branches != 104 or sum(used.values()) != 104*126:
        raise ArithmeticError("Incomplete branch/monomial coverage")
    print(f"{branches} branches x {len(MONOMIALS)} monomials = {sum(used.values())} certified coefficient vectors")
    print(f"{len(used)} primitive objectives used, {len(supplied)} distinct primitive witnesses passed exact dual checks")


if __name__ == "__main__":
    main()
