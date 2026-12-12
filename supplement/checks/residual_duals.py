"""Direct coefficient proof of the rank-seven signed residual and fourth-gap drift.

Normal replay uses Python's standard library. --regenerate asks SciPy only for
candidate dual prices, which it immediately converts to fractions and checks.
Column labels here are binary labels 0,...,6.
"""
from fractions import Fraction
from functools import reduce
from itertools import combinations, permutations
from math import gcd, lcm
from operator import xor
from pathlib import Path
import argparse
import json

HERE=Path(__file__).resolve().parent
WEDGES=tuple(combinations(range(7),4))
REF=tuple(reduce(xor,I)==0 for I in WEDGES)
CASES=('lift_pos','lift_zero','highest_pos','highest_zero','highest_signed_prefix','middle_nonpos',
       'drift_0_0','drift_release_0','drift_0_release','drift_release_release',
       'drift_half_0','drift_0_half','drift_half_half')


class Poly(dict):
    """Polynomial in forward gaps by sorted tuple of indices."""
    def __add__(self,other):
        other=constant(other)
        result=Poly(self)
        for mon,value in other.items():
            result[mon]=result.get(mon,0)+value
            if not result[mon]: del result[mon]
        return result
    __radd__=__add__
    def __neg__(self):
        return Poly({m:-v for m,v in self.items()})
    def __sub__(self,other):
        return self+(-constant(other))
    def __rsub__(self,other):
        return constant(other)+(-self)
    def __mul__(self,other):
        other=constant(other)
        result=Poly()
        for m,v in self.items():
            for n,w in other.items():
                key=tuple(sorted(m+n))
                result[key]=result.get(key,0)+v*w
        return Poly({m:v for m,v in result.items() if v})
    __rmul__=__mul__
    def __pow__(self,power):
        value=constant(1)
        for _ in range(power): value=value*self
        return value


def constant(v):
    return v if isinstance(v,Poly) else Poly({():v}) if v else Poly()


def product(values):
    result=constant(1)
    for v in values: result=result*v
    return result


def objectives(case):
    h,k,q,p,u,l,d=[Poly({(i,):1}) for i in range(7)]
    c=d+l; b=c+u; a=b+p; gamma=a+q; beta=gamma+k; alpha=beta+h
    t=(alpha,beta,gamma,a,b,c,d)
    middle=(alpha-k,gamma,gamma,a,b,c,d)
    tied=(alpha-p,beta-p,gamma-p,b,b,c,d)
    X=h+k+q; Y=k+q; g=h*q; Delta=k*X; S=c*d
    D0=d*d-p*(a-c)-(b-d)*(c-d); length=h+2*k+3*q
    names={'0':0,'half':Fraction(1,2)}
    if case.startswith('drift_'):
        _,s1,s2=case.split('_')
        lam=g*(Fraction(150,707) if s1=='release' else names[s1])
        mu=Delta*(Fraction(175,707) if s2=='release' else names[s2])
        cubic=X*Y*q-lam*(Y+q)-mu*q
        bracket=(p*cubic+p**4+length*(p**3)+(g-lam)*p*(2*p+2*b-c-d)
                +(Delta-mu)*p*(p+b-c)+Y*q*p*(3*p+3*b-c-d))
    cols=[]
    for I in WEDGES:
        v=int(0 in I and 1 in I)
        n=v+int(0 in I and 2 in I)
        da=-t[I[-1]] if I[:3]==(0,1,2) else constant(0)
        e=-int(I==(0,1,2,3))
        def ext(weights): return product(weights[i] for i in I)
        def w(weights,i): return product(weights[j] for j in I if j not in (0,i)) if (0 in I and i in I) else constant(0)
        if case.startswith('lift_'):
            # All columns are gains against the reference. da is the column
            # coefficient for D_A and e the column coefficient for 1-w_0123.
            obj=ext(t)-ext(middle)-Delta*w(t,1)+k*q*(q+3*a-b-c-d)*da
            if case=='lift_pos': obj+=k*b*c*d*v
        elif case.startswith('highest_'):
            obj=w(t,1)+q*da
            if case=='highest_pos': obj-=D0*v
            if case=='highest_signed_prefix': obj-=d*d*v
        elif case=='middle_nonpos':
            obj=ext(middle)-S*g*n
        else:
            obj=(ext(t)-ext(tied)-lam*(w(t,1)+w(t,2)-w(tied,1)-w(tied,2))
                 -mu*(w(t,1)-w(tied,1))+bracket*e)
        cols.append(obj)
    all_mons=sorted(set().union(*(col.keys() for col in cols)))
    return {mon:tuple(col.get(mon,0) for col in cols) for mon in all_mons}


def physical_rows():
    rows=[]; caps=[]
    for ij in combinations(range(7),2):
        rows.append(tuple(int(not set(ij).intersection(I)) for I in WEDGES)); caps.append(1)
    for ijk in combinations(range(7),3):
        rows.append(tuple(int(set(ijk).issubset(I)) for I in WEDGES)); caps.append(1)
    for i,j in permutations(range(7),2):
        rows.append(tuple(int(i not in I and j in I) for I in WEDGES)); caps.append(2)
    v=tuple(int(0 in I and 1 in I) for I in WEDGES)
    n=tuple(a+int(0 in I and 2 in I) for a,I in zip(v,WEDGES))
    rows.extend([tuple(-i for i in v),v,n]); caps.extend([-2,2,4])
    return rows,caps


def primitive(cost):
    mult=reduce(lcm,(Fraction(v).denominator for v in cost),1)
    ints=tuple(int(v*mult) for v in cost)
    divisor=reduce(gcd,ints,0) or 1
    return tuple(v//divisor for v in ints)


def solve(rows,caps,allowed,cost):
    from scipy.optimize import linprog
    result=linprog([-a for a in cost],A_ub=[rows[i] for i in allowed],b_ub=[caps[i] for i in allowed],
                   bounds=(0,None),method='highs')
    if not result.success: return None
    cert={i:Fraction(float(-x)).limit_denominator(1_000_000) for i,x in zip(allowed,result.ineqlin.marginals) if abs(x)>1e-9}
    return cert


def validate(rows,caps,cost,cert):
    return (all(v>=0 for v in cert.values()) and
            sum(caps[i]*v for i,v in cert.items())<=sum(a*b for a,b in zip(cost,REF)) and
            all(sum(v*rows[i][j] for i,v in cert.items())>=a for j,a in enumerate(cost)))


def audit(regenerate):
    filename=HERE/'residual_duals.json'; rows,caps=physical_rows()
    db={} if regenerate else json.loads(filename.read_text(encoding='utf8'))
    visited=set(); failures=[]
    for case in CASES:
        signs={'lift_pos':(98,), 'lift_zero':(99,), 'highest_pos':(98,),
               'highest_zero':(99,), 'middle_nonpos':(100,)}.get(case,())
        goals=objectives(case); needing=0; failed=0
        for mon,raw in goals.items():
            cost=primitive(raw); allowed=tuple(range(98))+signs
            key=','.join(map(str,cost))
            if signs: key+='|'+','.join(map(str,signs))
            if regenerate and key not in db:
                cert=solve(rows,caps,range(98),cost)
                if cert is None or not validate(rows,caps,cost,cert):
                    cert=solve(rows,caps,allowed,cost)
                if cert is None or not validate(rows,caps,cost,cert):
                    failures.append((case,mon)); failed+=1; continue
                db[key]={str(i):str(v) for i,v in cert.items()}
            cert={int(i):Fraction(v) for i,v in db[key].items()}
            assert set(cert)<=set(allowed) and validate(rows,caps,cost,cert),(case,mon)
            needing+=any(i>=98 for i in cert); visited.add(key)
        print(case,len(goals),'coefficient vectors,',needing,'use sign,',failed,'unproved')
    if failures: raise ArithmeticError(failures)
    assert visited==set(db)
    if regenerate: filename.write_text(json.dumps(db,separators=(',',':'),sort_keys=True)+'\n',encoding='utf8')
    print(len(db),'distinct normalized vector/sign cases; each checked on all 35 wedges')


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--regenerate',action='store_true')
    audit(parser.parse_args().regenerate)

