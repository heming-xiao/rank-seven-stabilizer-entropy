"""Exact coefficient certificate for the two exterior estimates at a tied middle."""
from fractions import Fraction as F
from itertools import combinations, permutations, combinations_with_replacement, product
from functools import cache, reduce
from operator import xor
from pathlib import Path
import json
import sys

# Variables are the nonnegative gaps h,q,p,b-c,c-d,d.
h,q,p,u,e,d=range(6)
b=(u,e,d)
c=(e,d)
a=(p,)+b
r=(q,)+a
spectrum=[(h,)+r,r,r,a,b,c,(d,)]
wedges=list(combinations(range(7),4))
reference=[reduce(xor,I)==0 for I in wedges]
cert_file=Path(__file__).with_name("shared_exterior_duals.json")

@cache
def expand(*forms):
    coeff={}
    for term in product(*forms):
        key=tuple(sorted(term))
        coeff[key]=coeff.get(key,0)+1
    return coeff

def objectives():
    rows={}
    for index,I in enumerate(wedges):
        coeff={}
        for v in [1,2]:
            if 0 in I and v in I:
                for mon,k in expand(*(spectrum[i] for i in I if i not in (0,v))).items():
                    coeff[mon]=coeff.get(mon,0)+k
                for mon,k in expand(c,(d,)).items():
                    coeff[mon]=coeff.get(mon,0)-k
        # coeff: W-cd*(edge incidences), whose physical minus reference equals -B.
        for mon,k in coeff.items():
            rows.setdefault(('probe',mon),[0]*35)[index]+=k
        # 2E+gB-2cdH*nu, as an objective difference from the ordered reference.
        for mon,k in expand(*(spectrum[i] for i in I)).items():
            rows.setdefault(('gain',mon),[0]*35)[index]+=2*k
        for mon,k in coeff.items():
            key=tuple(sorted((h,q)+mon))
            rows.setdefault(('gain',key),[0]*35)[index]-=k
        n=int(0 in I and 1 in I)+int(0 in I and 2 in I)
        terms=[(-2,(h,),(q,)),(2,b,(h,)),(6,b,(q,)),(5,b,b)]
        for weight,f1,f2 in terms:
            for mon,k in expand(c,(d,),f1,f2).items():
                rows.setdefault(('gain',mon),[0]*35)[index]+=weight*n*k
    return {key:val for key,val in rows.items() if any(val)}

def constraints():
    A=[]; cap=[]
    for edge in combinations(range(7),2):
        A.append([int(not set(edge).intersection(I)) for I in wedges]); cap.append(1)
    for tri in combinations(range(7),3):
        A.append([int(set(tri).issubset(I)) for I in wedges]); cap.append(1)
    for i,j in permutations(range(7),2):
        A.append([int(i not in I and j in I) for I in wedges]); cap.append(2)
    A.append([-int(0 in I and 1 in I)-int(0 in I and 2 in I) for I in wedges]); cap.append(-4)
    return A,cap

def run(regenerate=False):
    A,cap=constraints()
    records={} if regenerate else json.loads(cert_file.read_text(encoding="utf8"))
    count=0
    for (name,mon),obj in sorted(objectives().items()):
        key=name+'-'+''.join(map(str,mon))
        if regenerate:
            from scipy.optimize import linprog
            result=linprog([-v for v in obj],A_ub=A,b_ub=cap,bounds=(0,None),method='highs')
            assert result.success
            cert={i:F(float(-x)).limit_denominator(100_000) for i,x in enumerate(result.ineqlin.marginals) if abs(x)>1e-10}
            records[key]={str(i):str(x) for i,x in cert.items()}
        cert={int(i):F(v) for i,v in records[key].items()}
        ref=sum(v*m for v,m in zip(obj,reference))
        assert min(cert.values(),default=0)>=0
        assert sum(cap[i]*v for i,v in cert.items())<=ref,(key,'dual cost')
        assert all(sum(v*A[i][j] for i,v in cert.items())>=a for j,a in enumerate(obj)),(key,'column')
        count+=1
    assert count==len(records)
    if regenerate:
        cert_file.write_text(json.dumps(records,separators=(',',':'),sort_keys=True)+'\n',encoding="utf8")
    print(f'{count} nonzero coefficient objectives, {len(A)} inequalities, all rational duals verified.')

if __name__=='__main__':
    run('--regenerate' in sys.argv)

