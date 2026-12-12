"""Independent exact packing step in the nonpositive shared-excess branch."""
from fractions import Fraction
from pathlib import Path
import argparse
import json
from residual_duals import Poly, constant, product, WEDGES, primitive, physical_rows, solve, validate

def cases():
    h,k,q,p,u,l,d=[Poly({(i,):1}) for i in range(7)]
    c=d+l; b=c+u; a=b+p; gamma=a+q; beta=gamma+k; alpha=beta+h
    t=(alpha,beta,gamma,a,b,c,d)
    delta=k*(h+k+q); length=h+2*k+3*q
    lam=Fraction(125,707)*delta
    rho=Fraction(582,707)
    price=rho*delta*(d*d-p*p)-2*d**4-Fraction(2,5)*b*c*d*length
    cols=[]
    for I in WEDGES:
        v=int(0 in I and 1 in I)
        highest=product(t[i] for i in I if i not in (0,1)) if v else constant(0)
        cols.append(product(t[i] for i in I)-lam*highest-price*v)
    return {m:tuple(col.get(m,0) for col in cols) for m in sorted(set().union(*(col.keys() for col in cols)))}

def run(regenerate):
    filename=Path(__file__).with_name('axis_packing_duals.json')
    db={} if regenerate else json.loads(filename.read_text(encoding='utf8'))
    rows,caps=physical_rows()
    allowed=tuple(range(98))+(98,100)
    visited=set()
    for mon,raw in cases().items():
        cost=primitive(raw); key=','.join(map(str,cost))
        if regenerate and key not in db:
            cert=solve(rows,caps,allowed,cost)
            assert cert is not None and validate(rows,caps,cost,cert),mon
            db[key]={str(i):str(v) for i,v in cert.items()}
        cert={int(i):Fraction(v) for i,v in db[key].items()}
        assert set(cert)<=set(allowed) and validate(rows,caps,cost,cert),mon
        visited.add(key)
    assert visited==set(db)
    if regenerate: filename.write_text(json.dumps(db,separators=(',',':'),sort_keys=True)+'\n',encoding='utf8')
    print(f'{len(cases())} nonzero coefficients, {len(db)} distinct normalized costs, 35 columns checked per cost.')

if __name__=='__main__':
    opts=argparse.ArgumentParser()
    opts.add_argument('--regenerate',action='store_true')
    run(opts.parse_args().regenerate)

