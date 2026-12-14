"""Piecewise linear test and two inverse moments. The verifier uses only integers."""
from fractions import Fraction as F
from pathlib import Path
from itertools import product
import json, gzip
import numpy as np

OUT=Path(__file__).parent/'results'
W=[(i-j,3*j,(2-abs(i))*(2-abs(j))) for i,j in product(range(-1,2),repeat=2)]
C=10**6
SCALE=10**5
CAP=10**7
STEPS=14


def bounds(x,c,h,a,b):
    l=x+h+min(c*a,c*b)
    r=l+abs(c)*(b-a)
    return l,r


def extrema(g,R,a,b):
    # X=4Rx, U=Ru. The interpolated test g is affine on every unit segment in Rx.
    # All evaluations share the denominator 4R/M, where M is the number
    # of mesh intervals. Inactive states have zero test value.
    M=len(g)-1
    assert 1<=M<=R<=1000000 and R%M==0 and R<=a<b and 2*b<=3*R and b-a<=512
    assert g[-1]==0 and 1<=min(g[:-1]) and max(g)<=10**8
    H=4*(R//M)
    assert H<=4096
    def value(x):
        j,r=np.divmod(np.minimum(abs(x),4*R),H)
        y=np.array(g+[0],dtype=np.int64)
        return (H-r)*y[j]+r*y[j+1]
    X=np.arange(4*R+1,dtype=np.int64)
    left=4*value(X)
    rhs=np.zeros_like(X)
    bands=[]
    for c,h,w in W:
        lo,hi=bounds(0,c,h*R,a,b)
        # The breakpoints of g in this argument are integer multiples of R/M.
        vals=value(4*np.arange(lo,hi+4*R+1,dtype=np.int64))
        if hi>lo:vals=np.lib.stride_tricks.sliding_window_view(vals,hi-lo+1).min(axis=1)
        rhs+=w*vals
        bands.append((lo,hi,w))
    assert left[-1]==rhs[-1]==0
    if np.min(rhs[:-1])<=0:return None
    # The ratio is rounded up on the complete closed parameter cell.
    assert 4*H*10**8*C+16*H*10**8<2**63
    r=(left[:-1]*C+rhs[:-1]-1)//rhs[:-1]
    if np.max(r)>4*C:return None
    # On the last segment both affine comparison functions vanish at 1.
    r=np.maximum(r,np.r_[r[1:],r[-1]])
    return r,bands


def moment(R,rb,p,steps=STEPS):
    assert p in (1,2)
    r,bands=rb
    power=r.copy()
    assert 4**5*C*C+C<2**63
    for _ in range(p):
        power=(power*r+C-1)//C
    # Signed X-edges [-4R,4R). Reflect edges instead of vertices.
    # a[j] applies on the four edges with 4*j <= |X| < 4*(j+1).
    assert 16*4**5*C*CAP+160*CAP<2**63
    a=np.full(R,CAP,dtype=np.int64)
    best=None
    for itr in range(steps):
        vals=power*np.repeat(a,4)
        ext=np.r_[vals[::-1],vals]
        z=np.zeros_like(a)
        for l,h,w in bands:
            seg=ext[4*R+l:4*R+h+R]
            if h>l:seg=np.lib.stride_tricks.sliding_window_view(seg,h-l+1).max(axis=1)
            z+=w*seg
        if np.min(z)<=0:return None
        mul=16*C//SCALE
        cur=int(np.max((z+mul*a-1)//(mul*a)))
        best=cur if best is None else min(best,cur)
        # Any strictly positive vector is allowed. This normalization has
        # no role in the inequalities that were just checked.
        unit=(int(z.max())+CAP-1)//CAP
        a=(z+unit-1)//unit
        assert int(a.min())>=1 and int(a.max())<=CAP
    return max(SCALE,best)


LIMIT={1:113100,2:115450}


def check(row):
    R,a,b,g,p=(row[k] for k in ('R','a','b','g','p'))
    assert all(type(x) is int for x in (R,a,b,p,*g))
    rb=extrema(g,R,a,b)
    assert rb is not None
    rho=moment(R,rb,p)
    assert rho and rho<=LIMIT[p]
    return F(a,R),F(b,R),p,rho


def merge(ranges):
    result=[]
    for l,h in sorted(ranges):
        if result and l<=result[-1][1]:result[-1][1]=max(h,result[-1][1])
        else:result.append([l,h])
    return result


def prior():
    rows=json.loads(gzip.decompress((OUT/'range_templates.json.gz').read_bytes()))['rows']
    return merge((F(r['a'],12*r['n']),F(r['b'],12*r['n'])) for r in rows)


def missing(bands):
    last=F(1)
    for l,h in bands:
        assert 1<=last<=l<h<=F(3,2)
        if last<l:yield last,l
        last=h
    if last<F(3,2):yield last,F(3,2)


def slope(x):
    return x/(3-x)


def verify():
    assert F(LIMIT[1],SCALE)**14<F(16,9)**3
    assert F(LIMIT[2],SCALE)**4<F(16,9)
    raw=json.loads(gzip.decompress((OUT/'dual_templates.json.gz').read_bytes()))
    data=list(map(check,raw))
    for p in (1,2):
        subset=[r for r in data if r[2]==p]
        print('p',p,'templates',len(subset),'max bound / 100000',max(x[3] for x in subset),
              'total edges',4*sum(r['R'] for r in raw if r['p']==p))
    full=merge((l,h) for l,h,p,r in data if p==1)
    assert full==[[F(1),F(3,2)]]
    print('first inverse moment over all u',full[0][0],full[0][1])
    old=prior()
    sharp=merge(old+[[l,h] for l,h,p,r in data if p==2])
    print('merged intervals',len(sharp))
    for l,h in sharp:print('u',l,h,'t',slope(l),slope(h))
    total=2*sum(slope(h)-slope(l) for l,h in sharp)
    print('fraction covered in t',float(total))
    print('remaining t width',float((1-total)/2))
    for j,(l,h) in enumerate(missing(sharp),1):
        print('gap',j,'u',l,h,'t',slope(l),slope(h),'width',float(slope(h)-slope(l)))
    for t in (F(2,3),F(3,4),F(7,8),F(1)):
        print('interior at',t,any(slope(l)<t<slope(h) for l,h in sharp))


if __name__=='__main__':
    verify()
