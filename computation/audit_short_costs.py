"""Separate scalar and rational checks of the short-range certificate tables."""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import hashlib,json,gzip,os,subprocess,sys
OUT=Path(__file__).parent/"results"
def read(name):return json.loads(gzip.decompress((OUT/name).read_bytes()))

def high():
    rows=read("short_outer_templates.json.gz")+read("diagonal_high_templates.json.gz")
    raw="".join(" ".join(map(str,[r["R"],len(r["g"])-1,r["a"],r["b"],r["p"],*r["g"]]))+"\n" for r in rows)
    data=subprocess.check_output([Path(os.environ["FAV_TMP"])/"audit_dual","--extended"],input=raw.encode())
    exact=[list(map(int,s.split())) for s in data.decode().splitlines()]
    primary=[list(map(int,s.split())) for s in (OUT/"high_checks.txt").read_text().splitlines() if s[0].isdigit()]
    assert exact==primary and len(exact)==34
    print("independent spatial powers",len(exact),"edge count",sum(4*r[1] for r in exact),"sha256",hashlib.sha256(data).hexdigest())
    return {a:F(r,100000) for p,R,a,b,r in exact if p==10}

def flat():
    values={}
    total=0
    for row in read("short_base_templates.json.gz"):
        n,a,b,g,hi,tag,ppm=[row[k] for k in ("n","a","b","g","upper","cell","ppm")]
        assert type(hi) is bool and min(g[:-1])>0 and g[-1]>=0 and (hi or g[-1]==0)
        assert F(a,12*n)<=F(tag,9216)<F(tag+1,9216)<=F(b,12*n)
        def at(x):
            x=abs(x)
            if x>48*n:return 0
            j,r=divmod(x,48)
            return g[j]*(48-r)+(g[j+1]*r if r else 0)
        eta=F(ppm,10**6);lam=1+(eta if hi else -eta)+eta**2/2
        for u in range(a,b+1):
            for x in range(48*n+1):
                count=sum((x+c*u)%12==0 for c in (-2,-1,0,1,2))
                if count+int(u in (a,b))<2:continue
                # Use all nine signed shifts with their integer weights in 6L.
                v=0
                for i in (-1,0,1):
                    for j in (-1,0,1):
                        w=4 if i==j==0 else 1 if i*j==-1 else 3
                        v+=w*at(4*(x+(i-j)*u+36*n*j))
                delta=6*at(x)*lam.numerator-v*lam.denominator
                assert delta>=0 if hi else delta<=0
                total+=1
        assert (tag,hi) not in values
        values[tag,hi]=eta
    print("independent flat witness vertices",total)
    return values

@lru_cache(None)
def nth(n,h):
    # A dyadic bisection, different bases and denominator from the primary test.
    z=F(n)**h;a,b=F(0),F(4)
    for _ in range(77):
        m=(a+b)/2
        if m**192<z:a=m
        else:b=m
    assert a**192<z<=b**192
    return a,b

def logbox(t):
    s=(t-1)/(t+1)
    assert abs(s)<F(2,3)
    v=2*sum(s**(2*k+1)/(2*k+1) for k in range(38))
    e=2*abs(s)**77/(77*(1-s*s))
    unit=10**15
    return F(((v-e)*unit).__floor__(),unit),F(((v+e)*unit).__ceil__(),unit)

@lru_cache(None)
def law(h):
    a,A=nth(2,h);b,B=nth(3,h)
    low=(1+2*a+b);up=(1+2*A+B)
    zlo=low/(4*A);zhi=up/(4*a)
    # Normalize the four per-pair weights independently.
    ws=[F(1,2)/low,A/(2*low),B/(6*low),2*B/(3*low)]
    tau=4*sum(m*x*x for m,x in zip([2,4,2,1],ws))
    return logbox(zlo)[0],logbox(zhi)[1],-logbox(tau)[1]/2

def costs(flat,high):
    rows=read("short_costs.json.gz")
    assert [r[0] for r in rows]==list(range(13815,13824))
    peak=sp=F(0)
    for a,tab in rows:
        nu={-144:F(262,1000),-120:F(225,1000),-72:F(143,1000),0:flat[a,True]}
        eta=flat[a,False];m=F(89,100)
        # The archive begins at stage 1. Verify with exact, unrounded stage-zero
        # requirements and enough slack to imply strict valid initial costs.
        d0=law(0)[2]
        S=eta/(2*(d0-eta))+F(1,10**12)
        def cut(d,s):return max((F(1,2)+s)/d,(1+2*s)/d-m)
        Y=eta*cut(d0,S)+F(1,10**12)
        assert S>eta*(F(1,2)+S)/d0
        for i,row in enumerate(tab[:-1],1):
            ri,hs,hg,ss,yy=row
            assert ri==i
            nxt=F(ss,10**9);new=F(yy,10**9);d=law(i)[2]
            for iss,h in [(True,hs),(False,hg)]:
                assert h in nu and i>1+h
                v=nu[h];dh=law(h)[2];co=v/(v+dh)
                assert v<dh
                al=F(1,i-1-h)
                C=law(i)[1]+al*law(h)[1]-(1+al)*law(i-1)[0]
                assert C>0
                if iss:assert nxt>(1+al)*S+al*co/2+C*(F(1,2)+nxt)/d
                else:assert new>(1+al)*Y+al*max(co/2,co-v*m)+C*cut(d,nxt)
            S,Y=nxt,new
        rho=max(high[j] for j in [2*a,2*a+1] if j in high)
        lr=5*logbox(F(2))[1]+logbox(rho/32)[1]
        x=F(tab[-1][-1],10**9)
        assert tab[-1][:3]==[0,0,0] and F(tab[-1][3],10**9)==S
        assert x>Y+(1+m*lr)/10
        sp=max(sp,S);peak=max(peak,x)
    print("independent ratio inequalities",2*192*9,"short maximum",sp,"total maximum",peak)
    return sp,peak

if __name__=="__main__":
    rr=high();ff=flat();S,Y=costs(ff,rr)
    m=F(811,1000);r=F(2407,2000)
    assert F(8102,9999)<m and 1-m*Y>0 and 2>3*S
    assert r**182*9**59<16**59 and r**301*9**99<16**99
    print("independent final strict margin",1-m*Y)
