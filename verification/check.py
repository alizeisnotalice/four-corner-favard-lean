"""Independent exact safeguards for the manuscript. Python 3.10+, no dependencies.
Usage: python3 -B check.py [path/to/repository [path/to/compiled/overlay]]
The optional source check reads closure.tsv supplied alongside this script.
"""
from fractions import Fraction as Q
from math import isqrt
import sys, hashlib, platform
from pathlib import Path

def pi_interval():
    # atan(1/d) between adjacent even and odd partial sums.
    def atan(d, m=24):
        lo = sum(Q((-1)**j, (2*j+1)*d**(2*j+1)) for j in range(m))
        return lo, lo+Q(1,(2*m+1)*d**(2*m+1))
    a,b = atan(5)
    c,d = atan(239)
    return 16*a-4*d, 16*b-4*c

def coefficient(m=26, places=30):
    scale = 10**places
    lo = Q(0)
    for j in range(m):
        square = Q(1, 64**j) / (1+Q(1,4*16**j))**3
        s = isqrt((square.numerator * scale**2)//square.denominator)
        assert Q(s,scale)**2 <= square < Q(s+1,scale)**2
        lo += Q(s,scale)
    hi = lo+Q(m,scale)+Q(8,7*8**m)
    p,q = pi_interval()
    return 18*lo/q, 18*hi/p

def show(q,k=23):
    n = int(q*10**k)
    return str(n//10**k)+'.'+str(n%10**k).zfill(k)

def mathchecks():
    print("Python",platform.python_version(),"ordinary integers, Fraction and isqrt")
    l,h = coefficient()
    assert Q('4.90166747677412907822') < l < h < Q('4.90166747677412907823')
    print("26 terms, 30 places per term, alternating Machin bounds (24 and 25 terms)")
    print("Outward bounds:",show(l),show(h+Q(1,10**23)))
    ts = list(map(Q, '1/2 14809/19751 118511/157969 45989/46171 6899/6925 27631/27665 138221/138259 12287/12289 1'.split()))
    us = list(map(Q, '1 14809/11520 118511/92160 45989/30720 6899/4608 27631/18432 138221/92160 36861/24576 3/2'.split()))
    assert all(t<s for t,s in zip(ts,ts[1:]))
    assert all(3*t/(1+t)==u for t,u in zip(ts,us))
    print("Slopes -> shifts:",*(str(t)+'->'+str(u) for t,u in zip(ts,us)))
    # d = log_4(8/3) > 82/117 gives c0=(3d-2)/2 > 2/39.
    assert Q(8,3)**117 > 4**82
    assert Q(2,39)/(2+Q(2,39)) == Q(1,40) and Q(2,39)/8>Q(1,160)
    print("The conditional Fourier exponents give the two rates in Lemma 3.1.")
    assert (Q(2309,2000))**4 * Q(9,16)<1
    assert 4**(32+17)*Q(3,4)**512<1  # 1/16+(1+1/16)/32=49/512
    assert Q(2,4096)*Q(3,4)-Q(1,4*64) <= -Q(1,512)
    assert Q(8,7)**4*Q(9,16)<1
    assert 1-Q(999000993,10**9)*Q(10009,10000)==Q(999061063,10**13)
    assert 2*(Q(2001,2000)+Q(1,10000))/(2-Q(1,10000)) < Q(10009,10000)
    # Check both smoothed factors by raising every term to the power 495.
    refined_tau = 4*Q(847,2500)**2
    rho=Q(1191,1000)
    assert refined_tau**90*rho**360*max(rho**40,Q(3,2)**3) < 1
    assert Q(9,16)**135*rho**360 < 1
    print("Growth, inverse, smoothed, endpoint, cubic Fourier and long-triple exponents pass.")
    for row,(lo,hi) in [(5,(ts[4],ts[5])),(6,(ts[5],ts[6]))]:
        cuts = {5: '68993/69247 4313/4327 34507/34613 69053/69187 13811/13837 1535/1537 17269/17291',
                6: '331615/331937 10363/10373 15353/15367 2559/2561 196579/196637 6911/6913'}
        seq = [lo]+[Q(x) for x in cuts[row].split()]+[hi]
        assert all(x<y for x,y in zip(seq,seq[1:]))
    assert [3*t/(1+t)*1440 for t in map(Q,('1727/2593','2/3','1729/2591'))]==[1727,1728,1729]
    print("Additional joins in rows 5 and 6 and both template intervals at 2/3 pass.")
    # Rational check on examples of the triple change of variables.
    for k in range(1,6):
        for s in range(7):
            A,B,E,F=Q(5,2),Q(13,4),Q(11,4),Q(7,2)
            S=B+F
            H=(A*F-E*B)/S
            q=Q(1,4**s)
            r=Q(1,4**k)
            delta=r*q/4
            for v,w in [(Q(0),Q(1)),(Q(1,5),Q(3,5)),(Q(9,10),Q(1,3))]:
                z=B/S+r*q*(w-v)/S
                assert v-(B-S*z)/(4*delta)==w
                alpha=r*(A+E)/S
                assert v-r*(A-(A+E)*z)/(4*delta)==(1-alpha)*v+alpha*w-H/q
            assert 4**(3*(k+1+s))*r/256*delta*r*q==1/(16*q)
    print("105 rational chart examples and 35 count/Jacobian cases pass (examples only).")

def verify(root,objects):
    manifest = Path(__file__).resolve().parent/'closure.tsv'
    count=0
    total=0
    h=hashlib.sha256()
    for line in manifest.read_text().splitlines():
        name,size,expected=line.split('\t')
        path = Path(name)
        if path.is_absolute() or '..' in path.parts or path.suffix!='.lean':
            raise ValueError(name)
        src=root/'lean'/path
        assert src.stat().st_size==int(size),name
        actual=hashlib.sha256(src.read_bytes()).hexdigest()
        assert actual==expected,name
        if objects:
            fp=objects/path.with_suffix('.olean')
            assert fp.is_file() and fp.stat().st_size>0, str(fp)
        h.update(line.encode()+b'\n')
        count+=1
        total+=int(size)
    print(count,'Lean source hashes matched;',total,'bytes. Object files present:',True if objects else "not checked")
    print('Closure (LF) SHA-256',h.hexdigest())
    print('Hash and object presence checks establish neither proof validity nor source-to-object identity.')

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Run without -O")
    mathchecks()
    if len(sys.argv)>1:
        verify(Path(sys.argv[1]),Path(sys.argv[2]) if len(sys.argv)>2 else None)
