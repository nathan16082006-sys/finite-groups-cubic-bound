# Standalone reduced exact cap check, no imports from agents.
from itertools import combinations_with_replacement, combinations, product
from functools import reduce
from operator import xor

def mod(a,b):
    while a and a.bit_length()>=b.bit_length():a^=b<<(a.bit_length()-b.bit_length())
    return a

def gcd(a,b):
    while b:a,b=b,mod(a,b)
    return a

def check(t,p,L):
    q=1<<t
    def mul(a,b):
        c=0
        while b:
            if b&1:c^=a
            a<<=1;b>>=1
        return mod(c,p)
    def pow_(a,n):
        c=1
        while n:
            if n&1:c=mul(c,a)
            n>>=1;a=mul(a,a)
        return c
    z=2
    for i in range(1,t+1):
        z=mul(z,z)
        if i<=t//2:assert gcd(z^2,p)==1
    assert z==2
    assert len(L)==len(set(L))==5 and 1 in L
    inv=[pow_(a,q-2) for a in L];assert reduce(xor,inv)==0
    def trace(a):
        v=0
        for _ in range(t):v^=a;a=mul(a,a)
        assert v in [0,1];return v
    assert all(trace(mul(a,b))==int(i!=j) for i,a in enumerate(L) for j,b in enumerate(inv))
    # Direct scaled-cube tables; verify every unordered pair against every forbidden coefficient.
    cubes=[mul(a,mul(a,a)) for a in range(q)]
    table={a:[mul(a,b) for b in cubes] for a in L}
    union=set(); diagonal=set()
    for a,b in combinations_with_replacement(L,2):
        V={table[a][i]^table[b][i^1] for i in range(2,q)}
        assert not V.intersection(L)
        union.update(V)
        if a==b:diagonal.update(V)
    assert union==diagonal==set(range(q))-set(L)
    classes={pow_(a^b,(q-1)//3) for a,b in combinations(L,2)}
    assert len(classes)==3
    print('PASS degree',t,'seed',L,'inverses',inv,'classes',sorted(classes),'horizontal',len(diagonal))

if __name__=='__main__':
    check(14,16427,[1,4865,5100,6331,13751])
    check(14,16427,[1,786,7486,7490,16076])
    check(16,65581,[1,36402,29318,41058,42575])
