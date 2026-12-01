#!/usr/bin/env python3
"""A second, short certificate using polynomial gcd instead of enumerating roots.
Uses polynomial-basis arithmetic implemented by carryless multiplication then division.
Run without -O (assertions are checks)."""
import json
from pathlib import Path
from itertools import combinations
D=json.loads(Path(__file__).with_name('seed.json').read_text()); t=D['t']; p=D['poly']; L=D['Lambda']; Q=1<<t

def rem2(a,b):
    while a.bit_length()>=b.bit_length(): a^=b<<(a.bit_length()-b.bit_length())
    return a

def mul(a,b):
    z=0
    for i in range(b.bit_length()):
        if b>>i&1:z^=a<<i
    return rem2(z,p)

def power(a,n):
    if not n:return 1
    z=power(mul(a,a),n//2)
    return mul(a,z) if n%2 else z

def inv(a):
    assert a
    return power(a,Q-2)

def tr(a):
    z=0
    for _ in range(t):z^=a;a=mul(a,a)
    return z

def gcd2(a,b):
    while b:a,b=b,rem2(a,b)
    return a

def trim(a):
    a=list(a)
    while a and not a[-1]:a.pop()
    return a

def add(a,b):return trim([(a[i] if i<len(a) else 0)^(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])

def pmul(a,b):
    if not a or not b:return []
    z=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):z[i+j]^=mul(x,y)
    return trim(z)

def prem(a,b):
    a=trim(a);b=trim(b);assert b
    bi=inv(b[-1])
    while len(a)>=len(b):
        r=mul(a[-1],bi);s=len(a)-len(b)
        for i,x in enumerate(b):a[s+i]^=mul(x,r)
        a=trim(a)
    return a

def pgcd(a,b):
    while b:a,b=b,prem(a,b)
    return [mul(x,inv(a[-1])) for x in a] if a else []

assert t==16 and p==((1<<16)|(1<<5)|(1<<3)|(1<<2)|1)
assert power(2,1<<t)==2 and gcd2(power(2,1<<(t//2))^2,p)==1
assert len(L)==len(set(L))==5 and 1 in L and all(0<a<Q for a in L)
z=0
for a in L:z^=inv(a)
assert z==0
assert all(tr(mul(a,inv(b)))==int(a!=b) for a in L for b in L)
assert len({power(a^b,(Q-1)//3) for a,b in combinations(L,2)})==3
for a,b,c in combinations(L,3):
    f=[b^c,b,b,a^b];r=[0,1]
    for _ in range(t):r=prem(pmul(r,r),f)
    r=add(r,[0,1]);g=pgcd(f,r)
    print(f'{a:5} {b:5} {c:5} | remainder={str(r):22} gcd={g}')
    assert g==[1]
print('PASS: Rabin, reciprocal dependency, trace, cubic gcds, cube classes')
