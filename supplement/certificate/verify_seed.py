#!/usr/bin/env python3
"""Independent exact certificate: no random choices, no external packages."""
from itertools import combinations
import json
from pathlib import Path
D=json.loads(Path(__file__).with_name('seed.json').read_text())
t=D['t']; p=D['poly']; L=D['Lambda']; q=1<<t

def mul(a,b):
    z=0
    while b:
        if b&1: z^=a
        b>>=1; a<<=1
        if a&q: a^=p
    return z

def power(a,n):
    z=1
    while n:
        if n&1: z=mul(z,a)
        n>>=1; a=mul(a,a)
    return z

def trace(a):
    s=0
    for _ in range(t): s^=a; a=mul(a,a)
    assert s in (0,1)
    return s

def pxmod(a,b):
    while a and a.bit_length()>=b.bit_length(): a^=b<<(a.bit_length()-b.bit_length())
    return a

def gcd(a,b):
    while b:a,b=b,pxmod(a,b)
    return a

assert p.bit_length()==t+1 and p&1 and t%2==0
# Rabin: all proper prime-index subfields excluded (checking all i<=t//2 is enough).
x=2
for i in range(1,t+1):
    x=mul(x,x)
    if i<=t//2:assert gcd(x^2,p)==1
assert x==2
assert len(L)==5 and len(set(L))==len(L) and 1 in L and all(0<a<q for a in L)
inv=[power(a,q-2) for a in L]
from functools import reduce
from operator import xor
assert reduce(xor,inv)==0
print('inverses:',inv,'XOR=0')
mat=[[trace(mul(a,b)) for b in inv] for a in L]
assert mat==[[int(i!=j) for j in range(len(L))] for i in range(len(L))]
print('trace matrix:',mat)
classes={(a,b):power(a^b,(q-1)//3) for a,b in combinations(L,2)}
assert len(set(classes.values()))==3
print('cube classes:',classes)
# Independently enumerate polynomial evaluations for every distinct triple.
# Precompute each scaled cube by direct shift-and-XOR multiplication.
cs=[mul(x,mul(x,x)) for x in range(q)]
tables={a:[mul(a,c) for c in cs] for a in L}
for a,b,c in combinations(L,3):
    roots=[x for x in range(q) if tables[a][x]^tables[b][x^1]==c]
    assert not roots,(a,b,c,roots)
    print('root-free:',a,b,c)
# Additional direct reduced cap + coverage check, including all repeated triples.
covered=set()
for i,a in enumerate(L):
    for b in L[i:]:
        vals={tables[a][x]^tables[b][x^1] for x in range(2,q)}
        assert vals.isdisjoint(L)
        covered.update(vals)
assert covered|set(L)==set(range(q))
print('PASS: all seed hypotheses, complete horizontal coverage and all 3 vertical classes')
