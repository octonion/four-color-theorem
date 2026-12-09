"""Exact pentagonal boundary tests; Python 3.10+, standard library only.

Re-derives the C5 Birkhoff--Lewis relations, enumerates the 12 extreme
rays of their nonnegative cone, and tests planar examples. This is not
an independent proof of the four-color theorem.
"""
from __future__ import annotations
from fractions import Fraction
from itertools import product, combinations
from math import gcd, lcm
import json

DIAGONALS = [frozenset((i, (i+2)%5)) for i in range(5)]
CYCLE = [(i, (i+1)%5) for i in range(5)]

def pattern(pairs: list[frozenset[int]]) -> tuple[int,...]:
    blocks=[set(p) for p in pairs]
    used=set().union(*blocks) if blocks else set()
    blocks += [{i} for i in range(5) if i not in used]
    blocks.sort(key=min)
    return tuple(next(j for j,B in enumerate(blocks) if i in B) for i in range(5))

BAD=[pattern([DIAGONALS[i]]) for i in range(5)]
GOOD=[pattern([DIAGONALS[i],DIAGONALS[(i+1)%5]]) for i in range(5)]

def extension_counts(n:int, edges:list[tuple[int,int]]) -> tuple[list[int],list[int]]:
    if n<5 or any(not (0<=u<n and 0<=v<n) or u==v for u,v in edges):
        raise ValueError('Need n>=5 and distinct valid edge endpoints')
    def count(p:tuple[int,...]) -> int:
        return sum(all((p+s)[u]!=(p+s)[v] for u,v in edges)
                   for s in product(range(4), repeat=n-5))
    return [count(p) for p in BAD], [count(p) for p in GOOD]

def check_relations(B:list[int],G:list[int]) -> int:
    values=[B[i]+B[(i+1)%5]-G[i] for i in range(5)]
    assert len(set(values))==1
    assert 2*sum(G)>=sum(abs(B[i]-B[(i+2)%5]) for i in range(5))
    return values[0]

def solve(A:list[list[int]], b:list[int]) -> list[Fraction]|None:
    n=len(b); M=[[Fraction(v) for v in row]+[Fraction(v)] for row,v in zip(A,b)]
    for j in range(n):
        pivot=next((i for i in range(j,n) if M[i][j]),None)
        if pivot is None: return None
        M[j],M[pivot]=M[pivot],M[j]
        q=M[j][j]; M[j]=[x/q for x in M[j]]
        for i in range(n):
            if i!=j:
                q=M[i][j]; M[i]=[x-q*y for x,y in zip(M[i],M[j])]
    return [row[-1] for row in M]

def extreme_rays() -> list[tuple[int,...]]:
    # Variables (a,B_0,...,B_4); constraints B_i>=0 and G_i=B_i+B_(i+1)-a>=0.
    inequalities=[]
    for i in range(5):
        row=[0]*6; row[i+1]=1; inequalities.append(row)
    for i in range(5):
        row=[-1]+[0]*5; row[i+1]=row[(i+1)%5+1]=1; inequalities.append(row)
    # The sum of the ten nonnegative coordinates is -5a+3sum B_i.
    norm=[-5]+[3]*5
    rays=set()
    for active in combinations(inequalities,5):
        x=solve(list(active)+[norm],[0]*5+[1])
        if x is None or any(sum(a*b for a,b in zip(row,x))<0 for row in inequalities):
            continue
        denominator=lcm(*(t.denominator for t in x))
        ints=[int(t*denominator) for t in x]
        divisor=gcd(*ints)
        rays.add(tuple(t//divisor for t in ints))
    assert len(rays)==12
    assert (2,1,1,1,1,1) in rays
    assert sum(1 for a,*B in rays if sum(B[i]+B[(i+1)%5]-a for i in range(5))==0)==1
    return sorted(rays)

def annular_transfer() -> list[list[int]]:
    # Outer ring b_i and inner ring c_i, with cross edges b_i-c_i and b_i-c_(i-1).
    # Each entry counts actual labeled inner colorings of a given orbit type.
    proper=[c for c in product(range(4),repeat=5)
            if all(c[i]!=c[(i+1)%5] for i in range(5))]
    M=[]
    for b in (BAD[0],GOOD[0]):
        row=[0,0]
        for c in proper:
            if all(b[i]!=c[i] and b[i]!=c[(i-1)%5] for i in range(5)):
                row[0 if len(set(c))==4 else 1]+=1
        M.append(row)
    return M

def main() -> None:
    examples={
        'bare_pentagon':(5,CYCLE),
        'triangulated_pentagon':(5,CYCLE+[(0,2),(0,3)]),
        'wheel_5':(6,CYCLE+[(i,5) for i in range(5)]),
        'wheel_with_one_spoke_missing':(6,CYCLE+[(i,5) for i in range(4)]),
    }
    result={'examples':{},'cone_extreme_rays_a_B':extreme_rays()}
    for name,(n,edges) in examples.items():
        B,G=extension_counts(n,edges)
        result['examples'][name]={'B':B,'G':G,'a':check_relations(B,G)}
    T=annular_transfer(); c,d=0,1
    sequence=[]
    for r in range(8):
        sequence.append({'annuli':r,'each_B':c,'each_G':d})
        c,d=T[0][0]*c+T[0][1]*d,T[1][0]*c+T[1][1]*d
    result['pentagonal_annulus_transfer_B_G']=T
    result['symmetric_disk_sequence']=sequence
    print(json.dumps(result,indent=2))

if __name__=='__main__': main()
