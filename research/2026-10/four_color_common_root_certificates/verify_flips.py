"""Exact one-edge-flip replacement certificates for the pentagonal cap.
Run with Python 3.10+, in the same directory as verify_common_root.py.
"""
from __future__ import annotations
from itertools import combinations
import json
from verify_common_root import (
    PATTERNS, B_PATTERNS, G_PATTERNS, add, scale, evaluate,
    fixed_extension_polynomial,
)

def edge(a:int,b:int)->tuple[int,int]:
    return min(a,b),max(a,b)

def cap_faces()->list[tuple[int,int,int]]:
    faces=[]
    for i in range(5):
        faces += [(10,5+i,5+(i+1)%5),
                  (5+i,5+(i+1)%5,i),
                  (5+i,i,(i-1)%5)]
    return faces

def count_fixed_four(edges:set[tuple[int,int]],p:tuple[int,...])->int:
    adj=[set() for _ in range(11)]
    for u,v in edges:
        adj[u].add(v);adj[v].add(u)
    colors=list(p)+[-1]*6
    order=sorted(range(5,11),key=lambda v:(-len(adj[v]),v))
    def rec(pos:int)->int:
        if pos==len(order):return 1
        v=order[pos]; forbidden={colors[w] for w in adj[v] if colors[w]>=0}
        ans=0
        for c in range(4):
            if c not in forbidden:
                colors[v]=c;ans+=rec(pos+1)
        colors[v]=-1
        return ans
    return rec(0)

def replacement_response(j:int|None)->list[int]:
    if j is None:return [1]*10  # Bare five-cycle.
    return [int(p[j]!=p[(j+2)%5]) for p in B_PATTERNS+G_PATTERNS]

def main()->None:
    faces=cap_faces()
    edges={edge(u,v) for f in faces for u,v in combinations(f,2)}
    assert len(edges)==25
    certificates=[]; representatives={}
    for e in sorted(edges):
        incident=[f for f in faces if set(e)<=set(f)]
        if len(incident)!=2:continue  # Boundary edge, not an interior flip.
        a=next(v for v in incident[0] if v not in e)
        b=next(v for v in incident[1] if v not in e)
        new_edge=edge(a,b)
        if new_edge in edges:continue
        E=edges-{e}|{new_edge}
        response=[count_fixed_four(E,p) for p in B_PATTERNS+G_PATTERNS]
        choices=[]
        for j in [None,0,1,2,3,4]:
            low=replacement_response(j)
            # Integer pointwise domination constant; zero entries impose no bound.
            c=min(x for x,y in zip(response,low) if y)
            if c>0:choices.append((j,c))
        assert choices,('no certificate',e,response)
        j,c=choices[0]
        assert all(x>=c*y for x,y in zip(response,replacement_response(j)))
        certificates.append({'removed_edge':e,'added_edge':new_edge,
                             'B':response[:5],'G':response[5:],
                             'replacement':'bare C5' if j is None else f'C5 plus diagonal d_{j}',
                             'positive_constant':c})
        if e in {(0,5),(5,6),(5,10)}:
            polys=[]
            for p in PATTERNS:
                poly,_=fixed_extension_polynomial(11,sorted(E),p)
                polys.append(poly)
            assert [evaluate(p,4) for p in polys[1:]]==response
            A=polys[0];B=polys[1:6];G=polys[6:]
            for i in range(5):
                assert G[i]==add(B[i],B[(i+1)%5],scale(A,-1))
            representatives[str(e)]={'A':A,'B':B,'G':G,'residue_B_G':response,
                                      'replacement_diagonal':j,'positive_constant':c}
    assert len(certificates)==20
    print(json.dumps({'status':'Finite local replacement certificates, not a general four-color proof.',
                      'polynomial_order':'constant coefficient first',
                      'checks_passed':True,'number_of_flips':len(certificates),
                      'certificates':certificates,'representative_polynomials':representatives},indent=2))

if __name__=='__main__':main()
