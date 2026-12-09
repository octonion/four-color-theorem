"""Exact boundary-polynomial checks, Python 3.10+, standard library only.

No use of a four-color theorem, graph-coloring oracle, or floating-point arithmetic.
The verified local identities do not establish an independent general four-color proof.
Polynomials are stored in increasing coefficient order.
"""
from __future__ import annotations
from collections import Counter
from fractions import Fraction
from itertools import product
import json

Poly = tuple[int, ...]
Q: Poly = (0, 1)

def trim(p: list[int] | tuple[int, ...]) -> Poly:
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return tuple(p or [0])

def add(*polys: Poly) -> Poly:
    out = [0] * max((len(p) for p in polys), default=1)
    for p in polys:
        for j, a in enumerate(p):
            out[j] += a
    return trim(out)

def scale(p: Poly, a: int) -> Poly:
    return trim([a*x for x in p])

def mul(p: Poly, r: Poly) -> Poly:
    out = [0] * (len(p) + len(r) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(r):
            out[i+j] += a*b
    return trim(out)

def power(p: Poly, n: int) -> Poly:
    out = (1,)
    for _ in range(n):
        out = mul(out, p)
    return out

def falling(shift: int, n: int) -> Poly:
    """Polynomial (q-shift)_(n), with falling factorial convention."""
    out = (1,)
    for j in range(n):
        out = mul(out, (-(shift+j), 1))
    return out

def evaluate(p: Poly, x: int) -> int:
    out = 0
    for a in reversed(p):
        out = out*x+a
    return out

def pattern(pairs: list[set[int]]) -> tuple[int, ...]:
    blocks = [set(p) for p in pairs]
    used = set().union(*blocks) if blocks else set()
    blocks += [{i} for i in range(5) if i not in used]
    blocks.sort(key=min)
    return tuple(next(j for j,b in enumerate(blocks) if i in b) for i in range(5))

DIAGONALS = [{i,(i+2)%5} for i in range(5)]
A_PATTERN = tuple(range(5))
B_PATTERNS = [pattern([DIAGONALS[i]]) for i in range(5)]
G_PATTERNS = [pattern([DIAGONALS[i], DIAGONALS[(i+1)%5]]) for i in range(5)]
PATTERNS = [A_PATTERN] + B_PATTERNS + G_PATTERNS

def avoidance_polynomial(forbidden: list[set[int]]) -> Poly:
    """Injective block-color assignments avoiding forbidden fixed colors.

    Rook inclusion-exclusion: sum_k (-1)^k r_k (q-k)_(s-k).
    Each mask in the dynamic program records fixed colors already used by rooks.
    """
    dp = {0:1}
    for row in forbidden:
        new = dp.copy()
        for used, value in dp.items():
            for color in row:
                if not (used >> color) & 1:
                    mask = used | (1 << color)
                    new[mask] = new.get(mask,0) + value
        dp = new
    rooks = [0] * (len(forbidden)+1)
    for mask, value in dp.items():
        rooks[mask.bit_count()] += value
    return add(*(scale(falling(k,len(forbidden)-k), (-1)**k*r)
                 for k,r in enumerate(rooks)))

def annulus_entry(outer: tuple[int,...], inner: tuple[int,...]) -> Poly:
    forbidden = [set() for _ in range(max(inner)+1)]
    for i,b in enumerate(inner):
        # Cross edges u_i-v_i and u_i-v_(i-1): v_i sees u_i and u_(i+1).
        forbidden[b].update((outer[i],outer[(i+1)%5]))
    return avoidance_polynomial(forbidden)

def fixed_extension_polynomial(n: int, edges: list[tuple[int,int]], boundary: tuple[int,...]) -> tuple[Poly,list[int]]:
    """Enumerate independent color classes; output polynomial and nonnegative
    coefficients in the falling-factorial basis (q-r)_(k), r fixed colors.
    This is an exponential diagnostic for small patches, not a large-graph solver.
    """
    if n < len(boundary) or any(u==v or min(u,v)<0 or max(u,v)>=n for u,v in edges):
        raise ValueError('Invalid simple graph or boundary size')
    b = len(boundary)
    if any(u<b and v<b and boundary[u]==boundary[v] for u,v in edges):
        return (0,), [0]*(n-b+1)
    adj = [set() for _ in range(n)]
    for u,v in edges:
        adj[u].add(v); adj[v].add(u)
    order = sorted(range(b,n), key=lambda v:(-len(adj[v]),v))
    colors = list(boundary)+[-1]*(n-b)
    r = max(boundary)+1
    counts = [0]*(n-b+1)
    def rec(pos: int, novel: int) -> None:
        if pos == len(order):
            counts[novel] += 1
            return
        v = order[pos]
        forbidden = {colors[w] for w in adj[v] if colors[w]>=0}
        for color in range(r+novel+1):
            if color not in forbidden:
                colors[v] = color
                rec(pos+1,novel+int(color==r+novel))
        colors[v] = -1
    rec(0,0)
    return add(*(scale(falling(r,k),c) for k,c in enumerate(counts))), counts

def cap_count(boundary: tuple[int,...]) -> int:
    """Count 4-colorings of annulus plus central vertex, fixing its outer boundary.
    The five/small-n ring vertices are counted by list-coloring dynamic programming.
    """
    n=len(boundary); total=0
    for center in range(4):
        lists=[set(range(4))-{center,boundary[i],boundary[(i-1)%n]} for i in range(n)]
        for first in lists[0]:
            ways={first:1}
            for allowed in lists[1:]:
                ways={c:sum(v for old,v in ways.items() if old!=c) for c in allowed}
            total += sum(v for c,v in ways.items() if c!=first)
    return total

def determinant(M: list[list[int]]) -> int:
    A = [[Fraction(x) for x in row] for row in M]
    det=Fraction(1)
    for j in range(len(A)):
        pivot=next((i for i in range(j,len(A)) if A[i][j]),None)
        if pivot is None: return 0
        if pivot!=j:
            A[j],A[pivot]=A[pivot],A[j];det=-det
        p=A[j][j];det*=p
        for i in range(j+1,len(A)):
            ratio=A[i][j]/p
            for k in range(j,len(A)):
                A[i][k]-=ratio*A[j][k]
    assert det.denominator==1
    return int(det)

def main() -> None:
    T = [[annulus_entry(o,i) for i in PATTERNS] for o in PATTERNS]
    T4 = [[evaluate(p,4) for p in row] for row in T]
    # Specialized formulas, without any rotational-symmetry hypothesis on the input.
    for i in range(5):
        brow=[0]*11; grow=[0]*11
        brow[1+i]+=1; brow[1+(i+2)%5]+=2; brow[1+(i-1)%5]+=1
        brow[6+(i-1)%5]+=2
        grow[1+i]+=2;grow[6+i]+=1;grow[6+(i-1)%5]+=1
        assert T4[1+i]==brow and T4[6+i]==grow
    assert T4[0]==[-2]+[2]*5+[0]*5
    # Six coordinates (A,b_0,...,b_4), where B_i=A+b_i and G_i=A+b_i+b_(i+1).
    R6=[[0]*6 for _ in range(11)]
    for row in R6: row[0]=1
    for i in range(5):
        R6[1+i][1+i]=1
        R6[6+i][1+i]=R6[6+i][1+(i+1)%5]=1
    TR=[[add(*(scale(T[r][j],R6[j][c]) for j in range(11)))
         for c in range(6)] for r in range(11)]
    T6=[TR[0]]+[[add(TR[1+i][c],scale(TR[0][c],-1)) for c in range(6)] for i in range(5)]
    for r in range(11):
        for c in range(6):
            assert TR[r][c]==add(*(scale(T6[j][c],R6[r][j]) for j in range(6)))
    T64=[[evaluate(p,4) for p in row] for row in T6]
    assert determinant(T64)==484
    # Symbolic cap polynomials: fixed inner boundary, sum over outer pattern;
    # the central vertex then has q-(number of outer colors) choices.
    cap_polys=[add(*(mul(annulus_entry(inner,outer),(-len(set(outer)),1))
                     for outer in PATTERNS)) for inner in PATTERNS]
    assert len(set(cap_polys[1:6]))==len(set(cap_polys[6:]))==1
    assert cap_polys[6]==add(scale(cap_polys[1],2),scale(cap_polys[0],-1))
    assert all(evaluate(p,4)==2 for p in cap_polys)
    # Independent polynomial verification by canonical color-class enumeration.
    edges=[(i,(i+1)%5) for i in range(5)]
    edges += [(5+i,5+(i+1)%5) for i in range(5)]
    edges += [(5+i,i) for i in range(5)]+[(5+i,(i-1)%5) for i in range(5)]
    edges += [(10,5+i) for i in range(5)]
    falling_coefficients={}
    for j,name in ((0,'A'),(1,'B'),(6,'G')):
        p,c=fixed_extension_polynomial(11,edges,PATTERNS[j])
        assert p==cap_polys[j]
        falling_coefficients[name]=c
    proper=[p for p in product(range(4),repeat=5) if all(p[i]!=p[(i+1)%5] for i in range(5))]
    assert len(proper)==240 and all(cap_count(p)==2 for p in proper)
    # Check the ideal change of generators on arbitrary integer polynomials.
    A=(7,2,-5,1)
    B=[(3+i,1-i,i*i,1) for i in range(5)]
    G=[add(B[i],B[(i+1)%5],scale(A,-1)) for i in range(5)]
    h=[add(scale(B[i],2),scale(A,-1)) for i in range(5)]
    for i in range(5):
        assert h[i]==add(*(scale(G[(i+j)%5],(-1)**j) for j in range(5)))
    # A formal, non-realizability-claimed bad state with all stated coefficient positivity.
    fakeG=falling(3,2)
    fakeB=add(falling(4,2),falling(4,1),(1,))
    fakeA=add(falling(5,2),scale(falling(5,1),2),(2,))
    assert fakeG==add(scale(fakeB,2),scale(fakeA,-1))
    assert (evaluate(fakeA,4),evaluate(fakeB,4),evaluate(fakeG,4))==(2,1,0)
    # Cap extension is special to n=5; blanket universal positivity for n=6 is false.
    six_boundary=(0,1,0,1,2,3)
    assert cap_count(six_boundary)==0
    # Degree-four/five identities, pointwise on fixed boundary assignments.
    for n in (4,5):
        for q in (3,4,5,6):
            for p in product(range(q),repeat=n):
                if any(p[i]==p[(i+1)%n] for i in range(n)): continue
                diagonal_equal=sum(p[i]==p[(i+2)%n] for i in (range(2) if n==4 else range(5)))
                assert q-len(set(p)) == q-n+diagonal_equal
    result={
      'status':'Exact local certificates only; no independent general four-color proof.',
      'polynomial_order':'constant coefficient first',
      'annulus_matrix_at_4_A_B0_to_B4_G0_to_G4':T4,
      'six_state_matrix_at_4_A_b0_to_b4':T64,
      'six_state_determinant_at_4':determinant(T64),
      'cap_polynomials':{'A':cap_polys[0],'B':cap_polys[1],'G':cap_polys[6]},
      'cap_nonnegative_falling_coefficients_shifted_by_boundary_color_count':falling_coefficients,
      'cap_exhaustive_boundary_assignments_checked':len(proper),
      'extensions_for_each_proper_4_coloring':2,
      'formal_fake_polynomials':{'A':fakeA,'B':fakeB,'G':fakeG},
      'six_cycle_counterexample_boundary':six_boundary,
      'six_cycle_counterexample_extensions':cap_count(six_boundary),
      'checks_passed':True,
    }
    print(json.dumps(result,indent=2))

if __name__=='__main__':
    main()
