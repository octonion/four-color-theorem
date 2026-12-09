"""Exact binary-Laplacian boundary calculations (Python 3.10+, standard library).

This is an exploratory verifier, NOT a proof of the four-color theorem.
Vertices are 0,...,n-1; the first k vertices are boundary vertices.
Parallel edges are allowed, loops are rejected. Arithmetic is exact.
"""
from __future__ import annotations
from collections import Counter
from itertools import product
from typing import Iterable
import json

Edge = tuple[int, int]
Relation = frozenset[int]

def validate(n: int, edges: Iterable[Edge]) -> tuple[Edge, ...]:
    if n < 1:
        raise ValueError("n must be positive")
    out = tuple(edges)
    for u,v in out:
        if not (0 <= u < n and 0 <= v < n) or u == v:
            raise ValueError("Edges must have distinct endpoints in range(n)")
    return out

def gf2_rank(rows: Iterable[int]) -> int:
    basis: dict[int,int] = {}
    for r in rows:
        while r:
            p = r.bit_length()-1
            if p in basis:
                r ^= basis[p]
            else:
                basis[p] = r
                break
    return len(basis)

def states(n: int, edges: tuple[Edge,...]):
    """Enumerate subgraphs in Gray-code order with their binary Laplacians."""
    rows = [0]*n
    previous = 0
    for index in range(1 << len(edges)):
        mask = index ^ (index >> 1)
        if index:
            changed = (mask ^ previous).bit_length()-1
            u,v = edges[changed]
            edge_row = (1 << u) | (1 << v)
            rows[u] ^= edge_row
            rows[v] ^= edge_row
        yield mask, rows
        previous = mask

def rank_polynomial(n: int, edges: Iterable[Edge]) -> dict[int,int]:
    """Return coefficients of Q_H(q)=sum_A (-1)^|A| q^nullity(L_A)."""
    edges = validate(n, edges)
    coeff: Counter[int] = Counter()
    for mask, rows in states(n,edges):
        coeff[n-gf2_rank(rows)] += (-1)**mask.bit_count()
    return {d:c for d,c in sorted(coeff.items()) if c}

def partition_value(n: int, edges: Iterable[Edge]) -> int:
    """Z_H=(-1)^n Q_H(-2)."""
    return (-1)**n*sum(c*(-2)**d for d,c in rank_polynomial(n,edges).items())

def four_color_count(n: int, edges: Iterable[Edge]) -> int:
    """Independent brute-force cross-check only; never used in state sums."""
    edges=validate(n,edges)
    return sum(all(c[u]!=c[v] for u,v in edges)
               for c in product(range(4), repeat=n))

def symplectic(a: int, b: int, k: int) -> int:
    low=(1 << k)-1
    return (((a & low) & (b >> k)).bit_count()
            + ((a >> k) & (b & low)).bit_count()) & 1

def boundary_state(n: int, edges: Iterable[Edge], k: int) -> dict[Relation,int]:
    """Return w_X=(-1)^n sum_A (-1)^|A| (-2)^z_A [Lambda_A].

    Lambda_A records boundary potential/current pairs for interior-harmonic
    potentials. z_A is the dimension of the invisible interior kernel.
    Enumeration is intended for small exact experiments.
    """
    edges=validate(n,edges)
    if not (1 <= k <= n):
        raise ValueError("Require 1 <= k <= n")
    low=(1 << k)-1
    out: Counter[Relation]=Counter()
    for mask, rows in states(n,edges):
        pairs=set()
        admissible=0
        for potential in range(1 << n):
            current=[(r & potential).bit_count() & 1 for r in rows]
            if any(current[k:]):
                continue
            admissible += 1
            j=sum(current[i] << i for i in range(k))
            pairs.add((potential & low) | (j << k))
        relation=frozenset(pairs)
        assert len(relation)==(1 << k)
        assert low in relation  # constant boundary potential, zero current
        assert admissible % len(relation)==0
        fiber=admissible//len(relation)
        assert fiber and not (fiber & (fiber-1))
        z=fiber.bit_length()-1
        out[relation] += (-1)**(n+mask.bit_count()) * (-2)**z
    return {r:c for r,c in out.items() if c}

def boundary_pair(a: dict[Relation,int], b: dict[Relation,int], k:int) -> int:
    total=0
    for L,x in a.items():
        for M,y in b.items():
            size=len(L & M)
            assert size and not (size & (size-1))
            d=size.bit_length()-1
            total += x*y*((-1)**k)*((-2)**d)
    return total

def lagrangians(l:int) -> list[Relation]:
    """Enumerate maximal isotropic subspaces of F_2^(2l), for small l."""
    spaces={frozenset([0])}
    for _ in range(l):
        next_spaces=set()
        for S in spaces:
            for v in range(1,1 << (2*l)):
                if v not in S and all(symplectic(v,u,l)==0 for u in S):
                    next_spaces.add(frozenset(S | {u ^ v for u in S}))
        spaces=next_spaces
    return sorted(spaces, key=lambda S:tuple(sorted(S)))

def verify_projection(l:int) -> dict[str,int]:
    """Verify M^2=a_l M exactly; no numerical eigenvalue calculation."""
    L=lagrangians(l)
    M=[[(-2)**(len(A & B).bit_length()-1) for B in L] for A in L]
    scalar=1
    for j in range(l):
        scalar *= -2-2**j
    size=len(M)
    for i in range(size):
        for j in range(size):
            assert sum(M[i][r]*M[r][j] for r in range(size))==scalar*M[i][j]
    trace=sum(M[i][i] for i in range(size))
    assert trace % scalar == 0
    return {"symplectic_half_dimension":l,"matrix_size":size,
            "nonzero_eigenvalue":scalar,"rank":trace//scalar}

def complete_edges(n:int) -> list[Edge]:
    return [(i,j) for i in range(n) for j in range(i+1,n)]

def main() -> None:
    graphs={
      "tetrahedron_K4":(4,complete_edges(4)),
      "triangular_bipyramid":(5,[e for e in complete_edges(5) if e!=(3,4)]),
      "octahedron":(6,[e for e in complete_edges(6) if e not in [(0,1),(2,3),(4,5)]]),
      "nonplanar_K5":(5,complete_edges(5)),
      "nonplanar_K3_3":(6,[(i,j) for i in range(3) for j in range(3,6)]),
    }
    result={"graph_checks":{},"projection_checks":[]}
    for name,(n,edges) in graphs.items():
        poly=rank_polynomial(n,edges)
        z=partition_value(n,edges)
        chi=four_color_count(n,edges)
        assert z*(2**n)==chi*(2**len(edges))
        result["graph_checks"][name]={"n":n,"m":len(edges),
                                      "Q_coefficients":poly,"Z":z,"chi_4":chi}
    # Gluing a 3-star to a boundary triangle gives K4.
    star3=boundary_state(4,[(i,3) for i in range(3)],3)
    tri=boundary_state(3,complete_edges(3),3)
    assert boundary_pair(star3,tri,3)==96
    # Both abstract pieces are planar, but K4 cannot have all four vertices
    # on the boundary of a disk. Their glued graph is K5.
    complete4=boundary_state(4,complete_edges(4),4)
    star4=boundary_state(5,[(i,4) for i in range(4)],4)
    cross=boundary_pair(complete4,star4,4)
    norms=(boundary_pair(complete4,complete4,4),boundary_pair(star4,star4,4))
    assert cross==0 and norms==(6144,2064)
    result["orthogonality_counterexample"]={"pairing":cross,"squared_norms":norms}
    for l in range(4):
        result["projection_checks"].append(verify_projection(l))
    print(json.dumps(result,indent=2))

if __name__=="__main__":
    main()
