# Boundary polynomials at q = 4: local common-root certificates

Research continuation of the pentagonal boundary-response exploration.

**Status.** The results below are exact polynomial identities and finite local replacement certificates. They do not prove that every planar disk has a nonzero three-color boundary extension at q=4. The Birkhoff–Lewis framework and local reducibility are classical; no historical novelty claim is made for the cap identities or configurations. The objective is an independent, geometry-sensitive common-root descent, not another homology theory.

## 1. The polynomial object, with normalization fixed

Let Y be a graph embedded in a closed disk with outer boundary the five-cycle v_0,...,v_4. Indices are modulo 5. Set d_i={v_i,v_(i+2)}.

For a fixed proper boundary coloring pattern using r distinct labeled colors, its extension count for integer q>=r is a polynomial in Z[q]. One can construct it either by edge inclusion–exclusion or by enumerating independent color classes among the interior vertices. A pattern inconsistent with a boundary chord has identically zero extension polynomial.

Use the following eleven patterns:

- A(q): all five boundary colors distinct; defined by actual counting for q>=5 and then polynomially evaluated at other q.
- B_i(q): exactly the pair d_i is equal; four boundary colors.
- G_i(q): the pairs d_i and d_(i+1) are equal; three boundary colors.

In particular A(4) is a polynomial specialization, not a count of an actual five-color assignment drawn from four colors.

The noncrossing-partition argument in the earlier note works over Z[q], not only at q=4. There are polynomials b_i(q) with

    B_i = A + b_i,
    G_i = A + b_i + b_(i+1) = B_i + B_(i+1) - A.

Proof: expand edge indicators by inclusion–exclusion. An edge set contributes q^(number of components not meeting the boundary) times an equality constraint on the boundary. Its connectivity partition is noncrossing. On proper colorings of C5, any block containing adjacent vertices is zero; every block of size three contains an adjacent pair; and two disjoint allowable pairs cross. Only the discrete partition and five single-diagonal partitions survive. Their coefficients are A and b_0,...,b_4.

These are polynomial versions of the classical five-ring Birkhoff–Lewis relations.

Let S_B=sum B_i and S_G=sum G_i. With (q)_r=q(q-1)...(q-r+1),

    chi_Y(q) = (q)_5 A + (q)_4 S_B + (q)_3 S_G.

If H adds a vertex adjacent to all five boundary vertices on the other side of the cycle, then

    chi_H(q) = (q)_5(q-5)A + (q)_4(q-4)S_B + (q)_3(q-3)S_G.

Consequently

    chi_Y(4)=24(S_B(4)+S_G(4)),
    chi_H(4)=24 S_G(4).

The ten entries B_i(4),G_i(4) are nonnegative integers.

## 2. Exact ideal transformations

Work first in Q[q]. Put

    I_Y=(G_0,...,G_4),
    h_i=2B_i-A.

Then

    G_i=(h_i+h_(i+1))/2,
    h_i=G_i-G_(i+1)+G_(i+2)-G_(i+3)+G_(i+4).

The second equality is the inverse of I+S on a five-cycle: (I+S)(I-S+S^2-S^3+S^4)=2I.

Thus the following ideals are equal:

    (G_0,...,G_4)
      = (2B_0-A,...,2B_4-A)
      = (S_G, B_1-B_0,...,B_4-B_0).

For the last equality, S_G=sum h_i and B_i-B_0=(h_i-h_0)/2; conversely one recovers h_0 by dividing the sum by 5.

Now localize at the point of interest:

    R=Q[q]_(q-4).

The desired statement is I_Y R=R, equivalently at least one G_i(4) is nonzero. A certificate can be written

    sum a_i(q) G_i(q)=u(q),    u(4) != 0,

with polynomial a_i, u after clearing denominators that are nonzero at 4. Such a certificate is meaningful if produced by graph structure; its bare existence is just another expression of the desired nonvanishing.

Do not demand gcd(G_0,...,G_4)=1 in Q[q]. For a five-wheel every G_i=q-3. Symmetric disks can have all five G_i equal to a high-degree polynomial. The relevant question is only whether their gcd is divisible by q-4.

If all G_i(4) vanish, then all B_i(4) equal A(4)/2. In the minimal-counterexample setup Y is colorable because it has fewer vertices than H; hence this common value is positive. This recovers the earlier exceptional symmetric ray.

## 3. Why formal polynomial constraints are insufficient

The following are formal polynomials, not claimed to be realizable by a planar disk:

    G_i(q)=(q-3)(q-4),
    B_i(q)=(q-4)^2+1,
    A(q)=(q-5)(q-4)+2,

for every i. They obey every displayed polynomial Birkhoff–Lewis relation and are monic of the same degree. At q=4 they give A=2, every B_i=1, and every G_i=0.

They even have nonnegative coefficients in the natural shifted falling-factorial bases:

    G_i=(q-3)_2,
    B_i=(q-4)_2+(q-4)_1+1,
    A=(q-5)_2+2(q-5)_1+2.

These bases encode assignments to the fixed colors together with independent classes assigned new colors. Thus the identities, monicity, integer values, positivity for allowed integer q, and this coefficient positivity do not alone exclude the exceptional ray. Actual planar realizability must be used.

## 4. The local comparison lemma

A patch P in a disk with a fixed boundary has a polynomial F_P^pi(q) for each proper boundary equality pattern pi. Only patterns using at most four colors matter at q=4.

Suppose a simpler patch Q with the same labeled boundary satisfies

    F_P^pi(4) >= c F_Q^pi(4)    for every such pi,

with c>0. For any graph D on the other side of the boundary,

    chi_(D union P)(4) >= c chi_(D union Q)(4).

The proof is termwise: sum the number of extensions in P or Q over the actual labeled boundary colorings induced by colorings on D. Each multiplicity is nonnegative.

The same inequality holds when additional exterior vertices are precolored. Therefore, for an exterior marked pentagon, simultaneous vanishing of all five G_i for the larger graph implies simultaneous vanishing for the smaller replacement.

This can be stored as a polynomial certificate

    F_P^pi(q)-c F_Q^pi(q)=s_pi+(q-4)R_pi(q),  s_pi>=0.

Only positivity of the residue s_pi is required, not coefficientwise positivity away from q=4. Rational constants can be cleared by a positive denominator.

For a minimal uncolorable planar graph, a legal planar replacement with fewer vertices and this domination property excludes P. This is a boundary-polynomial formulation of local reducibility. A collection of such certificates is not a full proof without a coverage or descent theorem.

### Degree four versus degree five

Let D have a boundary quadrilateral and let H add its central vertex. Let D/d denote identification of the endpoints of a diagonal; a loop gives chromatic polynomial zero. Pointwise counting gives the exact identity

    chi_H(q)=(q-4)chi_D(q)+chi_(D/d_0)(q)+chi_(D/d_1)(q).

At q=4 the first term disappears and both remaining terms have nonnegative coefficients. In a legal planar quadrilateral reduction, at least one diagonal identification is loopless.

For a pentagonal boundary the corresponding exact identity is

    chi_H(q)=(q-5)chi_D(q)+sum_(i=0)^4 chi_(D/d_i)(q).

At q=4 the coefficient q-5 is -1, not zero. The missing strict inequality is precisely

    sum_i chi_(D/d_i)(4)>chi_D(4).

No generic positivity argument should silently discard this negative term.

## 5. A cap that is exactly twice the empty disk at q=4

The boundary is v_0,...,v_4. Add an inner five-cycle u_0,...,u_4 and a vertex z. Besides the two cycle edge sets, add

    u_i v_i,  u_i v_(i-1),  z u_i    (i mod 5).

This cap has six interior vertices. It is a disk triangulation with 25 edges and 15 triangular faces.

Every proper four-coloring of its boundary extends in exactly two ways.

There are only two types up to boundary rotations and color permutations. With colors 0,1,2,3, the complete extension lists (center z; inner ring u_0,...,u_4) are:

| Boundary | Extensions |
|---|---|
| (0,1,0,2,3) | (0; 2,3,2,3,1), (1; 2,3,2,3,0) |
| (0,1,0,1,2) | (0; 1,2,3,2,3), (1; 3,2,3,2,0) |

They can also be obtained by fixing z and list-coloring the inner cycle. This proves the cap property independently of a general four-color theorem.

The full boundary polynomials, constant coefficient first in the verifier, are

    A_C(q)=q^6-20q^5+175q^4-865q^3+2559q^2-4282q+3130,
    B_C(q)=q^6-20q^5+174q^4-846q^3+2426q^2-3877q+2678,
    G_C(q)=q^6-20q^5+173q^4-827q^3+2293q^2-3472q+2226
          =(q-3)(q^5-17q^4+122q^3-461q^2+910q-742).

All B_i equal B_C and all G_i equal G_C. Polynomially, G_C=2B_C-A_C; at q=4 all three are 2, including the formal A specialization.

Thus for every exterior graph D sharing exactly the boundary cycle, write H=D union C. Then

    chi_H(4)=2 chi_D(4).

More generally, for every fixed precoloring elsewhere in D the extension counts are multiplied by two. In particular, if this cap occurs inside a disk Y, deleting its six interior vertices gives Y' with

    G_i^Y(4)=2 G_i^(Y')(4),    for every outer marked pattern i.

This is an exact common-root-preserving reduction. It does not require a rotation-invariant exterior graph.

The polynomial version is

    chi_H(q)=2 chi_D(q)+(q-4)R_D(q),    R_D in Z[q].

Simply adding this cap to a graph is not a proof that an original star cap was colorable: the cap changes the extension problem. The useful direction is deletion of an already present cap.

## 6. General annular transfer, without symmetric input

For the annulus consisting of the two five-cycles and cross edges above, let primed values be the outer response and unprimed values the inner disk response. At q=4, exact enumeration gives

    A'=-2A+2 sum_i B_i,
    B'_i=B_i+2B_(i+2)+B_(i-1)+2G_(i-1),
    G'_i=2B_i+G_i+G_(i-1).

Consequently

    [sum B'; sum G'] = [[4,2],[2,2]] [sum B; sum G].

The aggregate formula requires no symmetry of the input. In particular

    sum_i G'_i(4)=2 sum_i (B_i(4)+G_i(4)).

Capping the outer ring by a central vertex therefore yields twice the inner disk's four-color count, as above.

The verifier constructs the full 11-by-11 polynomial transfer matrix by rook inclusion–exclusion on forbidden assignments of colors to boundary blocks. It checks that the six-dimensional Birkhoff–Lewis subspace is invariant for every q. In coordinates (A,b_0,...,b_4), its specialized determinant is 484, so it is invertible over Q[q]_(q-4).

This invertibility concerns the full six-component response. By itself it is not a proof that the five prescribed G components cannot all vanish; their joint kernel is a line. The explicit positive G'_i formula is the relevant additional detector.

The cap property does not extend blindly to other ring lengths. The same construction on a six-cycle has zero extensions for the proper boundary pattern (0,1,0,1,2,3).

## 7. All twenty legal one-edge flips have smaller positive replacements

The cap has 20 interior edges. Each is flippable in its two incident triangular faces. The twenty flips fall into three symmetry classes: ten cross edges, five inner-ring edges, and five central spokes.

For the three representatives the exact q=4 responses are:

| Removed edge -> added edge | B_0,...,B_4 | G_0,...,G_4 | Smaller dominating replacement |
|---|---|---|---|
| v_0u_0 -> v_4u_1 | (0,2,1,4,4) | (0,1,3,6,2) | C5 plus d_0 |
| u_0u_1 -> zv_0 | (1,3,3,1,3) | (2,4,2,2,2) | Bare C5 |
| zu_0 -> u_1u_4 | (3,6,3,2,2) | (5,5,1,0,1) | C5 plus d_3 |

"Dominating replacement" means the original flipped patch's count is at least the replacement count pointwise, with c=1. The replacement is smaller by six interior vertices.

For the bare cycle every boundary count is 1. For C5 plus d_j, the B count is zero exactly at B_j and the G count is zero exactly at G_j,G_(j-1); all other counts are 1. Comparing these vectors with the table verifies all inequalities.

Rotating or reflecting gives all 20 certificates. The second row is asymmetric but has full positive support; the first and third do not have full support and require a diagonal replacement. This is why arbitrary flip invariance or positivity must not be assumed.

The verifier generates each flip from the explicit list of faces, checks all ten boundary residues, and finds the positive replacement. For the three representatives it independently computes all eleven full extension polynomials and checks the polynomial Birkhoff–Lewis identities.

These are verified finite configurations, not an assertion that every triangulation contains one of them or that these configurations are new to the reducibility literature.

## 8. Scope and the remaining theorem

Established in this continuation:

1. Exact all-q boundary identities and equivalent common-root ideals.
2. The local pointwise comparison principle, including marked exterior boundary conditions.
3. A six-vertex cap whose removal preserves every marked q=4 extension count up to multiplication by 2.
4. A general, not merely symmetric, annular transfer formula.
5. Positive smaller replacements for all 20 legal one-edge flips of the cap.
6. A formal counterexample showing that the general polynomial identities and natural coefficient positivity do not alone prove realizability/nonvanishing.

The missing global input is a coverage/descent theorem: an arbitrary minimal common-root obstruction must admit an appropriate legal smaller replacement, or a separate structural argument must rule out the remaining core. This has not been established here. The intended advance would be a uniform symbolic family of q=4-safe reductions, rather than simply another large enumeration of isolated reducible configurations.

An open zero-free neighborhood of q=4 is not an appropriate substitute: Royle constructs planar triangulations with real chromatic roots arbitrarily close to 4. This does not rule out point-specific algebraic proofs; it motivates working at the exact specialization.

## 9. Reproduction and provenance

Run with Python 3.10+ and no third-party dependencies:

    python verify_common_root.py > exact_results.json
    python verify_flips.py > one_flip_certificates.json

The first script checks all 240 actual labeled proper four-color boundary assignments, constructs the full polynomial annular transfer, verifies its six-state restriction, compares the cap polynomials against an independent color-class enumeration, and checks the explicit formal obstruction. The second verifies all 20 flips and three representative full polynomial response vectors.

Polynomial coefficients in JSON are in ascending powers of q. The algorithms are exact small-patch diagnostics, not efficient general chromatic-polynomial algorithms.

Sources and relation to earlier work:

- The attached earlier README, *Four-color nonvanishing: boundary pairings and the pentagonal obstruction*, supplies the q=4 six-state reduction, exceptional ray, and symmetric annulus calculation. This continuation proves their polynomial/general-input refinements and checks local replacements.
- G. D. Birkhoff and D. C. Lewis, *Chromatic polynomials*, Transactions of the AMS 60 (1946), 355–451; W. T. Tutte, *On the Birkhoff-Lewis equations*, Discrete Mathematics 92 (1991), 417–425. The underlying boundary-polynomial framework is classical.
- G. F. Royle, *Planar triangulations with real chromatic roots arbitrarily close to four*, arXiv:math/0511304; Annals of Combinatorics 12 (2008), 195–210. Relevant to the distinction between exact specialization and a uniform root-free neighborhood.

No novelty or completeness claim is based on the finite calculations alone.
