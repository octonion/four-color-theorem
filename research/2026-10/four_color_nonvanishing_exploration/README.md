# Four-color nonvanishing: boundary pairings and the pentagonal obstruction

Research exploration, 25 October 2026.

**Status.** This is not an independent proof of the four-color theorem. The scalar identities, chromatic-algebra framework, and five-ring linear constraints belong to existing literature. The arguments below are self-contained derivations and exact computational checks; no novelty claim is made. The unresolved step is to exclude a particular nonzero boundary response for actual planar disks without invoking the four-color theorem. An infinite family of disk triangulations is handled directly by an explicit positive transfer matrix.

## 1. The binary-Laplacian polynomial

Let H be a finite loopless graph with n vertices and m edges. Parallel edges are allowed. For an edge subset A, let L_A be its **unreduced** Laplacian over F_2 and let nu(A) be its nullity. Set

\[
 Q_H(q)=\sum_{A\subseteq E(H)}(-1)^{|A|}q^{\nu(A)},\qquad
 Z_H=(-1)^nQ_H(-2).
\]

The established Penrose/Tutte specialization gives

\[
 Z_H=2^{m-n}\chi_H(4).
\]

For a plane graph G with dual H, Q_H is the classical Penrose polynomial P(G;q). This is the classical polynomial, not the generalized perfect-matching polynomial with an arbitrary matching. For a simple plane triangulation H,

\[
 Z_H=4^{n-3}\chi_H(4).
\]

For simple H, Q_H is monic: nullity n means L_A=0, and its off-diagonal entries then force A to be empty. Thus Q_H is nonzero as a polynomial without using colorability. This does not imply nonvanishing at -2. For example,

\[
 Q_{K_5}(q)=q(q-4)(q-2)(q-1)(q+2).
\]

A sufficient stronger condition is coefficientwise nonnegativity of (-1)^n Q_H(-x) for appropriate plane H. This is related to the existing Penrose sign-alternation conjecture, not a newly proposed theorem.

### A derivation of the specialization

Write c(A) for the number of components and b(A) for the binary bicycle dimension. Then nu(A)=c(A)+b(A). The binary bicycle evaluation of the Tutte polynomial is

\[
 T_{H[A]}(-1,-1)=(-1)^{|A|}(-2)^{b(A)}.
\]

Using its subset expansion,

\[
\begin{aligned}
Q_H(-2)
 &=\sum_A(-2)^{c(A)}T_{H[A]}(-1,-1)\\
 &=\sum_{B\subseteq E}2^{m-|B|}(-2)^{|B|-n+2c(B)}\\
 &=(-1)^n2^{m-n}\sum_B(-1)^{|B|}4^{c(B)}.
\end{aligned}
\]

The final sum is chi_H(4).

## 2. Exact boundary response and gluing

A graph piece X has k>=1 labeled boundary vertices and an interior vertex set. Split a state Laplacian as

\[
 L_A=\begin{pmatrix}A_0&C\\C^T&D\end{pmatrix}.
\]

Define the relation of boundary potentials and currents

\[
 \Lambda_A=\{(x,j):\exists y,\ Dy+C^Tx=0,\quad j=A_0x+Cy\}
 \subseteq\mathbb F_2^k\oplus\mathbb F_2^k,
\]

and the invisible interior nullity

\[
 z_A=\dim(\ker D\cap\ker C).
\]

The relation Lambda_A is Lagrangian for

\[
 \omega((x,j),(x',j'))=x\cdot j'+j\cdot x'.
\]

It contains e=(1,...,1;0,...,0).

**Proof.** The interior-harmonic potential space has dimension k+z_A, because the rank of [C^T,D] is |I|-z_A. Its map to boundary potential/current pairs has kernel dimension z_A. Hence Lambda_A has dimension k. Symmetry of L_A gives isotropy. The constant potential gives e.

Suppose X and Y meet exactly in their labeled boundary and have disjoint edge sets. For states A in X and A' in Y,

\[
 \nu(L_{A\cup A'})=z_A+z_{A'}+\dim(\Lambda_A\cap\Lambda_{A'}).
\]

Indeed, a global harmonic potential has matching boundary potentials and cancelling currents. In characteristic two, opposite currents are equal. Each fixed boundary pair has 2^(z_A+z_A') interior lifts.

Define an integer vector indexed by Lagrangians containing e:

\[
 b_X(\Lambda)=(-1)^{|V(X)|}\sum_{A:\Lambda_A=\Lambda}
                 (-1)^{|A|}(-2)^{z_A}.
\]

With

\[
 K_k(\Lambda,\Lambda')=(-1)^k(-2)^{\dim(\Lambda\cap\Lambda')},
\]

the gluing identity is

\[
 \boxed{Z_{X\cup Y}=b_X^T K_k b_Y.}
\]

## 3. Positive-semidefinite pairing: proof

Quotient e-perp by the span of e. The result is a symplectic space of dimension 2l, with l=k-1. Lagrangians containing e correspond to its Lagrangians.

Let M_l(L,L')=(-2)^(dim(L intersection L')). Then

\[
 M_l=a_l\Pi_l,\qquad
 a_l=\prod_{j=0}^{l-1}(-2-2^j),
\]

where Pi_l is an orthogonal projection. The empty product and Pi_0 both equal 1.

To prove this, let W be the span of the incidence columns of isotropic (l-1)-subspaces in Lagrangians. Each such subspace lies in exactly three Lagrangians. For any fixed Lagrangian L, their intersection dimensions with L are d+1,d,d. Thus

\[
 (-2)^{d+1}+2(-2)^d=0,
\]

so M_l kills W.

Let N_d be the incidence matrix of isotropic d-subspaces in Lagrangians. The Gaussian-binomial identity

\[
 t^r=\sum_{d=0}^r{r\brack d}_2\prod_{j=0}^{d-1}(t-2^j)
\]

gives

\[
 M_l=a_l I+\sum_{d<l}\left(\prod_{j<d}(-2-2^j)\right)N_dN_d^T.
\]

Each image im N_d for d<l is contained in W: sum the incidence columns of all (l-1)-spaces containing a fixed d-space and divide by their constant positive incidence multiplicity. Hence M_l acts by a_l on W-perp and by zero on W.

Returning to K_k,

\[
 \boxed{K_k=\kappa_k\Pi_{k-1},\qquad
 \kappa_k=2\prod_{j=0}^{k-2}(2+2^j)>0.}
\]

Thus K_k is positive semidefinite. Defining psi_X=sqrt(kappa_k) Pi_(k-1)b_X gives

\[
 Z_{X\cup Y}=\langle\psi_X,\psi_Y\rangle.
\]

The dimensions are:

| k | Number of raw relations | Rank of K_k | kappa_k |
|---:|---:|---:|---:|
| 1 | 1 | 1 | 2 |
| 2 | 3 | 2 | 6 |
| 3 | 15 | 5 | 24 |
| 4 | 135 | 15 | 144 |
| 5 | 2295 | 51 | 1440 |

For k>=2 the rank is ((2^(k-1)+1)(2^(k-2)+1))/3. The rank is also the number of partitions of k labels into at most four blocks. This is consistent with the ordinary boundary-coloring state space; it is not by itself new information about colorability.

### Why positivity does not finish the problem

For a reflected double the scalar is a squared norm. General gluing pairs different vectors, which can be orthogonal even if both are nonzero.

Take X=K4 with all four vertices designated boundary, and Y a four-star with those leaves on its boundary. Both graphs are abstractly planar, but X cannot be embedded in a disk with all four boundary vertices on its perimeter. The union is K5. Exact calculation gives

\[
 \|\psi_X\|^2=6144,\qquad\|\psi_Y\|^2=2064,\qquad
 \langle\psi_X,\psi_Y\rangle=0.
\]

Compatible disk embeddings, not just abstract planarity, must enter any strict-positivity argument.

## 4. The pentagonal reduction: six dimensions

Let Y be a plane graph in a disk whose boundary is the cycle (0,1,2,3,4). It may have any number of interior vertices. Indices below are modulo 5. Let d_i={i,i+2}.

A proper boundary coloring with four available colors has one of ten equality patterns:

- B_i: exactly the pair d_i is equal, using four distinct colors altogether;
- G_i: the two disjoint pairs d_i and d_(i+1) are equal, using three colors altogether.

Use B_i and G_i also for the number of extensions of one fixed labeled representative of each pattern. Both types have 24 labeled representatives.

There are numbers a,b_0,...,b_4 such that

\[
 B_i=a+b_i,\qquad G_i=a+b_i+b_{i+1},
\]

or equivalently

\[
 \boxed{B_i+B_{i+1}-G_i=a\quad\hbox{independent of }i.}
\]

These are the classical five-ring Birkhoff--Lewis constraints, re-derived here; they are not claimed as new.

**Direct proof.** For a fixed boundary assignment alpha, expand the product of edge indicators 1-delta over all interior colorings:

\[
 N_Y(\alpha)=\sum_{A\subseteq E(Y)}(-1)^{|A|}4^{c_0(A)}
       \prod_{\text{boundary blocks of }A}\delta_{\text{colors equal on block}}.
\]

Here c_0(A) counts components disjoint from the boundary. In a disk the partition of boundary vertices induced by connected components is noncrossing. When alpha is proper on the five-cycle, any block containing adjacent vertices contributes zero. A block of size three necessarily contains adjacent vertices. Two disjoint allowable pairs are crossing diagonals, so cannot both be blocks of a noncrossing partition. Only the discrete partition and five single-diagonal partitions survive. This gives the displayed six-parameter expression.

Let H be obtained by adding a new vertex in the other disk and joining it to all five boundary vertices. Then

\[
 \chi_Y(4)=24\sum_i(B_i+G_i),\qquad
 \boxed{\chi_H(4)=24\sum_iG_i.}
\]

The central vertex has exactly one available color for a G-pattern and none for a B-pattern.

Consequently, if Y is colorable but H is not, then every G_i is zero. The five linear equations force all B_i to be the same positive integer c. Thus the only possible nonzero failure state is

\[
 \boxed{(B_0,...,B_4;G_0,...,G_4)=(c,c,c,c,c;0,0,0,0,0),\quad c>0.}
\]

Excluding this state for actual planar disks, without using four colors, is the exact missing statement. Nonnegativity and the Birkhoff--Lewis equations alone do not exclude it.

A useful quantitative consequence of the same equations is

\[
 \boxed{\sum_iG_i\ge\frac12\sum_i|B_i-B_{i+2}|.}
\]

Indeed G_i-G_(i+1)=B_i-B_(i+2) and the total variation of a nonnegative cyclic sequence is at most twice its sum. Any asymmetry among the B_i therefore certifies extension. The exceptional obstruction is entirely symmetric.

## 5. The exact cone obstruction

In variables (a,B_0,...,B_4), the nonnegative solution cone is

\[
 B_i\ge0,\qquad B_i+B_{i+1}\ge a.
\]

Its 12 primitive extreme rays are:

- a=-1, B=0 (one ray);
- a=0, B a coordinate unit vector (five rays);
- a=1, B the incidence vector of a minimal three-vertex cover of C5 (five rays);
- a=2, B=(1,1,1,1,1) (one ray).

For a>0, normalize a=1. The constraints become the fractional vertex-cover polyhedron of C5. Its extra half-integral vertex is B=(1/2,...,1/2), precisely the forbidden ray after rescaling. For a<=0, the remaining rays are immediate.

Only the final ray has sum G_i=0. This interpretation does not remove the obstacle: the final ray has integer multiples, so integrality alone does not eliminate it. A characterization of actual planar response vectors must add information beyond this cone. It is also not enough to exclude this ray from a proposed closed cone without first proving that the cone contains all realizable responses; limits of actual responses require care.

## 6. A completed nonvanishing calculation for an infinite family

Start with a disk consisting of a five-cycle and a central vertex adjacent to all five boundary vertices. Its symmetric response is B_i=c_0=0 and G_i=d_0=1.

Add an annulus with outer vertices b_i and inner vertices c_i, both forming five-cycles, and with cross edges b_i-c_i and b_i-c_(i-1). For a rotation-invariant inner disk, the new response is

\[
 \begin{pmatrix}c_{r+1}\\d_{r+1}\end{pmatrix}
 =\begin{pmatrix}4&2\\2&2\end{pmatrix}
 \begin{pmatrix}c_r\\d_r\end{pmatrix}.
\]

The entries are obtained by fixing one outer coloring and enumerating its compatible inner-cycle colorings. For the four-color outer pattern (0,1,0,2,3), there are four four-color inner assignments and two three-color assignments. For the three-color outer pattern (0,1,0,1,2), there are two of each.

The matrix is strictly positive. Therefore every added annulus preserves nonvanishing and makes both coordinates positive. This is a direct proof for this family, independent of the general four-color theorem.

For r>=1,

\[
 c_r=2^r F_{2r},\qquad d_r=2^r F_{2r-1},
\]

where F_0=0, F_1=1. Closing the outer boundary with a second central vertex gives a plane triangulation H_r with 5r+7 vertices and

\[
 \chi_{H_0}(4)=120,\qquad
 \boxed{\chi_{H_r}(4)=120\,2^r F_{2r-1}\quad(r\ge1).}
\]

The first annulus gives the icosahedral triangulation and 240 labeled four-colorings. This family calculation is not claimed to be new; it is a test of the positive-transfer strategy. Arbitrary triangulations do not have this annular structure.

## 7. What would complete an independent route

The algebraic goal is not another positive inner product: such structures already exist in the chromatic algebra. It is a **strict planar realizability theorem** excluding the one forbidden pentagonal ray.

Possible substantive inputs are:

1. A noncancellation theorem for the full boundary polynomial before specialization, strong enough to control evaluation at four.
2. A larger boundary state retaining connectivity data, together with a monotone or positive transfer that cannot land on the forbidden ray.
3. A cap-replacement inequality with proved nonnegative coefficients on the entire realizable planar cone and a separately proved strict term.

None of these inputs is established here for arbitrary planar disks. Finite-dimensional spanning identities do not imply a positive-cone decomposition. In particular, the June 2026 pentagon relations of Baldridge--McCarty are signed relations at loop value four; they cannot simply be substituted into the binary-Laplacian evaluation at minus two.

## 8. Reproducibility

Run with Python 3.10 or later, using only the standard library:

```
python boundary_response.py > exact_results.json
python pentagon_response.py > pentagon_results.json
```

The first script verifies the scalar identity on five small graphs, gluing identities, the orthogonality example, and the exact projection identity through symplectic dimension six (135 Lagrangians). It does not construct the full 2295-by-2295 matrix for five boundary vertices; that case is covered by the general algebraic proof above.

The second verifies examples of the pentagonal identities, enumerates the 12 cone rays with exact rational arithmetic, and computes the annular transfer matrix. The exponential state-sum algorithms are diagnostic, not efficient large-graph algorithms.

## References and provenance

- P. B. Kronheimer and T. S. Mrowka, *Tait colorings, and an instanton homology for webs and foams*, arXiv:1508.07205v1. Especially Theorem 1.1 and Questions 8.7--8.8.
- J. A. Ellis-Monaghan and I. Moffatt, *A Penrose polynomial for embedded graphs*, arXiv:1106.5279v3. The classical -2 evaluation and edge-coloring identity.
- R. Brijder and H. J. Hoogeboom, *Quaternary Bicycle Matroids and the Penrose Polynomial for Delta-Matroids*, arXiv:1210.7718v2. Penrose/Tutte and bicycle-space evaluations.
- L. H. Kauffman, D. S. Silver and S. G. Williams, *The Penrose-Kauffman Polynomial*, arXiv:2604.16635v1. Binary-Laplacian interpretation and sign questions.
- P. Fendley and V. Krushkal, *Link invariants, the chromatic polynomial and the Potts model*, arXiv:0806.3484v3. Positive trace pairing for the chromatic algebra at Q>=4.
- G. D. Birkhoff and D. C. Lewis, *Chromatic polynomials*, Transactions of the AMS 60 (1946), 355--451; W. T. Tutte, *On the Birkhoff-Lewis equations*, Discrete Mathematics 92 (1991), 417--425. Classical boundary-coloring constraints.
- S. Baldridge and B. McCarty, *New relations for the Penrose polynomial*, arXiv:2606.06643v1. Finite cap tests and signed pentagon/quadrilateral identities.

The general linear algebra, boundary derivations, cone calculation, and annular recurrence above were checked in this exploration, but their historical novelty has not been established.
