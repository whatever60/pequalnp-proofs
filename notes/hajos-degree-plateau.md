# Xie’s compressed Hajós sequence has constant Nullstellensatz degree seven

Ying Xie constructs graphs $G_t$ with $24+4t$ vertices and studies the minimum coefficient degree $N(G_t)$ of a Nullstellensatz certificate of non-three-colorability over $\mathbb F_2$. For the deterministic rule in equation (27), Xie proves $N(G_0)=N(G_1)=7$ and $N(G_{t+1})\in\{N(G_t),N(G_t)+3\}$. The paper explicitly leaves the asymptotic growth of this sequence open. The construction grew out of a question of Li, Lowenstein and Omar about the effect of a Hajós join on degree. [Xie, Proposition 8.3 and §9](https://arxiv.org/html/2609.14865v1#S8.SS3) · [Li, Lowenstein and Omar, Problem 3.5](https://arxiv.org/abs/1503.04680)

**Theorem.** $N(G_t)=7$ for every $t\ge0$. For every $t\ge1$, the same 26-vertex graph $B$ is a retract of $G_t$. Both conclusions continue to hold if, after the prescribed first seven rounds, each round uses any adjacent true-twin pair and any allowable set of vertices to duplicate.

A retraction consists of graph homomorphisms $s:B\to G_t$ and $r:G_t\to B$ with $rs=\mathrm{id}_B$. This implies that $s$ embeds $B$ as an induced subgraph. It also gives homomorphisms between any two positive rounds, in both directions. One degree-seven certificate with at most 3,557 monomial-edge terms in the vertex quotient therefore works by substitution throughout the sequence.

## Which edges survive a compression?

Two adjacent vertices $a,b$ are **true twins** when every other vertex sees both or neither. Xie deletes $ab$ in two copies of a graph $G$, identifies the copies of $a$, and joins the two copies of $b$. For a set $U$ containing $b$ and avoiding $a$, the two copies of each vertex outside $U$ are identified. Call the old copy the left side. Among left vertices the only change is the deletion of $ab$.

Every compression admits a homomorphism back to $G$. Fix the left vertices, send the right copy of $b$ to $a$, and send every other right vertex to its original label. The bridge then maps to $ba$. Every retained right edge incident with the copy of $b$ maps to an edge by the true-twin condition. This is Xie’s fold from Proposition 8.2. [Xie, §8.2](https://arxiv.org/html/2609.14865v1#S8.SS2)

Write $S(G)$ for the spanning subgraph consisting of edges that belong to an induced three-vertex path. Equivalently, an edge $xy$ belongs to $S(G)$ if some third vertex is adjacent to exactly one endpoint.

**Persistence lemma.** If $H$ is a compression of $G$, the left inclusion takes $S(G)$ into $S(H)$. Indeed, in an induced path $y-x-z$, vertex $z$ distinguishes $x$ from $y$, and vertex $y$ distinguishes $x$ from $z$. Neither path edge can be the deleted twin edge. The old nonedge $yz$ stays absent. Thus the same three vertices still induce the same path. The argument applies to any update that deletes true-twin edges, preserves old nonedges, and adds new vertices.

## The fixed retract

Use Xie’s zero-based labels. Define $B$ to be the subgraph of $G_1$ induced on labels $0,\ldots,25$. It has 26 vertices and 46 edges. The two omitted labels 26 and 27 form the duplicated spare edge. The map $r_1:G_1\to B$ takes $26\mapsto11$, $27\mapsto12$ and fixes $B$. The two endpoints and their respective originals have the same outside neighbors, and $11,12$ are adjacent.

The first seven rounds can be reconstructed from the following choices. Xie selects the lexicographically first eligible edge $(a,b)$, the first disjoint eligible spare edge $(u,v)$, and the least common external neighbor $w$ of $a,b$. The duplicated set is $\{b,w,u,v\}$. Its new labels are appended in increasing order of the old labels.

| Round | Selected edge | Spare edge | $w$ |
|---|---|---|---:|
| 1 | 9, 10 | 11, 12 | 2 |
| 2 | 11, 12 | 20, 21 | 3 |
| 3 | 20, 21 | 22, 23 | 15 |
| 4 | 22, 23 | 26, 27 | 16 |
| 5 | 26, 27 | 30, 31 | 3 |
| 6 | 30, 31 | 34, 35 | 15 |
| 7 | 34, 35 | 38, 39 | 16 |

Define $s:B\to G_7$ by fixing all labels except these nine.

| Old label | 3 | 11 | 12 | 15 | 16 | 20 | 21 | 22 | 23 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Image | 28 | 41 | 27 | 32 | 36 | 45 | 31 | 49 | 35 |

Two finite checks suffice. First, $s$ sends all 46 edges into $S(G_7)$. The graph $G_7$ has 52 vertices and 156 edges. Its only true-twin edges are $(38,39),(42,43),(46,47),(50,51)$. Second, composing the folds from round seven back to round one, followed by $r_1$, sends $s(i)$ to $i$ for all 26 labels. The independent checker reconstructs the graphs from the two closed diamond chains defining the seed, computes the choices, and checks both assertions. [Verification code](data/hajos-degree/check.py)

Write $r_t:G_t\to B$ for the composite of the backward folds and $r_1$. For $1\le t\le7$, compose $s$ with the folds from $G_7$ down to $G_t$. The resulting section $s_t$ satisfies $r_t s_t=\mathrm{id}_B$. For $t>7$, retain the same 26 labels along the left inclusions. The persistence lemma keeps every image edge in $S(G_t)$, and every later fold fixes those labels. This proves the retraction in every round. Only the first seven choices were used.

## Transfer to algebraic certificates

In Bayer’s encoding the vertex generator is $x_v^k-1$, and the generator for an edge $uv$ is $q_k(x_u,x_v)=\sum_{j=0}^{k-1}x_u^{k-1-j}x_v^j$. A graph homomorphism $f:H\to J$ carries a certificate on $H$ to one on $J$ by substituting $x_v\mapsto x_{f(v)}$. Every generator maps to a generator. Combining terms can only decrease the total degree of a multiplier and the number of monomial terms.

Consequently $G_t$ and $G_1$ admit certificates at exactly the same coefficient degrees for every $t\ge1$. This equivalence holds over every field and for every color parameter $k$. For $k=3$ over $\mathbb F_2$, Xie supplies a degree-seven upper certificate on $G_1$, a degree-seven upper certificate on $G_0$, and a lower witness on $G_0$ excluding smaller degrees. The fold $G_1\to G_0$ supplies the matching lower bound on $G_1$. This proves the numerical theorem. It also shows why changing the choices after round seven cannot produce a rise from seven to ten. Whether another construction realizes that rise remains open. [Xie, §§8–9](https://arxiv.org/html/2609.14865v1#S9)

## Verification

The Lean development checks the construction of the seed, the deterministic prefix, the finite section and retraction, persistence under arbitrary later compressions, and the certificate-degree transfer. The numerical specialization uses Xie’s finite base result. [Lean proof](../lean/PEqualNP/Research/HajosPlateau.lean)

The standalone Python checker verifies the graph witness without dependencies. Given Xie’s original arXiv source tarball, it also checks the 189-term and 3,557-term upper certificates and all 814,875 edge multiples against the 125,745-entry lower witness. Arithmetic takes place in the quotient $x_v^3=1$. The upper identities lift to the ordinary polynomial ring by division by the monic vertex generators. For the lower bound, the edge generator has grade two modulo three, so only multipliers of degree congruent to one can contribute to the constant grade. Among degrees below seven only one and four contribute. [Source archive](https://arxiv.org/src/2609.14865v1) · [Checker](data/hajos-degree/check.py)


From the repository root, the structural check, the optional base audit, and the Lean build can be reproduced with

```sh
python3 notes/data/hajos-degree/check.py
python3 notes/data/hajos-degree/check.py /path/to/2609.14865v1.tar
(cd lean && lake build PEqualNP.Research.HajosPlateau)
```
