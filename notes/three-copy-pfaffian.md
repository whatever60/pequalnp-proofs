# Between 37 and 46 Pfaffians for three copies of $K_{3,3}$

Let $p_t$ be the minimum number of Pfaffians in a real linear combination that equals the perfect-matching polynomial of $t$ disjoint copies of $K_{3,3}$, with a separate indeterminate on every edge. Priyanshu Pant and Ranveer Singh prove $p_2=13$ and ask for $p_3$ in the concluding section of *An Odd Pfaffian Number*. Together with $p_1=4$, their results give a product construction with 52 terms. Slicing a three-copy formula and applying $p_2=13$ gives the lower bound 35. [Pant and Singh, §§2–5](https://arxiv.org/html/2609.22928v2)

**Theorem.** $37\le p_3\le46$. The 46-term construction has coefficients in $\{-1/8,1/8\}$. In particular $p_6\le 46^2=2116$, improving on $13^3=2197$ from three optimal pairs. The exact value of $p_3$ is still open.

## The six matching coordinates

Write $X=(x_0,\ldots,x_5)$ for the six perfect-matching monomials of one copy. Its permanent is $L(X)=\sum_i x_i$. A signed determinant is a linear form in $X$ with six coefficients in $\{1,-1\}$ whose product is $-1$. Every such vector occurs. Indeed, each edge appears twice across the six matchings, so the product of the coefficients is the product of the six permutation signs. The converse is Pant and Singh's Lemma 2. Thus a formula for $t$ copies is a linear combination of products of $t$ such forms, one on each copy. Testing each copy on a single permutation matrix isolates any given matching coefficient. [Pant and Singh, §2](https://arxiv.org/html/2609.22928v2#S2)

## A 46-term construction from one cubic

Partition the six matching coordinates into $\{0,1\}$, $J=\{2,3,4\}$ and $\{5\}$. Put $u_i=L-2x_i$, $p=u_0$, $r=u_1$, $z=u_5$, and set

$$
q=L-2\sum_{j\in J}x_j,\qquad
w_{ij}=L-2(x_i+x_j+x_5)\quad(i\in\{0,1\},\ j\in J).
$$

Each form flips one or three of the six signs. The three copies are coupled by the identity

$$
\begin{aligned}
8L^3={}&-3z^2q-3zq^2-q^3
       +3z\sum_{j\in J}u_j^2+3z(p^2+r^2)\\
     &+6u_2u_3u_4+6qpr+3pr(p+r)
       -\sum_{i=0}^1\sum_{j\in J}w_{ij}^3 .
\end{aligned}
$$

To verify it, write $S=\sum_{j\in J}u_j=2L+q$, $A=p+q$, and $B=r+q$, so $z+A+B=S$. The six $w_{ij}$ are the $u_j-A$ and the $u_j-B$. Expand their cubes and replace $6u_2u_3u_4$ by $S^3-3S\sum_j u_j^2+2\sum_j u_j^3$. The individual cubes cancel, and the coefficient of $\sum_j u_j^2$ vanishes because $z+A+B=S$. Expanding what remains with $z=S-A-B$ gives $(S-q)^3=8L^3$. This calculation works over every commutative ring.

Polarize over the reals and put the three independent matching vectors in the three arguments. For example, $3z^2q$ gives the three choices of the argument carrying $q$. The term $6qpr$ gives all six permutations of $q,p,r$. In displayed order the nine groups contribute

$$
3+3+1+9+6+6+6+6+6=46
$$

signed products, all with numerator $1$ or $-1$. Dividing by eight gives $L(X)L(Y)L(Z)$, the required perfect-matching polynomial. The formal proof also gives explicit edge signings for all 46 terms and checks every one of the $6^3$ matching coefficients. A symmetry-restricted search identified the construction.

## A lower bound that counts two contractions at once

Use Pant and Singh's sixteen normalized odd sign vectors. For $a\in\mathbb F_2^4$ set $s_i=(-1)^{a_i}$ and $o_a=(1,s_1,s_2,s_3,s_4,-\prod_i s_i)$. An overall sign goes into the scalar. Define the even probe $e_x$ by the same rule with the final minus changed to a plus. Direct dot products give

$$
U(x,a)=\tfrac14\langle e_x,o_a\rangle\in\{0,1,-1\},
\qquad R(x)=\tfrac12\langle e_x,\mathbf1\rangle.
$$

Here $R(0)=3$, and $R(x)\in\{1,-1\}$ at the other fifteen points. Write $B_a=\{x:U(x,a)\ne0\}$. These are the translates of $\{0,e_1',e_2',e_3',e_4',(1,1,1,1)\}$, where the $e_i'$ are the four coordinate basis vectors. Each block has six points, each point lies in six blocks, and distinct blocks meet in two points. Contract any one coordinate with $e_x$ and divide by $\langle e_x,\mathbf1\rangle$. The surviving terms form a formula for the remaining copies. If $d(x)$ terms survive, $k$ terms were present, and $m_b$ were of type $b$ in this coordinate, double counting gives

$$
\sum_x d(x)=6k,\qquad
\sum_{x\in B_b}d(x)=2k+4m_b.
$$

In particular, applying $d(x)\ge13$ to the first identity recovers the benchmark $k\ge\lceil16\cdot13/6\rceil=35$. [Pant and Singh, §4](https://arxiv.org/html/2609.22928v2#S4)

**One copy.** Let $d$ be the number of terms and $u$ the number surviving at zero. Then $2d+u\ge11$. To see this, the blocks of a formula must cover all sixteen points. Three blocks cover at most $6+4+4=14$, so $d\ge4$. At $d=4$, remove any term. Among the at least two uncovered points one is nonzero, and only the removed term contributes there. The rescaled coefficient of that term therefore has absolute value one in the probe equations $\sum_i(2c_i)U(x,a_i)=R(x)$. At zero a sum of $u\le4$ signs must equal three, forcing $u=3$. At $d\ge5$, the nonzero target at zero gives $u\ge1$.

**Two copies.** If $k$ terms occur and $h$ survive the zero probe on the second copy, then

$$
2k+h\ge33.
$$

For $k\ge15$ the zero probe itself leaves at least four terms. For $k\le14$ choose an unused first-coordinate block $B_b$. Apply the one-copy inequality to each of the six formulas obtained at $x\in B_b$. Every original term is counted twice, since its first block meets $B_b$ in two points. So is every term surviving the second zero probe. Summing gives $4k+2h\ge66$.

**Three copies.** Suppose $k\le36$. Each first-coordinate slice has at least thirteen terms by Pant and Singh's two-copy theorem. Thus $2k+4m_b\ge78$ and $m_b\ge2$ for every type. This holds in every coordinate. Since ten types avoid each probe, any slice contains at most $k-20\le16$ terms.

Let $L_x$ count survivors at $x$ on the first copy, $R_0$ survivors at zero on the last, and $H_x$ survivors of both. Applying the two-copy inequality after the first contraction gives $2L_x+H_x\ge33$ for every $x$. Summing gives $12k+6R_0\ge16\cdot33=528$, hence $R_0\ge16$. Exchanging the first and last copies yields $L_0\ge16$. Contracting at both zero probes leaves a one-copy formula, so $H_0\ge4$. Consequently the summand at zero is at least $2\cdot16+4=36$. We obtain

$$
531=15\cdot33+36\ \le\ \sum_x(2L_x+H_x)
=12k+6R_0\ \le\ 12\cdot36+6\cdot16=528.
$$

This rules out 36 terms, including formulas with arbitrary real coefficients and repeated signings.

## Consequences for more copies

Multiplying independent formulas gives $p_{s+t}\le p_sp_t$. With $p_0=1$, the construction gives $p_{3r+j}\le46^r p_j$ for $j=0,1,2$. Therefore the asymptotic upper bound per copy improves from $\sqrt{13}$ to $\sqrt[3]{46}$. In the other direction, the sixteen contractions and six incidences per term give $6p_{t+1}\ge16p_t$, hence $p_{3+r}\ge\lceil37(8/3)^r\rceil$. Pant and Singh proved the exponential lower bound $(8/3)^t$ for this family. [Pant and Singh, *Exponential Lower Bounds for the Pfaffian Number of Graphs*](https://arxiv.org/abs/2605.21077)

## The same number on a connected graph

Pant and Singh also construct a connected, cubic, bipartite, matching-covered graph $G_t$ of genus $t$ by joining $t$ copies cyclically. Their earlier paper gives $\operatorname{pf}(G_t)\ge p_t$, and Appendix A.3 of their later paper gives equality for $t=2$. The signing argument extends to every $t$. In particular, **their connected genus-three graph also has Pfaffian number between 37 and 46**. [The cyclic construction, Theorem 4.4](https://arxiv.org/html/2605.21077v3#S4.SS2) · [The two-copy extension, Appendix A.3](https://arxiv.org/html/2609.22928v2#Pt0.A1.SS3)

Here is a more general form. Start with disjoint balanced bipartite graphs $H_i$ having perfect matchings and mark an edge $a_i b_i$ in each, with $a_i$ a row and $b_i$ a column. Remove each marked edge and add a column $x_i$, a row $y_i$, and edges $a_i x_i$ and $y_i b_i$. Between the new rows and columns put any bipartite graph $C$ containing all the diagonal edges $y_i x_i$. Call the result $G$ and write $H=\bigsqcup_i H_i$. Then

$$
\operatorname{pf}(H)\le\operatorname{pf}(G)
\le\operatorname{pf}(H)\operatorname{pf}(C).
$$

**Proof.** A perfect matching of $G$ uses both outer edges $a_ix_i,y_ib_i$ at an index or uses neither, by row-column balance inside $H_i$. Contract the selected pairs to the marked edges. What remains is a matching $M$ of $H$ and a matching of the new rows and columns on the complementary index set. Complete the latter to a perfect matching $N$ of $C$ by taking the diagonal at every selected index.

Take one signing from a formula for $H$ and one from a formula for $C$. Multiply rows of the latter by signs so that all its diagonal signs are positive, absorbing the overall determinant sign into its scalar. On $G$ keep both sets of retained signs and give each outer pair a product equal to the negative of the old marked-edge sign. The coefficient of the original matching of $G$ in this signed determinant is exactly the product of the signed coefficients of $M$ and $N$. Indeed, in the permutation for $(M,N)$, expanding a marked edge exchanges the columns assigned to $a_i$ and $y_i$. Each such transposition cancels the minus on the outer pair. Summing over pairs of signings with the product scalars now gives coefficient one for every matching of $G$.

For the reverse inequality, set off-diagonal edges of $C$ to zero, its diagonal weights to one, and the two outer weights at $i$ to the old marked-edge variable and one. Each matching of $H$ then has exactly one lift and the permanent specializes to that of $H$. Every signed determinant likewise specializes to a signed determinant of $H$ up to an overall sign. If its middle edge has sign $d_i$ and the outer signs are $v_i,w_i$, the common factor is $\prod_i d_i$, and the restored edge has sign $-v_iw_i/d_i$. Specializing a formula for $G$ therefore gives a formula of the same length for $H$. This proves both inequalities.

Whenever $C$ has a Pfaffian signing, equality follows. For the cyclic construction with $t\ge2$, $C$ consists of the diagonal and a cyclic shift. Its two perfect matchings are the diagonal and the shift. Give all diagonal edges sign $+1$ and choose the product of the shift-edge signs to be $(-1)^{t-1}$. This cancels the permutation sign of the shift and proves $\operatorname{pf}(G_t)=p_t$.

## Formal verification

The Lean file states the numerical bounds on the disjoint union directly for arbitrary real $3\times3$ edge-weight matrices. It includes the weighted inequality, the cubic identity, both directions of the passage between graph signings and matching coefficients, and the tensor-power construction. [Lean proof](../lean/PEqualNP/Research/ThreeCopyPfaffian.lean)
