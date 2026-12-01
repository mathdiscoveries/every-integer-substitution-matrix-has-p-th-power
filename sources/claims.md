# Claims graded by the desk (`every-integer-substitution-matrix-has-p-th-power`)

Exactly the claims proved in `proof.md` (same folder), no more and no less.
Section and lemma numbers refer to `proof.md`.

## Notation

* $p$ is any prime; $d = p(p-1)/2 + 2$; for odd $p$, $p = 2h + 1$ (so
  $d = hp + 2$). $R = \mathbb Z_{(p)}$; $\nu_p$ is the $p$-adic valuation.
  $1/2$ means the inverse of $2$ modulo an odd $p$.
* $(a_k)_{k \ge 2}$ is any sequence of integers, $a_1 = 1$,
  $f(x) = x + \sum_{k \ge 2} a_k x^k/k!$.
* $J(i,j) = i!\,[x^i]\, f(x)^j/j! = B_{i,j}(1, a_2, a_3, \ldots)$ for
  $i, j \ge 0$ (partial Bell polynomial: sum over set partitions of
  $\{1,\ldots,i\}$ into $j$ blocks of the product of $a_{|\text{block}|}$).
  $J_n$ is the leading $n \times n$ block, rows and columns $0, \ldots, n-1$.
  $E_{i,j}$ is a matrix unit. Congruences of matrices are entrywise.
* $S(i,j)$ are the Stirling numbers of the second kind ($S(0,0) = 1$,
  $S(i,0) = S(0,j) = 0$ for $i, j > 0$), $S_n = (S(i,j))_{i,j=0}^{n-1}$; this is
  $J_n$ for $a_k = 1$ for all $k$.
* The Julia series $v^f = \sum_{m \ge 2} v_m x^m/m!$ of $f$ is the unique
  element of $x^2\mathbb Q[[x]]$ with $\exp(v^f\,d/dx)(x) = f$ (Section 7).

## Claims

**C0 (exp/log criterion; Lemma 8).** For every prime $p$, every $n \ge 1$,
every lower unitriangular $U \in M_n(\mathbb Z)$ and every integer $m \ge 0$:
$U^{p^{m+1}} \equiv I_n \pmod p$ if and only if $p^m \log U \in M_n(R)$, where
$\log U = \sum_{k=1}^{n-1}(-1)^{k-1}(U - I)^k/k$.

**C1 (A).** For every prime $p$ and every integer sequence $(a_k)$:
$J_d^p \equiv I_d \pmod p$.

**C2 (B).** For every prime $p$ and every integer sequence $(a_k)$:
$J_{d+1}^p \equiv I_{d+1} + (J^p)(d,1)\,E_{d,1} \pmod p$, and
$J_{d+1}^p \equiv I_{d+1} \pmod p$ if and only if $p \mid a_2 a_p$.

**C3 (B').** For every odd prime $p = 2h+1$ and every integer sequence:
$(J^p)(d,1) \equiv h!\,(-1/2)^h\,a_2^{h+1}a_p^h \pmod p$.
For $p = 2$: $(J^2)(3,1) = 2a_3 + 3a_2^2 \equiv a_2 \pmod 2$.

**C4 (Julia series, general $f$; Corollary 9).** For every prime $p$ and every
integer sequence:
(a) $v_m \in R$ for $2 \le m \le d - 1$;
(b) $p\,v_d \in R$ and $p\,v_d \equiv (J^p)(d,1) \pmod p$;
(c) $v_d \in R$ if and only if $p \mid a_2a_p$; otherwise $\nu_p(v_d) = -1$.

**C5 (Stirling matrix; Corollary 10).** For every prime $p$ and every
$n \ge 1$: $S_n^p \equiv I_n \pmod p$ if and only if $n \le d$. The
multiplicative order of $S_n$ modulo $p$ is $1$ for $n \in \{1, 2\}$ and exactly
$p$ for $3 \le n \le d$. Also $(S^p)(d,1) \equiv h!\,(-1/2)^h \not\equiv 0
\pmod p$ for odd $p$, and $(S^2)(3,1) \equiv 1 \pmod 2$.

**C6 (Stirling iterative logarithm; Corollary 11).** There is exactly one
$v = \sum_{m \ge 2} v_m x^m/m! \in x^2\mathbb Q[[x]]$ with
$v(e^x - 1) = e^x v(x)$ and $v_2 = 1$; it is the Julia series of $e^x - 1$
($v = x^2/2 - x^3/12 + x^4/48 - \cdots$). For every prime $p$:
$\min\{m \ge 2 : \nu_p(v_m) < 0\} = d$, and $\nu_p(v_d) = -1$.

## Handling of $p = 2$

C1, C2, C4 and C5 hold for $p = 2$ with $d = 3$ and $a_p = a_2$. C1 and C4 are
proved uniformly (Sections 4 and 7; Lemma 3(3) covers $p = 2$ directly). C2 and
the $p = 2$ value in C3 are proved by the explicit $4 \times 4$ computation in
Section 6. The formula in C3 with $h$ is asserted for odd $p$ only.

## Wording caveat (part of the claim)

At $n = 1, 2$ the matrix $S_n$ is the identity, so a title of the form
"$S_n$ has order $p$ modulo $p$ up to size $d$" is false there. The accurate
form is C5: "$S_n^p \equiv I_n \pmod p$ if and only if $n \le d$", with order
exactly $p$ only on $3 \le n \le d$.

## Not claimed

Anything about $J^{p^k}$ for $k \ge 2$ beyond C4(b); the exponent of the
truncated group at sizes beyond $d + 1$; prime-power moduli; any priority or
novelty statement.
