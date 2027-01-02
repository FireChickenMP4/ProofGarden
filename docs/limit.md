# When the size grows at fixed weight

This note concerns the ordered trees, extra libraries and cost recurrence
of the [finite calculation](horizon.md). Fix a finite loop weight $a>0$.
Let $E_n c$ be the weighted mean cost at exactly $n$ internal nodes. We
prove existence of $\lim_{n\to\infty} E_n c/n$ and give rational bounds
for it. A strict comparison between limits implies the same comparison
for all sufficiently large sizes **at that weight**. It supplies no
explicit starting size and no common threshold across weights.

The [whole-axis argument](long-run.md) uses this distribution and its
pointwise error bounds to identify all minimizers of the limiting cost.

## Three reversals after size 64

The two columns for each question compare the exact answer at size 64
with the answer for all sufficiently large sizes. Each row is a fixed
rational weight. S denotes the pair `srxx` and `sxrx`. Reflecting all
ordered trees exchanges these two templates and preserves the base library,
loop count and cost, so they tie at every size.

| Weight | Capacity four at 64 | Eventually | Ninth rule at 64 | Eventually |
|---:|:---:|:---:|:---:|:---:|
| 0.1 | B | B | S | S |
| 0.6 | B | **F** | S | S |
| 0.677 | F | F | `rrx` | **S** |
| 1 | F | F | `rrx` | `rrx` |
| 10.8 | F | F | `rrrx` | **`rrx`** |
| 11 | F | F | `rrrx` | `rrrx` |

In particular, at $a=3/5$ the library that wins at size 64 **must lose**
at some larger size. This does not refute a single switch from B to F
as a function of weight. The switch can move as the size grows.

Run `python3 tools/research.py run limit_cost` for all six rows or
`python3 tools/research.py run limit_cost --alpha 3/5` for one comparison. The script compares
the exact integer polynomials for size 64, then separates the limiting
costs using rational enclosures. At the six weights above each winner
beats every choice outside its group by more than $10^{-5}$ calls per
internal node in the limit. No extrapolation from a fitted curve is
involved. This argument uses the finite-state recurrence and exact
Python arithmetic. It is separate from the Lean proofs in this repository.

## The distribution seen by a local cost

A leaf contributes one call. A loop or sequence contributes the increment
$\delta$ at its root computed by the finite automaton. This increment
depends on the descendant tree but is bounded independently of size.
These contributions sum to the exact cost by telescoping.

Let $T(z)$ count all trees by internal size with weight $a$ per loop.
Set $t=1+\sqrt{1+a}$, $p=1/t$ and $\rho=p^2$. The grammar gives

$$
T=1+azT+zT^2,\qquad T=\frac{1-az-\sqrt D}{2z},
\qquad D=(1-t^2z)(1-(t-2)^2z).
$$

Thus $T(\rho)=t$ by nonnegativity and the limit from below. A context
with one distinguished hole for a whole subtree has generating function
$B=1+azB+2zTB=1/\sqrt D$. Each occurrence of a fixed complete descendant
tree $\tau$ with $k$ internal nodes and $r$ loops has a unique such context.
Its expected number of occurrences divided by $n$ is

$$
a^r\frac{b_{n-k}}{n[z^n]T},\qquad b_j=[z^j]B.
$$

To take the limit, let $u_j=\binom{2j}{j}/4^j$ and $h=(t-2)^2/t^2<1$.
Expanding both square roots gives

$$
\frac{b_n}{t^{2n}u_n}
=\sum_{j=0}^n h^j u_j\frac{u_{n-j}}{u_n}.
$$

For fixed $j$ the ratio tends to one. Since $u_i/u_{i-1}=1-1/(2i)$
increases, $u_{n-j}/u_n\le1/u_j$. The geometric tail therefore bounds
the error uniformly, and the displayed expression tends to a finite
positive constant. In particular $b_{n+1}/b_n\to t^2$. Differentiating
the grammar gives $zT'=(T-1)B$, hence
$n[z^n]T=(b_{n+1}-(a+2)b_n)/2$ for $n\ge1$. The limiting frequency of
$\tau$ per internal node is $a^r\rho^k/(t-1)$.

For nonleaves these limits sum to $(T(\rho)-1)/(t-1)=1$, exactly the
total frequency at every positive size. Truncate to finitely many trees
with limiting mass arbitrarily close to one. The remaining contribution
is bounded by the missing mass times the uniform bound on the increment.
The single leaf type has already been counted separately. This justifies
summing the limits even though the number of vertices is variable.

## From a tree distribution to an interval

The distribution giving $\tau$ probability $a^r\rho^k/t$ is normalized.
By the grammar, its root is a leaf, loop or sequence with probabilities
$p,1-2p,p$ respectively. Conditional on the root, child trees are
independent with this same distribution. Denote its state distribution
by the row vector $\pi$. Let $L$ be the leaf state, $R$ the unary state
transition, and $S$ the ordered binary transition extended bilinearly
to distributions. Write $e_0$ for unit mass at $L$. Then

$$
\pi=F_p(\pi),\quad F_p(v)=p e_0+(1-2p)R(v)+p S(v,v).
$$

Define $g_p(v)$ by using the leaf cost 1 and transition increments in
place of the three output distributions. The frequency calculation gives
the desired limit $g_p(\pi)/(1-p)$.

The [verifier](../scripts/analysis/limit_cost.py) computes a rational probability vector
$v$ and a lower approximation $u$ to $p$, with $0\le p-u\le\epsilon$.
The vector need not solve the equation exactly. Its residual satisfies
$\|F_p(v)-v\|_1\le\|F_u(v)-v\|_1+4\epsilon=:d$.

For $e=\pi-v$, bilinearity gives $e=eK+F_p(v)-v$, where the stochastic
matrix $K$ maps row $i$ to

$$
(1-2p)R(i)+p S(i,v)+p S(\pi,i).
$$

Here a state argument denotes a point mass. Since $\pi_0\ge p$, the
entrywise lower bound
$H_i=(1-2u-2\epsilon)R(i)+u S(i,v)+u^2 S(0,i)$ is nonnegative whenever
$2(u+\epsilon)\le1$. Thus $K^m\ge H^m$. Let $\eta$ be the minimum over
pairs of rows of $H^m$ of the sum of their coordinatewise minima. If
$\eta>0$, two rows of $K^m$ differ by at most $2(1-\eta)$ in the
one-norm. The positive and negative parts of a zero-sum vector have
equal mass. Applying the row bound to their convex combinations yields
$\|eK^m\|_1\le(1-\eta)\|e\|_1$. Iterating the residual identity $m$ times
and using that stochastic matrices do not increase the one-norm gives
$\|e\|_1\le md/\eta$.

Finally let $M$ bound the absolute value of every increment and 1.
Changing $v$ to $\pi$ in $g_p$ costs at most
$M((1-2p)+2p)\|e\|_1=M\|e\|_1$. Replacing $p$ by $u$ at fixed $v$
costs at most $4M\epsilon$. Both denominators are at least $1/2$,
and their reciprocals differ by at most $4\epsilon$. Consequently

$$
\left|\lim_{n\to\infty}\frac{E_n c}{n}-\frac{g_u(v)}{1-u}\right|
\le M\left(\frac{2md}{\eta}+12\epsilon\right).
$$

The rounding used to find $v$ has no independent correctness assumption.
Only its nonnegativity, unit sum and exactly recomputed residual matter.
If the verifier cannot establish a positive overlap or separate two
intervals, it cannot infer a strict comparison from them.
