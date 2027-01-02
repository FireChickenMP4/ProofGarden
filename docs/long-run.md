# When does a different library win in the limit?

Fix a real weight $a>0$. At each size $n$, sample an ordered tree with
probability proportional to $a^{\#\text{loops}}$. For a library $M$ count
the minimum number $c_M$ of theorem calls. The quantity compared here is

$$
L_M(a)=\lim_{n\to\infty}\frac{\mathbb E_{n,a}c_M}{n}.
$$

The [fixed-weight argument](limit.md) proves existence for each finite
library in this grammar. We now determine the winners over the **entire
positive axis** for two finite menus. This is a computer-assisted argument
using Python integers and rational arithmetic. The separate [Lean
classification](../Capacity/Classification.lean) concerns worst cases.

## Result

The letters refer to the [seven capacity-four minimum libraries](choice.md).
Let S denote the two mirror rules `srxx` and `sxrx` for capacity three.
The latter experiment tries each of the 20 eligible additions to the
[eight-rule baseline](../Boundary/Eight.lean).

| Menu | Weight | All minimizers of the limiting cost |
|---|---|---|
| Capacity four | $0<a<u$ | B |
| | $a=u$ | B, F |
| | $a>u$ | F |
| Ninth rule | $0<a<v$ | S |
| | $a=v$ | S, `rrx` |
| | $v<a<w$ | `rrx` |
| | $a=w$ | `rrx`, `rrrx` |
| | $a>w$ | `rrrx` |

Each switch is unique, with strict rational bounds

$$
\begin{aligned}
0.5897317536 &<u<0.5897317537,\\
0.6787555103 &<v<0.6787555104,\\
10.9847542256 &<w<10.9847542257.
\end{aligned}
$$

Away from the three thresholds, the listed winners also win at all
sufficiently large sizes for that fixed weight. This follows from the
strict limiting gaps against a finite set of rivals. Reflection exchanges
the two members of S while preserving the baseline and all tree weights,
so their finite-size means are exactly equal. At a threshold, equality
of leading coefficients need not imply a tie at any finite size. There
is a separate [uniform argument](uniform.md) for the eventual ordering
at finite sizes, allowing the switch locations to move with size.
The [interactive chart](../archive/exhibits/docs/atlas.html) lets you see the distinction at size 64.

## What is being verified?

Use the [state machines](horizon.md) for the exact minimum cost. Set
$p=1/(1+\sqrt{1+a})$. As $a$ increases, $p$ decreases from $1/2$ to zero.
All intervals below are in $p$, with $a=(1-2p)/p^2$.

In a given machine, state 0 is the leaf state. Write $R(i)$ for the state
returned by a loop and $S(i,j)$ for the one returned by a sequence. Identify
states with point masses and extend $R$ linearly and $S$ bilinearly to row
vectors. The corresponding signed increments are $d_R$ and $d_S$. The
root-state distribution $\pi=\pi(p)$ satisfies

$$
\pi=F_p(\pi),\qquad F_p(x)=p e_0+(1-2p)R(x)+p S(x,x).
$$

With the same operations on increments, define

$$
g_p(x)=p+(1-2p)d_R(x)+p d_S(x,x),\qquad L_M(a)=g_p(\pi)/(1-p).
$$

The [frequency proof](limit.md) establishes these identities. It also
works at $p=1/2$ by keeping only binary trees. The state distribution
is continuous for $0<p\le1/2$. Indeed each finite tree has continuous
probability and these probabilities sum to one at every parameter.
A finite subset carrying mass arbitrarily close to one at a given point
continues to do so in a neighborhood. This controls the remaining tail.
The denominator $1-p$ is common, so the verifier compares $g_p(\pi)$.

## 1. The loop-dominated end

For $0<p\le1/32$, choose a vector $H$ and a number $\mu$ for each machine.
The verifier checks **every state** for

$$
d_R(i)+H_{R(i)}-H_i=\mu.
$$

To find candidates, follow the deterministic loop transition from $i$.
If $W(i,k)$ is the sum of its first $k$ increments and the machine has
$m$ states, use $\mu=(W(0,m+6)-W(0,m))/6$ and average $W(i,k)-k\mu$
over $k=m,\ldots,m+5$ to get $H_i$. Only the checked identity is needed.
In particular, distinct cycles of the triple-loop machine need not
be assigned any presumed stationary masses at $p=0$.

Add $\langle F_p(\pi)-\pi,H\rangle=0$ to the cost. Using the checked
identity gives exactly

$$
g_p(\pi)=\mu+p\sum_{i,j}\pi_i\pi_j
\left(1+H_0-2\mu+d_S(i,j)+H_{S(i,j)}-H_i-H_j\right).
$$

The minimum and maximum entries in parentheses bound the slope of
this affine enclosure. Compare the upper bound for F with every rival's
lower bound, and do the same for `rrrx`. Strict separation of the linear
bounds at both 0 and $1/32$ suffices. For example, `rrrx` has upper bound
$1/3+10p/3$ and `rrx` has lower bound $1/2$. This avoids any assumption
about regularity at the excluded endpoint zero.

## 2. An enclosure around a rational midpoint

Consider $p=c+t$, $|t|\le h$, inside $[1/32,1/2]$ with $c<1/2$.
Use the one-norm throughout. At the exact dyadic midpoint the
[residual calculation](../scripts/analysis/limit_cost.py) supplies a probability vector $v$,
a bound $d\ge\|F_c(v)-v\|_1$ and an anchor $A\ge\|\pi(c)-v\|_1$.
Let $J$ be the derivative of $F_c$ in its state argument at $v$,
acting on row vectors, and set

$$
Z=(I-J+\mathbf1 e_0)^{-1},\quad
D=\tfrac12\max_{i,j}\|Z_i-Z_j\|_1,\quad
b=e_0-2R(v)+S(v,v),\quad w=bZ.
$$

Every row of $J$ sums to one. The inverse, checked by exact elimination,
maps zero-sum vectors to zero-sum vectors and inverts $I-J$ there.
On this subspace its norm is at most $D$ by splitting a vector into
positive and negative parts of equal mass. For a single state take $D=0$.

Put $B=c+h$ and choose

$$
r=2(A+Dd+h\|w\|_1),\qquad z=4h+2Br.
$$

The verifier requires $Dz<1/2$. To justify the radius, put
$y=\pi(p)-v$, $e=F_c(v)-v$ and
$C(y)=-2R(y)+S(y,v)+S(v,y)$. The exact fixed-point equation gives

$$
y(I-J)=e+tb+tC(y)+pS(y,y).
$$

Here $\|C(y)\|_1\le4\|y\|_1$ and $\|S(y,y)\|_1\le\|y\|_1^2$.
At a first point with $\|y\|_1=r$ the right side after multiplying
by $Z$ has norm at most $Dd+h\|w\|_1+D(4hr+Br^2)<r$.
This contradicts equality. The positive residual allowance ensures
$r>0$, and continuity and the anchor therefore keep the whole interval
inside the radius. In particular

$$
\|y-tw\|_1\le D(d+4hr+Br^2).
$$

Let $M$ be the maximum of 1 and the absolute increments. Form the
first-order estimate $v_g=g_c(v)$ and
$s_g=\partial_p g_c(v)+D_x g_c(v)[w]$. The state derivative has norm
at most $M$ on probability vectors. Expanding the cost in the same way
as the fixed-point equation yields

$$
|g_p(\pi)-v_g-ts_g|\le M\big[Dd+(1+D)(4hr+Br^2)\big].
$$

## 3. Certifying the derivative

The derivative $J_p=D_x F_p(\pi)$ differs from $J$ by at most $z$ in
operator norm. Since $Dz<1/2$, the inverse on the zero-sum subspace
still exists with norm at most $D/(1-Dz)$ by the geometric series.
The implicit function theorem on the affine space of mass-one vectors
therefore applies to the continuous solution, including a one-sided
derivative at $1/2$.

In the differentiated fixed-point equation
$\pi'(I-J_p)=e_0-2R(\pi)+S(\pi,\pi)$ the right side differs from $b$
by at most $4r$. Both $\pi$ and $v$ have one-norm one. Subtracting the
equation for $w$ bounds the derivative error by
$D(4r+z\|w\|_1)/(1-Dz)$. For the scalar reward the corresponding bound is

$$
\left|\frac{d}{dp}g_p(\pi(p))-s_g\right|
\le M(4r+z\|w\|_1)\left(1+\frac{D}{1-Dz}\right).
$$

This compares derivatives of the **numerators**. For any two machines,
the difference of their numerators is $g_b-g_a=(1-p)(L_b-L_a)$.
It has the same zeros and signs as the difference of the rates.

## 4. Exhausting the interval

[phase_limit.py](../scripts/analysis/phase_limit.py) checks the following steps.

1. Find candidate brackets by bisection for the intended adjacent
   winners. The [pointwise enclosure](limit.md) checks both endpoint
   signs. Bisection alone would leave additional roots possible.
2. Between brackets, prove each rival's numerator exceeds the designated
   winner's. Compare the affine estimates using the sum of their errors
   and the absolute slope difference times $h$. Alternatively certify
   strict monotonicity of the difference and check the smaller endpoint
   value. At $p=1/2$ the pure sequence rules within each menu are
   identical, so strict decrease to zero suffices.
3. Inside each bracket verify that the difference of the two contenders
   is strictly monotone. Every other rival is certified worse than the
   first contender throughout, which excludes it even after the switch.
4. If any bound is inconclusive, bisect that comparison interval and
   check both halves. Failure to cover any part raises an error.
   Crossing intervals are disjoint within each menu. The
   loop-dominated estimate and these checks meet at $1/32$.

For a clean replay run `python3 tools/research.py run phase_limit`. It rebuilds all machines
from the rule definitions, reports exact fractions for the brackets, and
uses 1,021 terminal interval checks for this version. No saved numerical
certificate is required. `python3 tools/research.py run horizon --check` also compares the
finite enumeration, fixed-weight examples and the data embedded in the
offline chart. The proof depends on the algorithms above and exact
arithmetic in the verifier. No part of the continuous weight comparison
is claimed as a Lean theorem.

[Finite calculations](horizon.md) | [Three eventual reversals](limit.md) | [Open problems](open-problems.md)
