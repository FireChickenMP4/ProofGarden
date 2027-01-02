# Do the switches persist at large finite sizes?

**Yes, eventually.** Consider the two menus, tree distribution and cost
measure of the [limiting comparison](long-run.md). There is an integer
$N$ such that, for **every** $n\ge N$, the following statements hold on
the entire open weight axis $0<a<\infty$.

* At capacity four there is exactly one switch, from B to F.
* With a ninth rule at capacity three there are exactly two switches,
  from the mirror pair `srxx` and `sxrx` to `rrx`, then to `rrrx`.

At each switch exactly the adjacent choices tie. Each finite-size
switch differs from its limiting location by $O(1/n)$. The locations
can change with $n$. The proof gives no numerical $N$ for the full axis.
In particular, whether 20 and 16 already suffice for the respective
menus is open here.

The argument below uses complex power series and the rational checks
in [phase_limit.py](../scripts/analysis/phase_limit.py). It is a mathematical argument
with a computer-checked finite part. The Lean worst-case theorems have
a different scope.

## 1. A uniform bound when loops dominate

Put $p=1/(1+\sqrt{1+a})$, $q=1-2p$, $p_0=1/32$. First take $0<p\le p_0$,
equivalently $a\ge960$. In this range the proof gives explicit sufficient
sizes, **2 for capacity four and 22 for the ninth-rule comparison**.

Use the potential $H$ and loop mean $\mu$ already
[verified on every state](long-run.md). Add to each local cost the
potential at the output state and subtract the potentials of the children.
All potentials cancel except at the root. Each loop now contributes
$\mu$, each leaf contributes $1+H_0$, and there is one more leaf than
sequence node. Consequently for a tree of size $n$ with $b$ sequence nodes,

$$
c_M=\mu n+1+H_0-H_{\mathrm{root}}
       +\sum_{\mathrm{sequence\ nodes}}(\mu+W_{ij}),\qquad
W_{ij}=1+H_0-2\mu+d_S(i,j)+H_{S(i,j)}-H_i-H_j.
$$

The unnormalized weight of the slice with $b$ sequence nodes is
$w_b=a^{n-b}(n+b)!/[b!(b+1)!(n-b)!]$ by the
[skeleton count](horizon.md). The relation
$a b(b+1) w_b=(n+b)(n-b+1)w_{b-1}$ gives, after summing,

$$
\mathbb E[b(b+1)]=\frac{n(n+1)}{1+a},\qquad
\mathbb E b\le\frac n{\sqrt{1+a}}=\frac{np}{1-p}.
$$

For the inequality, $x(x+1)$ is convex and increasing for $x\ge0$ and
its value at $x=n/\sqrt{1+a}$ is at least the displayed second moment.

Take a rival minus the proposed winner. Write $d$ for the difference
of the two $\mu$ values and $s$ for the rival's minimum $W$ minus
the winner's maximum $W$. Let $K$ be the winner's maximum boundary
term $1+H_0-H_i$ minus the rival's minimum. The expected difference
is at least

$$
nd+(d+s)\mathbb E b-K\ \ge\ n\min(d,d+p_0s)-K.
$$

Indeed, for $d+s<0$ the bound before subtracting $K$ is
$n(d+ps)/(1-p)$. Both $d$ and $d+p_0s$ are verified strictly positive.
For $d+s\ge0$ simply use $\mathbb E b\ge0$.
`tail_cutoff` takes one plus the floor of $K/\min(d,d+p_0s)$,
maximized over all rivals and clamped below by one.

## 2. A common analytic neighborhood on the remaining interval

Now $p\in I=[1/32,1/2]$. Work with the probability distribution on
finite trees from [the frequency proof](limit.md). A particular tree
with $n$ internal nodes and $r$ loops has probability
$p^{2n+1}a^r$. Conditioning on $n$ therefore gives exactly the desired
distribution. At $p=1/2$ only binary trees have positive probability.

Let $T_i(z,p)$ sum these probabilities times $z^n$ over trees of root
state $i$. With the same linear and bilinear transition maps as in
[the interval proof](long-run.md), the vector $T$ and its coordinate
sum $U$ satisfy

$$
T=p e_0+z\big(qR(T)+pS(T,T)\big),\qquad
U=p+z(qU+pU^2).
$$

In particular, with $D=(1-z)(1-q^2z)$,

$$
U=\frac{1-qz-\sqrt D}{2pz},\qquad T(1,p)=\pi(p),\quad U(1,p)=1.
$$

Take $\sqrt D=w\sqrt{1-q^2z}$ with $w=\sqrt{1-z}$ positive on $z<1$
and both roots on their principal branches. On the closed unit disk
$|q^2z|\le225/256$, so the second factor is analytic even on a complex
neighborhood of the disk times $I$. The singularity of $U$ at zero
is removable. The series for $T$ is jointly continuous
for real $p\in I$ and $|z|\le1$. Indeed the total probability of trees
through size $m$ increases to 1. For any tolerance, a finite cutoff
works locally in $p$ by continuity of finite sums, and compactness gives
a common cutoff.

For $|z|<1$ the state derivative of the right side has one-norm at most
$|z|(q+2p\|T\|_1)<1$. At a point of the unit circle other than 1 we
also have a strict bound. For each machine `binary_overlap` finds two
pure binary trees of consecutive sizes in the same state, using sizes at
most six. Those terms have positive probability for every $p\in I$ and
different arguments when $z\ne1$. Thus $\|T\|_1<1$ at that point.
The analytic implicit function theorem gives a local analytic solution
jointly in $z,p$ agreeing with the series on the disk by continuity
and local uniqueness.

At $z=1$, use $w=\sqrt{1-z}$ as the local variable. The formula for
$U$ is analytic in $w,p$ near every $(0,p)$ with $p\in I$, since
$1-q^2>0$. Eliminate one coordinate of $T$ using $U$ and retain the
other state equations. The dropped equation follows by summation.
The Jacobian of this reduced system is the restriction of $I-J_p$
to the zero-sum subspace in coordinates. Its invertibility at every
$p\in I$ follows from the verified bound $Dz<1/2$ in the
[local inverse argument](long-run.md) (there $D,z$ denote norm bounds).
Indeed $J_p$ has row sums one, so the zero-sum row space is invariant.
The real inverse there extends by linearity to its complexification.
For the omitted mirror candidate the tree reflection already gives
equality of mean costs. The implicit function theorem now gives joint
analyticity of the required state vectors in $w,p$ near the branch point.
Joint continuity puts the series in the uniqueness neighborhood of
each local solution for nearby real parameters and $|z|\le1$. Thus
these solutions agree on their overlaps along the disk, including
their parameter derivatives by uniqueness of analytic continuation.
A finite cover of the compact parameter interval supplies uniform bounds
on the local expansions and their first parameter derivatives.

## 3. Coefficients and their derivatives

Let $C(z,p)$ sum the probability times the minimum cost times $z^n$.
Costs grow at most linearly in $n$, so the series converges inside the
unit disk. Summing the child costs and then the local increment gives

$$
C=\frac{H}{\sqrt D},\qquad
H=p+z\big(qd_R(T)+p d_S(T,T)\big),\qquad
zU_z=\frac{U-p}{\sqrt D}.
$$

Here the common factor is obtained by moving $z(q+2pU)C$ to the left
for the first equation and differentiating the equation for $U$ for
the second. The ratio of the two coefficients of order $n$ is
$\mathbb E_{n,a}c_M/n$.

Each quotient has, near $z=1$, an expansion
$A_{-1}(p)w^{-1}+A_0(p)+A_1(p)w+A_2(p)w^2+O(w^3)$.
Subtract all four displayed terms. The remainder is continuous on the
closed disk and analytic away from the boundary point 1. Along
$z=e^{i\theta}$ its first angular derivative tends to zero there, and its
second is $O(|\theta|^{-1/2})$. These estimates follow by differentiating
$w^3$ times a function analytic in $w,p$. The same bounds hold after one
$p$ derivative. All estimates are uniform by the finite cover above.
Two integrations by parts of the boundary Fourier integral therefore give
$O(n^{-2})$ for the remaining coefficients and their first $p$ derivatives.
In the integrations one can first cut out an arc of radius $\varepsilon$
about angle zero. The two endpoint terms vanish as $\varepsilon\to0$
since the remainder and its first derivative both tend to zero there.
The integral represents the coefficients by taking the radial limit
of Cauchy's formula. The continuous differentiated remainder permits
parameter differentiation under the integral.

For $n\ge2$ the even powers shown contribute zero. Put
$u_n=\binom{2n}{n}/4^n$. The coefficients of $w^{-1}$ and $w$ are
$u_n$ and $-u_n/(2n-1)$ respectively. Also $u_n\ge1/(2\sqrt n)$ by
induction on its successive ratios. After division by $u_n$, each
coefficient is therefore $A_{-1}-A_1/(2n-1)+O(n^{-3/2})$ with the
same error order for the derivative.

The leading terms for $C$ and $zU_z$ are
$g_p(\pi)/\sqrt{1-q^2}$ and $(1-p)/\sqrt{1-q^2}$. The latter is bounded
away from zero on $I$. Division proves

$$
G_{M,n}(p)=(1-p)\mathbb E_{n,a}c_M/n
          =g_p(\pi(p))+O(1/n)
$$

uniformly on $I$, **also after one derivative in $p$**.

## 4. Why this rules out extra switches

The finite cover checked in [phase_limit.py](../scripts/analysis/phase_limit.py) certifies
strict gaps on closed comparison intervals away from the crossings and
the zero-weight endpoint. Those gaps have positive minima. On the final
interval ending at $1/2$, each rival minus the designated winner has
strictly negative derivative. The finite-size differences vanish exactly
at $1/2$, because only the identical pure sequence rules can apply.
Uniform derivative convergence therefore preserves the correct sign all
the way up to this endpoint.

Each crossing bracket has strict opposite signs at its ends and a
strictly signed derivative throughout. Each outsider has a positive
gap from one contender throughout that bracket. The uniform estimates
preserve all three properties for sufficiently large $n$. The intermediate
value theorem and strict monotonicity give exactly one finite-size root
there. The limiting derivative is bounded away from zero on the bracket,
so the mean value theorem bounds the root displacement by $O(1/n)$.
The smooth map $a=(1-2p)/p^2$ preserves this order of error on $I$.

There are finitely many machines and comparison intervals. Taking the
largest required starting size, including the explicit high-weight bounds
from Section 1, yields one $N$ independent of $a$. This argument does
not give the smallest such $N$, nor does it make the finite switch
locations identical to their limits.

## 5. Which side does each switch approach from?

For a finite switch $a_n$ with limit $a_*$ we obtain

$$
a_n=a_*+\kappa/n+O(n^{-3/2}).
$$

The last column gives strict bounds on $\kappa$. The size columns show
$n(a_n-a_*)$ rounded to four decimals from the [finite data](../archive/exhibits/docs/atlas.html).

| Switch as weight increases | 32 | 48 | 64 | Interval for $\kappa$ |
|---|---:|---:|---:|---:|
| B to F | 1.3203 | 1.2953 | 1.2840 | (1.251840, 1.251841) |
| Mirror pair to `rrx` | -0.1818 | -0.1843 | -0.1855 | (-0.189021, -0.189020) |
| `rrx` to `rrrx` | -15.3433 | -15.7006 | -15.8764 | (-16.394288, -16.394287) |

Thus **at the limiting weights themselves**, sufficiently large finite
sizes favor B, `rrx` and `rrrx`, respectively. The signs describe the side
of approach. They do not establish monotonicity.

### Deriving the displacement

Use row vectors. Put $B_p(x)=qR(x)+pS(x,x)$ and
$L_p(x)=qd_R(x)+pd_S(x,x)$, so $g=p+L_p(\pi)$.
Let $J=B'_p(\pi)$ denote the state derivative, $E$ the matrix with
every row $e_0$ and $K=(I-J+E)^{-1}$. This inverse exists since $I-J$
is invertible on zero-sum rows and $I-J+E$ preserves row sums.
Then $t=e_0 K$ has sum one and $tJ=t$. It is a probability vector
since the finite stochastic matrix $J$ has a stationary distribution
and this solution is unique.

The first three coefficients of $U$ in $w$ are
$1,-\sqrt{(1-p)/p},1/(2p)$. Comparing powers in the state equation gives

$$
T=\pi-\sqrt{(1-p)/p}\,t w+u w^2+O(w^3),\qquad
u=\big[(1-p)S(t,t)-\pi+(p+1/(2p))e_0\big]K.
$$

Indeed the linear term is stationary. The quadratic term satisfies
$u(I-J)=(1-p)S(t,t)-B_p(\pi)$, and $uE=e_0/(2p)$ fixes its sum.
Thus the coefficient of $w^2$ in the numerator $H$ of Section 3 is

$$
H_2=L'_p(\pi)[u]+(1-p)d_S(t,t)-L_p(\pi).
$$

Keeping the second term after dividing coefficients by $u_n$ in
Section 3 yields, uniformly in $p$,

$$
G_{M,n}=g+\frac{g/(2p(1-p))-H_2}{2n-1}+O(n^{-3/2}).
$$

The contribution from the quadratic term of $(1-q^2z)^{-1/2}$ cancels
in the ratio. For either adjacent pair let $\Delta$ denote the first
choice minus the second. At the limiting crossing $p_*$ we have
$\Delta g=0$ and $(\Delta g)'\ne0$. Section 4 gives
$p_n-p_*=O(1/n)$. Taylor expansion of the difference at $p_*$ and
$a'(p)=-2(1-p)/p^3$ therefore give

$$
\kappa=-\frac{(1-p_*)\Delta H_2(p_*)}{p_*^3(\Delta g)'(p_*)}.
$$

### Certifying the numbers

Run `python3 tools/research.py run switch_shift` for outward-rounded endpoints in millionths.
It uses the [same brackets and derivative enclosures](long-run.md)
and bounds $H_2$ with rational arithmetic. Here are the error bounds
in [the implementation](../scripts/analysis/switch_shift.py).

Use a subscript 0 for evaluation at the midpoint $c$ and its approximate
probability vector $v$. Let $h$ be the half-width, $D=\|K_0\|$ the
maximum absolute row sum, $\delta$ the residual bound and $A$ the
certified midpoint distance bound from mixing. Put
$r=2(A+D(\delta+4h))$ and $\eta=4h+2(c+h)r$.
The check $2D\eta<1$ guarantees $\|\pi-v\|_1\le r$ on the bracket.
Indeed at a first exit of radius $r$ the fixed-point equation would
give $r\le D(\delta+4h+\eta r)<r$. It also gives
$\|J-J_0\|\le\eta$ by the bilinear formula for $B_p$.

Subtract the equations for $t$ with the midpoint inverse on the right.
Since $\|t\|_1=1$, its error is at most $d_t=D\eta$. The row multiplying
$K$ in the formula for $u$ changes by at most
$d_b=2d_t+r+2h+h/(2(c-h)^2)$, using the bilinear bound for $S$.
Applying the same inverse identity to $u$ gives the error bound

$$
d_u=D(d_b+\eta\|u_0\|_1)/(1-D\eta).
$$

Let $M$ bound the absolute local increments. The gradient of $L_p$
has norm at most $M$ and changes by at most $M\eta$. The change of
$L_p(\pi)$ is bounded by $M(3h+r)$. Combining the three terms of $H_2$
gives total error at most
$M(d_u+\eta\|u_0\|_1+2d_t+4h+r)$. Finally the code checks that the
slope interval excludes zero and evaluates the extreme endpoint
combinations in the formula for $\kappa$.

[Try size 64](../archive/exhibits/docs/atlas.html) | [Limiting switches](long-run.md) | [Open questions](open-problems.md)
