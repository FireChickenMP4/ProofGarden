# When the preferred library changes

The [offline comparison](../archive/exhibits/docs/choice.html) uses all 41,586 ordered shapes with eight internal nodes. Open it in a browser after cloning. The page works without a server or network connection.

The seven libraries below all use 24 extra rules at capacity four. Each has a worst cost of 12 calls at size eight. The [classification](../Capacity/Classification.lean) applies to every size. The numbers on this page describe **size eight only**.

## Three slots to fill

All seven libraries contain the same 21 pure sequence patterns. The other three slots give the following choices. In the prefix codes, `r` is a loop, `s` is an ordered sequence and `x` is a hole.

| ID | Library | Three mixed patterns | Uniform total | Mean |
|---|---|---|---:|---:|
| A | compact 0 2 | rsxx, rsxsxx, rssxxx | 436,976 | 10.5078 |
| B | compact 1 1 | rsxx, srxx, sxrx | 431,123 | 10.3670 |
| C | hybridL | rsxx, srsxxx, sxrx | 436,060 | 10.4857 |
| D | hybridR | rsxx, srxx, sxrsxx | 436,060 | 10.4857 |
| E | symTwo | rsxx, srsxxx, sxrsxx | 440,462 | 10.5916 |
| F | doubleLoopSmall | rrx, srsxxx, sxrsxx | 429,831 | 10.3360 |
| G | doubleLoopBig | rrsxx, srsxxx, sxrsxx | 436,870 | 10.5052 |

C and D are mirror images. A probability that depends only on the loop count gives them the same mean. A particular tree may still prefer one of them. F uses 1,292 fewer calls in total than B when every shape occurs once. It wins on 8,356 shapes, ties on 25,382 and loses on 7,848.

## Weighting the shapes

Give a tree with $r$ loops weight $a^r$, where $a\ge0$. Weight zero includes only trees with no loops, taking $0^0=1$. The value $a=1$ makes all shapes equally likely. Let $N_r$ count the shapes with $r$ loops and $T_{L,r}$ be the sum of their minimum costs under library $L$. The expected cost is

$$
E_L(a)=\frac{\sum_{r=0}^8 T_{L,r}a^r}{\sum_{r=0}^8 N_r a^r}.
$$

The weights describe a chosen workload. They do not estimate the frequency of loops in an external proof corpus.

## Two changes of winner

The denominator is common and positive. At $a=0$ all seven tie. For $a>0$, B beats C, D and E, and F beats G. In each comparison the winner has no larger coefficient in any degree and a smaller one in at least one degree.

Subtracting the cost numerators for A minus B and B minus F and dividing each by $a$ gives

$$
P(a)=-12+1552a+2492a^2+888a^3+785a^4+140a^5+8a^6,
$$

$$
Q(a)=-144-852a-1554a^2+2262a^3+1070a^4+440a^5+66a^6+4a^7.
$$

Both $P(a)$ and $Q(a)/a^2$ are strictly increasing for $a>0$. Evaluating at rational endpoints brackets their respective zeros $u$ and $v$.

| Root | Lower endpoint | Upper endpoint |
|---|---:|---:|
| $u$ | 0.00763802 | 0.00763803 |
| $v$ | 0.81400631 | 0.81400632 |

A wins on $(0,u)$, B on $(u,v)$, and F on $(v,\infty)$. Adjacent winners tie at the two boundaries. The slider displays rounded numbers. The [regression test](../tests/test_distribution_d4.py) checks dominance, coefficient signs and endpoint signs with exact arithmetic.

## Reproduce

```fish
python3 tools/research.py run distribution_d4
python3 tools/research.py run distribution_d4 --json
python3 tools/research.py run profiles --full
```

The first command prints means and win counts. The second exports integer counts and totals by loop count. The third checks the seven rule lists against Lean and compares costs for each shape through size eight. The polynomial argument above uses these finite measurements and is separate from the formal worst-case proof.

[Classification](../Capacity/README.md) | [Technical report](report.md) | [Open problems](open-problems.md)
