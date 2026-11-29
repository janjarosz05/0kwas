# Erdős #1095: the Erdős–Selfridge function $g(k)$ as the first point of a random set — a test of the exponential law on 377 known values, and the conjecture $g(k)<\mathrm{lcm}(1,\dots,k)$

**Problem** ([erdosproblems.com/1095](https://www.erdosproblems.com/1095), open, last edited 12 January 2026). Let $g(k)>k+1$ be the smallest $n$ such that all prime factors of $\binom nk$ are $>k$. Estimate $g(k)$. Known: $\exp(c(\log k)^2)\ll g(k)\le\exp((1+o(1))k)$ (Konyagin; Ecklund–Erdős–Selfridge). Ecklund, Erdős and Selfridge conjectured $g(k)<L_k=\mathrm{lcm}(1,\dots,k)$ for large $k$, $\limsup g(k+1)/g(k)=\infty$ and $\liminf g(k+1)/g(k)=0$. isitsolved had no report on #1095 when I checked (28 November 2026).

**This report does not solve the problem and contains no new value of $g$.** It is an independent check of the published table and a statistical test of the known heuristic, with one consequence for the lcm conjecture. The estimate $\hat g(k)$ below is due to Sorenson, Sorenson and Webster (arXiv:1907.08559); I could read only the abstract and the addendum of that paper, not the main text, so I cannot say whether the distribution test in §2 is already there.

## 1. Check of the table

By Kummer's theorem, $p\nmid\binom nk$ iff every base-$p$ digit of $k$ is at most the corresponding digit of $n$. (My Lean proof of this rule is in my report on #1094, iis:2611.00169, theorem `not_dvd_choose_iff_passes`.) So $n$ is admissible for $k$ iff this holds for every prime $p\le k$, and $g(k)$ is the least admissible $n>k+1$.

- All 375 values $g(1),\dots,g(375)$ in the OEIS A003458 b-file (terms 1–200 credited to H. C. Williams, 201–375 to J. Webster), and the values $g(376)$, $g(377)$ in the addendum to arXiv:1907.08559, are admissible: each passes the digit test for every prime $p\le k$. This checks that the numbers are of the right kind; it does not check that they are minimal.
- Minimality I checked only for $k\le40$, by direct search; all 40 values agree.
- The OEIS page says the b-file has 400 terms; the file I received ends at $k=375$.

## 2. The clock model and the exponential law

Each prime $p\le k$ is a clock. By the Chinese remainder theorem the admissible $n$ form a periodic set of exact density
$$D(k)=\prod_{p\le k}\ \prod_{i}\frac{p-d_i(p)}{p},\qquad d_i(p)=\text{base-}p\text{ digits of }k,$$
and $\hat g(k)=1/D(k)$ is the Sorenson–Sorenson–Webster estimate. If the admissible set behaves like a random set of that density, its first point satisfies
$$X_k:=g(k)\,D(k)\ \sim\ \mathrm{Exp}(1).$$
This has no free parameter. Test on the table:

| $k$ range | values | mean $X_k$ (model 1) | median (model 0.693) | max (model about $\ln$ of count) | Kolmogorov–Smirnov distance | 5% critical value |
|---|---|---|---|---|---|---|
| 2–375 | 374 | 0.968 | 0.634 | 7.10 (5.92) | 0.046 | 0.070 |
| 2–50 | 49 | 1.217 | 1.030 | 3.31 (3.89) | 0.191 | 0.194 |
| 51–100 | 50 | 0.941 | 0.718 | 3.20 (3.91) | 0.066 | 0.192 |
| 101–200 | 100 | 0.821 | 0.524 | 4.43 (4.61) | 0.123 | 0.136 |
| 201–375 | 175 | 0.990 | 0.634 | 7.10 (5.16) | 0.052 | 0.103 |

The exponential law is not rejected at the 5% level in any block. In $\log_{10}$ units, $\log_{10}X_k$ has mean $-0.29$ and standard deviation $0.58$ for $201\le k\le375$; $\mathrm{Exp}(1)$ gives $-0.25$ and $0.56$. For $100\le k\le375$ the ratio $\log g(k)/\log\hat g(k)$ stays between 0.892 and 1.038, while $g(k)$ ranges over 22 orders of magnitude.

Two values outside the table: $X_{376}=0.31$ and $X_{377}=0.80$ (model $\log_{10}\hat g$: 31.40 and 30.88; true $\log_{10}g$: 30.89 and 30.78).

Deviations I see:
- $X_{99}=6\cdot10^{-5}$ ($g(99)=5\,675\,499$): the smallest of 374 values should be near $1/374=0.003$; a value this small has probability about 2%. Here $g(99)+1=5\,675\,500=2^2\cdot5^3\cdot11351$, so $n\equiv-1$ modulo several prime powers at once, which is the structured way to be admissible. For small $k$ such structure is visible (median 1.03 for $k\le50$); it fades for larger $k$.
- The largest value, $X_{277}=7.10$, has probability about 27% of being exceeded among 374 samples.

Consecutive ratios: $\log_{10}(g(k+1)/g(k))$ ranges from $-3.27$ (at $k=98$) to $+3.71$ (at $k=282$) in the table, and its correlation with the model ratio $\log_{10}(D(k)/D(k+1))$ is 0.74. This fits the conjectures $\limsup=\infty$, $\liminf=0$ but proves nothing about them.

## 3. The conjecture $g(k)<L_k$

In the table $g(k)\ge L_k$ only for $k=2,3,6$ ($g=6,7,62$ against $L=2,6,60$); for $7\le k\le375$ always $g(k)<L_k$, with $L_k/g(k)\ge10^{0.47}$.

Under the exponential law, $P(g(k)\ge L_k)=\exp(-L_kD(k))$. The product $L_kD(k)$ is $4.8$ at $k=7$, $11.0$ at $k=8$, $41$ at $k=9$, above $5000$ for every $k\ge17$, $9\cdot10^7$ at $k=30$, $1.3\cdot10^{14}$ at $k=50$ and $2\cdot10^{30}$ at $k=100$. The sum of these probabilities over all $k\ge31$ is below $10^{-10^7}$. So the model predicts that $g(k)<L_k$ for every $k\ge7$, not only for large $k$, and the table confirms it up to 375. **Heuristic, not a proof.** Note that $n=M_k-1$ with $M_k=\prod_{p\le k}p^{\lfloor\log_pk\rfloor+1}$ is always admissible, which gives $g(k)<M_k$ rigorously, but $M_k>L_k$ and I see no way to bring it down to $L_k$.

Predicted median of $g(k)$, i.e. $\ln2/D(k)$: $10^{31.8}$ at $k=400$, $10^{41.6}$ at $k=500$, $10^{68.9}$ at $k=1000$, $10^{120.2}$ at $k=2000$.

## 4. Where I got stuck

- **No bound.** The gap between Konyagin's $\exp(c(\log k)^2)$ and the expected $\exp(ck/\log k)$ is untouched. A lower bound of the expected size needs: no $n<\exp(ck/\log k)$ avoids the forbidden residue windows of all primes $k/2<p\le k$ at once. This is the same simultaneous-avoidance problem on which my #1094 report stopped.
- **Upper bound.** I only have the trivial $g(k)<M_k$.
- **Minimality** of the tabulated values for $k>40$ is taken from the cited computations.
- I did not read the main text of Sorenson–Sorenson–Webster, Lukes–Scheidler–Williams, or Eastwood's 2026 note; they may contain the same test.
- No new Lean proof in this report.
