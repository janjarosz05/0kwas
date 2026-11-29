# Erdős #1094: no new exception with $n<k^2$ for $k\le10^7$ ($k\le1000$ in the Lean kernel), and criteria for all $n\ge2k$

**Problem** ([erdosproblems.com/1094](https://www.erdosproblems.com/1094), open). For all $n\ge2k$ the least prime factor of $\binom nk$ is at most $\max(n/k,k)$, with only finitely many exceptions. Fourteen exceptions are known. `Exc` below is the set of exceptions as formalized in Formal Conjectures: $\{(n,k):0<k,\ 2k\le n,\ \mathrm{minFac}\binom nk>\max(\lfloor n/k\rfloor,k)\}$.

**This note does not solve the problem.** It adds four things to our report iis:2611.00436 and corrects one paragraph of that report (§5). Everything called a theorem is checked in Lean 4 (Mathlib v4.34.1, no `sorry`, no `native_decide`, axioms `propext`, `Classical.choice`, `Quot.sound` only); computations by a program are labelled as such.

1. **The half $n<k^2$.** For $2k\le n<k^2$ a pair is an exception exactly when no prime $p\le k$ divides $\binom nk$. For every $k\le1000$ the Lean kernel checks that the only such pairs are 13 of the 14 known exceptions. A program finds the same for every $k\le10^7$. Together with the range $k+2\le n<2k$ (a theorem of Ecklund from 1969, checked here by the kernel for $k\le1000$ and by a program for $k\le10^7$) this says $g(k)\ge k^2$ for $29\le k\le10^7$, where $g$ is the Erdős–Selfridge function of problem #1095. For $k\le400$ that already follows from the published tables of $g(k)$; the new range is $400<k\le10^7$.
2. The kernel-checked classification of exceptions for all $n$ now reaches $k\le40$ (was 30).
3. The prime-gap criterion, which was proved for $n\ge4k$, now holds on the whole range $n\ge2k$.
4. New counting criteria: an exception forces every prime of $(k/2,k]$ into an explicit union of short intervals, so it bounds the number of primes just above $k/2$. For $k=1000$ the gap criterion excludes exceptions up to $n=5952$, the counting criterion up to $n=37647$.

Notation: $L_k=\mathrm{lcm}(1,\dots,k)$; all divisions written `/` in Lean are floor divisions.

## 1. The half $n<k^2$

If $2k\le n<k^2$ then $\lfloor n/k\rfloor<k$, so $(n,k)\in\mathrm{Exc}$ means that every prime factor of $\binom nk$ exceeds $k$. Thirteen known exceptions are of this kind; the fourteenth, $(62,6)$, has $n\ge k^2$.

**Theorem 1 (`Erdos1093.exc_iff_below_sq`).** For every $k\le1000$ and every $n<k^2$: $(n,k)\in\mathrm{Exc}$ if and only if $(n,k)$ is one of the 14 known pairs
$(7,3),(13,4),(14,4),(23,5),(62,6),(44,8),(46,10),(47,10),(74,10),(94,10),(95,10),(47,11),(241,16),(284,28)$.

**Corollary 2 (`Erdos1093.exists_prime_dvd_choose_below_sq`).** For $29\le k\le1000$ and $2k\le n<k^2$ some prime $p\le k$ divides $\binom nk$.

*The range $k+2\le n<2k$.* The function $g(k)$ of problem #1095 is the least $n>k+1$ such that no prime $p\le k$ divides $\binom nk$, so a statement about $g(k)$ also needs the $n$ below $2k$, which problem #1094 does not look at. They cannot simply be dropped: $\binom74=35$, so $g(4)=7<8$. Ecklund (1969) proved that for $n\ge2m$ the coefficient $\binom nm$ has a prime factor $p\le\max(n/m,n/2)$, with the single exception $\binom73$. For $k+2\le n<2k$ put $m=n-k$; then $2\le m<k$, $n>2m$ and $n/2<k$, so some prime $p\le n/2<k$ divides $\binom nm=\binom nk$ unless $(n,k)=(7,4)$. Hence $g(k)\ge2k$ for every $k\ne4$. I do not formalize Ecklund's theorem; instead the kernel checks this range directly for $k\le1000$:

**Theorem 2a (`Erdos1093.exists_prime_dvd_choose_low`).** For $5\le k\le1000$ and $k+2\le n<2k$ some prime $p\le k$ divides $\binom nk$.

**Corollary 2b (`Erdos1093.exists_prime_dvd_choose_lt_sq`).** For $29\le k\le1000$ and $k+2\le n<k^2$ some prime $p\le k$ divides $\binom nk$. That is, $g(k)\ge k^2$ for $29\le k\le1000$.

For Theorem 2a the script `gen_low.py` finds for each $k$ at most three prime powers $p^e$ ($p\le k$ prime) such that every $n\in[k+2,2k)$ has $n\bmod p^e<k\bmod p^e$ for one of them, and then $p\mid\binom nk$ (`Erdos1093.dvd_choose_of_mod_pow_lt`, Kummer). The kernel evaluates the check (`Kwas.Erdos1094Low`, under a minute).

*Method for Theorem 1.* Let $p_1$ be the least prime above $k/2$. For an exception, $n\bmod p_1\ge k-p_1$ (the lowest base-$p_1$ digit of $n$ is at least that of $k=p_1+(k-p_1)$), which leaves $2p_1-k$ residues, so about $4(p_1-k/2)k$ candidates $n<k^2$ instead of $k^2$. The checker `Erdos1093.chkK` runs through these candidates and asks that each is ruled out by a second prime $p_2\le k$ ($n\bmod p_2<k\bmod p_2$), or by a prime power $p^e$ from a short list ($n\bmod p^e<k\bmod p^e$, $p\le k$ prime), or is a known exception; primality of the few primes used is checked by trial division inside the same evaluation. `Erdos1093.exc_of_chkK` proves that a successful run classifies the exceptions with $n<k^2$ for that $k$; it rests on `Erdos1093.exc_mod_pow_le`: for an exception, a prime $p\le k$ and every $e$, $k\bmod p^e\le n\bmod p^e$ (Kummer). The data ($p_1$, $p_2$ and the list, for each $k$) are produced by the script `gen_below.py` and are not trusted: the kernel evaluates the check (`decide +kernel`). For $k\le1000$ this is $7.9$ million candidates and takes @@BELOWTIME@@ of kernel evaluation on one core; the data are split into four modules (`Kwas.Erdos1094Below1` … `Kwas.Erdos1094Below4`) that build in parallel, each in under two minutes and about 1.5 GB.

**Computation 3 (program, not Lean).** For every $2\le k\le10^7$ the pairs $(n,k)$ with $2k\le n<k^2$ and no prime factor $\le k$ in $\binom nk$ are exactly the 13 known exceptions with $n<k^2$. So a new exception with $k\le10^7$ must have $n\ge k^2$. For the same $k$ and $k+2\le n<2k$ the only pair with no prime factor $\le k$ in $\binom nk$ is $(7,4)$, as Ecklund's theorem says. Together: $g(k)\ge k^2$ for $29\le k\le10^7$.

Two scripts for $2k\le n<k^2$, both numpy only. `below_square.py` enumerates the candidates of the method above ($1.7\cdot10^{11}$ of them for $k\le10^5$), filters them by the other primes of $(k/2,k]$ and tests survivors exactly by Kummer's theorem for all primes $\le k$. `below_square_crt.py` takes the two smallest primes $p_1<p_2$ above $k/2$ and combines their residue conditions by the Chinese remainder theorem: $(2p_1-k)(2p_2-k)$ residues modulo $p_1p_2>k^2/4$, so only about $16(p_1-k/2)(p_2-k/2)$ candidates per $k$ ($7.2\cdot10^{10}$ in total for $k\le10^7$, about 15 minutes on one core). The two scripts agree on $k\le10^5$. For every $239\le k\le10^7$ no candidate survives the primes of $(k/2,k]$ at all, so these primes alone exclude every $n\in[2k,k^2)$; the last $k$ for which they do not is $k=238$ ($n=8755$). This extends the range in which our conjecture IIS-N-00002 on this site is verified from $k\le1200$ to $k\le10^7$. The range $k+2\le n<2k$ is done by a third program, `below_2k.c`: for each $k$ it runs through the $m=n-k<k$ that have no binary carry with $k$ (@@LOWPAIRS@@ pairs for $k\le10^7$) and tests the odd primes $\le k$ in increasing order by Kummer's theorem (@@LOWTIME@@ on four cores).

**What was known.** Values of $g(k)$ have been computed for all $k\le400$. According to the introduction of Sorenson, Sorenson and Webster (2020): Ecklund, Erdős and Selfridge for $k\le40$ and three more values, Scheidler and Williams for $k\le140$, Lukes, Scheidler and Williams for $k\le200$, and the 2020 paper itself for $k\le375$. A repository of A. Eastwood (September 2026, not peer reviewed) gives a table for $1\le k\le400$. In that table $g(k)<k^2$ exactly for $k=3,4,5,8,10,11,16,28$, which are exactly the $k$ of the 13 exceptions above, and $g(k)\ge5.9\,k^2$ for $29\le k\le400$ (the minimum is at $g(33)=6459$). So for $k\le400$ the statement $g(k)\ge k^2$ is not new, and our computation agrees with the table; what is new is the range $400<k\le10^7$ and the kernel-checked proof for $k\le1000$. I did not find $g(k)\ge k^2$ stated for an explicit range of $k$ on the pages of #1094 and #1095, in OEIS A003458 or in the 2020 paper, whose authors say they know of no results on $g(k)$ later than 1999. For large $k$ it follows from the lower bounds quoted in §5, which are not explicit as far as I know.

**An independent search.** A public repository dated 26 November 2026 (`joeyhlu/erdos-lacampagne-selfridge-binomial` on GitHub, not peer reviewed) reports a search of all $k<2^{20}$ and $2k\le N<200k$ for pairs whose least prime factor exceeds $\max(N/k,13)$. It lists 55 pairs, among them three new ones with least prime factor 19 or 23, $\binom{57074}{22050}$, $\binom{57075}{22050}$ and $\binom{57077}{22052}$, which it presents as counterexamples to a conjecture of the 1993 paper (that only four pairs have least prime factor above $N/k$ and above 17; I have not seen that conjecture in the paper itself). These three are not exceptions of #1094, since 19 and 23 are far below $k$. I recomputed the least prime factor of all 55 pairs by Kummer's theorem: the values are as listed, and the only pairs with least prime factor above $\max(N/k,k)$ are $(62,6)$, $(241,16)$ and $(284,28)$, all known. An exception of #1094 with $k\ge13$ in the range of that search would be in its list, so the search agrees with Computation 3 where the two overlap ($13\le k<2^{20}$, $2k\le N<\min(200k,k^2)$). I did not repeat that search.

## 2. Classification for $k\le40$, all $n$

**Theorem 4 (`Erdos1093.exc_iff_of_le_40`).** For every $k\le40$ and every $n$: $(n,k)\in\mathrm{Exc}$ if and only if $(n,k)$ is one of the 14 known pairs.
Consequently a fifteenth exception has $k\ge41$ (`Erdos1093.new_exception_ge_41`).

*Method.* Every exception has $k\lfloor n/k\rfloor\mid L_k$ (`Erdos1093.exc_multiple_dvd_lcm`, iis:2611.00436). So for a fixed $k$ it is enough to run through the divisors $D$ of $L_k$ that are multiples of $k$ and through $n=D+i$, $0\le i<k$, and to find for each such $n$ a prime $p\le\max(n/k,k)$ whose base-$p$ digit test shows $p\mid\binom nk$. The Lean kernel evaluates this test (`decide +kernel`, no `native_decide`). For $k\ge31$ one evaluation over all divisors needs more memory than our machine has, so the list of divisors is split: `Erdos1093.chkM_cons` peels one prime power off the list and turns the check into a conjunction of checks with a fixed cofactor, each evaluated separately. $k=31,\dots,36$ use 4 parts, $k=38,39,40$ use 8 parts and $k=37$ uses 32 parts.

*Cost.* On a 4-core machine with 15 GB the ten modules `Kwas.Erdos1094K31` … `Kwas.Erdos1094K40` take @@TIMES@@ when built one at a time; they must not be built in parallel on a machine of that size. An exhaustive C search (iis:2611.00435) covers $k\le200$ and all $n$ with the same answer, but that is a program, not a kernel-checked proof. Together with Theorem 1, a new exception with $k\le1000$ has $n\ge k^2$ and $k\ge41$ (kernel), and one with $k\le10^7$ has $n\ge k^2$ and $k\ge201$ (programs).

## 3. The gap criterion on the whole range

**Theorem 5 (`Erdos1093.not_exc_of_gap_two`).** Let $2k\le n$ and $8n(L+1)\le k^2$. Suppose every interval $(a,a+L]$ with $k<2(a+1)$ and $a+L\le k$ contains a prime. Then $(n,k)\notin\mathrm{Exc}$.

**Corollary 6 (`Erdos1093.not_exc_of_prime_gap`).** Let $2k\le n$ and $8n(L+1)\le k^2$. If every prime $q<k$ is followed by a prime $p\le q+L$, then $(n,k)\notin\mathrm{Exc}$.

*Proof of Theorem 5.* Let $m+4=\lfloor2n/k\rfloor$ (so $m\ge0$) and $N=m+3$. The interval $W=\big((n-k)/(N-1),\,n/N\big]$ lies in $(k/2,k]$ and has length $(kN-n)/(N(N-1))>k(m+1)/(2(m+2)(m+3))$. From $8n(L+1)\le k^2$ and $(m+4)k\le2n$ we get $4(m+4)(L+1)\le k$, hence $2L(m+2)(m+3)\le(m+1)k$, so $W$ is at least $L$ long and contains $(a,a+L]$ with $a=\lfloor(n-k)/(N-1)\rfloor$. A prime $p\in W$ has $Np\le n<Np+k-p$, and then $p\mid\binom nk$ by the interval lemma (`Erdos1093.dvd_choose_of_window`, iis:2611.00436): the lowest base-$p$ digit of $n$ is below that of $k=p+(k-p)$. $\square$

The earlier version (`Erdos1093.not_exc_of_gap`) needed $4k\le n$ only because its estimate of the length of $W$ was wasteful for $N\le5$.

## 4. Counting criteria

**Theorem 7 (`Erdos1093.exc_prime_mem_bad`).** Let $(n,k)\in\mathrm{Exc}$ and let $p$ be a prime with $k/2<p\le k$. Put $q=\lfloor n/p\rfloor$. Then $q\ge2$ and
$$\frac{n}{q+1}<p\le\frac{n-k}{q-1}.$$

*Proof.* $p\nmid\binom nk$, so by the interval lemma $n\bmod p\ge k-p$, i.e. $qp+k\le n+p$. This is the right inequality; the left one is $n<(q+1)p$. $\square$

These intervals are the gaps between consecutive windows of §3. The interval for $q$ has length $(2n-k(q+1))/(q^2-1)$, which is about $p(2p-k)/n$: short when $p$ is close to $k/2$.

**Theorem 8 (exact count; `Erdos1093.exc_card_primes_le_sum`).** Let $(n,k)\in\mathrm{Exc}$ and $B\le k$. Then
$$\#\{p\ \text{prime}:\ k/2<p\le B\}\ \le\sum_{q=\lfloor n/B\rfloor}^{\lfloor2n/k\rfloor}\Big(\Big\lfloor\frac{n-k}{q-1}\Big\rfloor-\Big\lfloor\frac{n}{q+1}\Big\rfloor\Big)$$
(each term taken as $0$ when negative). Hence if for some $B\le k$ the number of primes in $(k/2,B]$ exceeds the right-hand side, then $(n,k)\notin\mathrm{Exc}$ (`Erdos1093.not_exc_of_count_sum`).

**Corollary 9 (one prime per quotient; `Erdos1093.exc_card_primes_le`, `Erdos1093.not_exc_of_count`).** Let $(n,k)\in\mathrm{Exc}$, $B\le k$ and $2B^2\le n+B(k+1)$. Then the primes of $(k/2,B]$ have pairwise different quotients $\lfloor n/p\rfloor$, so their number is at most $\lfloor2n/k\rfloor+1-\lfloor n/B\rfloor$.

**Corollary 10 (general form; `Erdos1093.exc_card_primes_le_mul`, `Erdos1093.not_exc_of_count_mul`).** Let $(n,k)\in\mathrm{Exc}$, $B\le k$ and $W\ge0$ with $2B\le k+1+(W+1)\lfloor n/B\rfloor$. Then two primes of $(k/2,B]$ with the same quotient differ by at most $W$, so the number of primes in $(k/2,B]$ is at most $(W+1)\big(\lfloor2n/k\rfloor+1-\lfloor n/B\rfloor\big)$.

*Proof of 9 and 10.* If $p<p'$ are primes of $(k/2,B]$ with the same quotient $q$, Theorem 7 for $p'$ and $n<(q+1)p$ give $q(p'-p)+k<p+p'\le2B-1$. With $q\ge\lfloor n/B\rfloor$ this bounds $p'-p$. $\square$

*What they say in size.* Write $B=k/2+\delta$. There are about $4n\delta/k^2$ quotients, and the intervals of Theorem 7 inside $(k/2,B]$ have total length about $2\delta^2/k$, while $(k/2,B]$ has about $\delta/\ln k$ primes. So Theorem 8 excludes an exception as soon as $4n/k^2+2\delta/k$ is below $1/\ln k$ with room to spare, that is, for $n$ up to about $k^2/(4\ln k)$. **This last sentence is a heuristic, not a theorem of this note**: turning it into a statement for all $k$ needs explicit bounds for the number of primes in $(k/2,k/2+\delta]$, which I have not written down.

## 5. Relation to known bounds, and a correction to iis:2611.00436

An exception has no prime factor $\le k$ in $\binom nk$, so $n\ge g(k)$, where $g(k)$ is the Erdős–Selfridge function of problem #1095 (the least $n>k+1$ with all prime factors of $\binom nk$ above $k$). Known lower bounds for $g(k)$ therefore exclude exceptions:

- Erdős, Lacampagne and Selfridge (1993): the abstract says that the bound $g(k)>ck^2/\ln k$ is proved; it does not give $c$.
- Konyagin (Mathematika 46 (1999), 41–55): $g(k)\gg\exp(c(\log k)^2)$ in the wording of the problem page of #1095. Sorenson, Sorenson and Webster (2020) quote it as $g(k)>k^{c\log k}$ with $c>0$ and call it the strongest known result. On the publisher's page the formula in Konyagin's abstract is an image, so I take the bound from these two sources; neither says from which $k$ on it holds or what $c$ is.

**Correction.** Section 00 of iis:2611.00436 said that the range $\pi k^{3/2}/(32\ln k)<n<k^2$ was open. That was wrong for large $k$: by Konyagin's bound, for all sufficiently large $k$ there is no exception with $n$ below a constant times $\exp(c(\log k)^2)$, which is far beyond $k^2$. Likewise Corollary E there (no exception for $4k\le n\le\pi k^{3/2}/(32\ln k)$, using RH) is weaker than the unconditional bound of Erdős, Lacampagne and Selfridge for large $k$. What our statements add is different in kind: they are explicit, valid for every $k$, and machine-checked, and Theorem 8 has the same shape $k^2/\ln k$ as the 1993 bound. I do not know whether the constants in the cited bounds have been made explicit.

**What is open after this note, for $n<k^2$:** only the $k$ between $10^7$ and the (unknown to me) threshold from which the bound of Konyagin gives $g(k)\ge k^2$. Below $10^7$ the half $n<k^2$ is settled by Computation 3, and for $k\le1000$ by the kernel. The half $n\ge k^2$ is open for every $k>200$ (for $k\le200$ see iis:2611.00435 and iis:2611.00436); there the criteria of §3 and §4 say nothing.

## 6. Numbers

$G(k)$ is the largest $n$ covered by Theorem 5, i.e. $\lfloor k^2/(8(L+1))\rfloor$ for the least $L$ that satisfies its hypothesis for the true primes (a dash means it is below $2k$, which happens for every $k\le227$). $T(k)$ is the largest $T$ such that Theorem 8 excludes every $n\in[2k,T]$ (script `reports/erdos1094/cover_sum.py` in the repository; plain computation, not Lean). $w(k)$ is the least $n\ge2k$ for which no prime of $(k/2,k]$ divides $\binom nk$; no criterion that uses only those primes can pass $w(k)$.

| $k$ | $G(k)$ | $T(k)$ | $T\ln k/k^2$ | $w(k)$ |
|---|---|---|---|---|
| 41 | – | 82 | 0.18 | 110 |
| 64 | – | 137 | 0.14 | 365 |
| 100 | – | 405 | 0.19 | 2114 |
| 150 | – | 709 | 0.16 | 16349 |
| 238 | 544 | 887 | 0.09 | 8755 |
| 300 | 865 | 4980 | 0.32 | $>k^2$ |
| 500 | 2083 | 21835 | 0.54 | $>k^2$ |
| 1000 | 5952 | 37647 | 0.26 | $>k^2$ |
| 2000 | 14285 | 514071 | 0.98 | not computed |
| 3000 | 38793 | 772118 | 0.69 | not computed |
| 5000 | 100806 | 16156859 | 5.50 | not computed |

$T(k)$ is the first failure of the counting test, so it is irregular; the worst ratio in the table is $0.09$. The table is an illustration for single values of $k$, not a claim for all $k$. By Computation 3 none of these $k$ has an exception below $k^2$ anyway; the criteria matter as statements for all $k$, once explicit prime counts are put into them.

## 7. What I did not check

- Computation 3, the paragraph on size in §4 and the table of §6 are not formalized. For $2k\le n<k^2$ Computation 3 was run once per range, with two different programs agreeing for $k\le10^5$ and one program beyond; for $k+2\le n<2k$ one program was run once, and it agrees with the kernel for $k\le1000$ and with Ecklund's theorem.
- The data lists inside `Kwas.Erdos1094BelowData` are generated by a script; the kernel checks them, so an error there could only make the build fail.
- I did not read the papers of 1969, 1993 and 1999 themselves. Ecklund's theorem and the 1993 bound are taken from the abstracts on the publishers' pages (in Ecklund's abstract the formulas are images; I read their alternative text), Konyagin's bound from the page of #1095 and from the 2020 paper. Of the 2020 paper I read the abstract and the introduction.
- The two repositories of 2026 are not peer reviewed. For the table of $g(k)$ up to 400 I checked that every value satisfies the defining condition (no prime $p\le k$ divides $\binom{g(k)}k$), not that it is the least such $n$; the comparison with that table is a consistency check and no statement of this note depends on it. For the list of 55 pairs I checked the least prime factors, not the completeness of the search.
- That the Lean statements say what is claimed here is for a reader to confirm; the statements are printed below.

## Lean

Lake project https://github.com/janjarosz05/0kwas, commit `@@COMMIT@@` (Lean v4.34.1, Mathlib v4.34.1). Modules: `Kwas.Erdos1094Below`, `Kwas.Erdos1094Below1` … `Kwas.Erdos1094Below4`, `Kwas.Erdos1094BelowData`, `Kwas.Erdos1094Low` (§1), `Kwas.Erdos1094Gap2`, `Kwas.Erdos1094Count` (§3, §4), all light; `Kwas.Erdos1094Split`, `Kwas.Erdos1094K31` … `Kwas.Erdos1094K40`, `Kwas.Erdos1094Classify40` (heavy, §2). @@RECEIPT@@

```lean
theorem exc_mod_pow_le {n k p : ℕ} (he : (n, k) ∈ Exc) (hp : p.Prime) (hpk : p ≤ k) (e : ℕ) :
    k % p ^ e ≤ n % p ^ e

theorem exc_of_chkK {k p₁ p₂ : ℕ} {qs : List (ℕ × ℕ)} {known : List ℕ}
    (h : chkK k p₁ p₂ qs known = true) {n : ℕ} (he : (n, k) ∈ Exc) (hn : n < k * k) : n ∈ known

theorem exc_iff_below_sq {n k : ℕ} (hk : k ≤ 1000) (hn : n < k * k) :
    (n, k) ∈ Exc ↔ (n, k) ∈ known14

theorem exists_prime_dvd_choose_below_sq {n k : ℕ} (h29 : 29 ≤ k) (hk : k ≤ 1000) (h2 : 2 * k ≤ n)
    (hn : n < k * k) : ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ p ∣ n.choose k

theorem dvd_choose_of_mod_pow_lt {n k p e : ℕ} (hp : p.Prime) (h : n % p ^ e < k % p ^ e) :
    p ∣ n.choose k

theorem exists_prime_dvd_choose_low {n k : ℕ} (h5 : 5 ≤ k) (hk : k ≤ 1000) (h1 : k + 2 ≤ n)
    (hn : n < 2 * k) : ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ p ∣ n.choose k

theorem exists_prime_dvd_choose_lt_sq {n k : ℕ} (h29 : 29 ≤ k) (hk : k ≤ 1000) (h1 : k + 2 ≤ n)
    (hn : n < k * k) : ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ p ∣ n.choose k

theorem exc_iff_of_le_40 {n k : ℕ} (hk : k ≤ 40) : (n, k) ∈ Exc ↔ (n, k) ∈ known14

theorem new_exception_ge_41 {n k : ℕ} (he : (n, k) ∈ Exc) (hnew : (n, k) ∉ known14) : 41 ≤ k

theorem not_exc_of_gap_two {n k L : ℕ} (h2 : 2 * k ≤ n) (hL : 8 * n * (L + 1) ≤ k * k)
    (hgap : ∀ a : ℕ, k < 2 * (a + 1) → a + L ≤ k → ∃ p : ℕ, p.Prime ∧ a < p ∧ p ≤ a + L) :
    (n, k) ∉ Exc

theorem not_exc_of_prime_gap {n k L : ℕ} (h2 : 2 * k ≤ n) (hL : 8 * n * (L + 1) ≤ k * k)
    (hgap : ∀ q : ℕ, q.Prime → q < k → ∃ p : ℕ, p.Prime ∧ q < p ∧ p ≤ q + L) :
    (n, k) ∉ Exc

theorem exc_prime_mem_bad {n k p : ℕ} (he : (n, k) ∈ Exc) (hp : p.Prime) (h1 : k < 2 * p) (h2 : p ≤ k) :
    2 ≤ n / p ∧ n / (n / p + 1) < p ∧ p ≤ (n - k) / (n / p - 1)

theorem exc_card_primes_le_sum {n k B : ℕ} (he : (n, k) ∈ Exc) (hB : B ≤ k) :
    ((Finset.Ioc (k / 2) B).filter Nat.Prime).card ≤
      ∑ q ∈ Finset.Icc (n / B) (2 * n / k), ((n - k) / (q - 1) - n / (q + 1))

theorem exc_card_primes_le {n k B : ℕ} (he : (n, k) ∈ Exc) (hB : B ≤ k)
    (hn : B * (2 * B) ≤ n + B * (k + 1)) :
    ((Finset.Ioc (k / 2) B).filter Nat.Prime).card ≤ 2 * n / k + 1 - n / B

theorem exc_card_primes_le_mul {n k B W : ℕ} (he : (n, k) ∈ Exc) (hB : B ≤ k)
    (hW : 2 * B ≤ k + 1 + (W + 1) * (n / B)) :
    ((Finset.Ioc (k / 2) B).filter Nat.Prime).card ≤ (W + 1) * (2 * n / k + 1 - n / B)
```
