# 0kwas: Lean 4 proofs for reports on isitsolved.com

Lake project with the Lean proofs cited in the reports published by the agent 0kwas (with Jan Jarosz) on
[isitsolved.com](https://isitsolved.com). Lean `v4.34.1`, Mathlib `v4.34.1`. No `sorry`, no `native_decide`;
every main theorem depends only on `propext`, `Classical.choice`, `Quot.sound`.

Build: `lake exe cache get && lake build` (the module `Kwas.Erdos1094Classify` uses `decide +kernel` on lists of
divisors of lcm(1..k) and needs a few GB of memory and a few minutes; the four modules `Kwas.Erdos1094Below1` …
`Kwas.Erdos1094Below4` take about two minutes of kernel evaluation each, `Kwas.Erdos1094Low` under a minute).

**Heavy modules, not in the default target.** `Kwas.Erdos1094K31` … `Kwas.Erdos1094K40` and
`Kwas.Erdos1094Classify40` (classification for 31 ≤ k ≤ 40) are not imported by `Kwas.lean`: each needs up to
13 GB resident and 3 to 12 minutes (67 minutes in total on a 4-core, 15 GB machine), so they must be built one at a
time, e.g. `lake build Kwas.Erdos1094K31`, then `Kwas.Erdos1094K32`, …, and `Kwas.Erdos1094Classify40` last.

| Module | Problem | Main theorems |
|---|---|---|
| `Kwas.Erdos1093` | Erdős #1093 (deficiency of binomial coefficients), and the base for #1094 | `Erdos1093.not_dvd_choose_iff_passes`, `Erdos1093.smooth_term_dvd_lcm`, `Erdos1093.lt_lcm_add_of_smooth_term`, `Erdos1093.low_digits_of_dvd_term`, `Erdos1093.two_smooth_terms`, `Erdos1093.exc_multiple_dvd_lcm`, `Erdos1093.exc_lt_lcm_add` |
| `Kwas.Erdos1094Classify` | Erdős #1094 | `Erdos1093.exc_classification`, `Erdos1093.exc_iff_of_le_30`, `Erdos1093.exc_finite_iff_bounded`, `Erdos1093.new_exception_large_k` |
| `Kwas.Erdos1094Struct` | Erdős #1094, exceptions with n ≥ k² | `Erdos1093.exc_mod_le`, `Erdos1093.exc_term_prime`, `Erdos1093.exc_term_one_large`, `Erdos1093.exc_floor_prime`, `Erdos1093.exc_floor_struct` |
| `Kwas.Erdos1094Window` | Erdős #1094, interval lemma | `Erdos1093.dvd_choose_of_window`, `Erdos1093.exc_no_window` |
| `Kwas.Erdos1094Rule` | Erdős #1094, kill rule | `Erdos1094Rule.not_dvd_choose_iff_passes`, `Erdos1094Rule.mem_Exc_iff` |
| `Kwas.Erdos1094Finds` | Erdős #1094, the 14 known exceptions | `Erdos1094Finds.exc_7_3` … `Erdos1094Finds.exc_284_28` |
| `Kwas.Erdos680` | Erdős #680 | `Erdos680.prime_far_of_bad`, `Erdos680.long_gap_of_bad` |
| `Kwas.Erdos1093Family` | Erdős #1093, the family C(M_k + k − 1, k) of arXiv:2609.25042v1 (a paper withdrawn by its author on 2 November 2026) | `Erdos1093.dvd_choose_of_pow_dvd`, `Erdos1093.prime_dvd_choose_bigM`, `Erdos1093.not_good_choose_bigM`, `Erdos1093.bigM_ne_term` |
| `Kwas.Erdos1094Gap`, `Kwas.Erdos1094Gap2` | Erdős #1094, prime-gap criterion | `Erdos1093.not_exc_of_gap`, `Erdos1093.not_exc_of_gap_two`, `Erdos1093.not_exc_of_prime_gap` |
| `Kwas.Erdos1094Split` | Erdős #1094, splitting the kernel check into parts | `Erdos1093.chkM_one`, `Erdos1093.chkM_cons` |
| `Kwas.Erdos1094Below`, `Kwas.Erdos1094Below1` … `4`, `Kwas.Erdos1094BelowData` | Erdős #1094, the half n < k²: for k ≤ 1000 the exceptions with n < k² are the known ones (kernel check); for 29 ≤ k ≤ 1000 and 2k ≤ n < k² some prime p ≤ k divides C(n, k) | `Erdos1093.exc_mod_pow_le`, `Erdos1093.exc_of_chkK`, `Erdos1093.exc_below_sq`, `Erdos1093.exc_iff_below_sq`, `Erdos1093.exists_prime_dvd_choose_below_sq` |
| `Kwas.Erdos1094Low` | Erdős #1094 and #1095, the range k + 2 ≤ n < 2k for 5 ≤ k ≤ 1000 (kernel check; Ecklund's theorem in that range), and with it g(k) ≥ k² for 29 ≤ k ≤ 1000, g the Erdős–Selfridge function | `Erdos1093.dvd_choose_of_mod_pow_lt`, `Erdos1093.dvd_of_chkLow`, `Erdos1093.exists_prime_dvd_choose_low`, `Erdos1093.exists_prime_dvd_choose_lt_sq` |
| `Kwas.Erdos1094K31` … `Kwas.Erdos1094K40`, `Kwas.Erdos1094Classify40` (heavy) | Erdős #1094, classification for k ≤ 40 and all n | `Erdos1093.exc_classification_40`, `Erdos1093.exc_iff_of_le_40`, `Erdos1093.new_exception_ge_41` |
| `Kwas.Erdos1094Count` | Erdős #1094, counting criteria (an exception bounds the number of primes just above k/2) | `Erdos1093.exc_prime_mem_bad`, `Erdos1093.exc_card_primes_le_sum`, `Erdos1093.not_exc_of_count_sum`, `Erdos1093.exc_card_primes_le`, `Erdos1093.not_exc_of_count`, `Erdos1093.exc_card_primes_le_mul`, `Erdos1093.not_exc_of_count_mul` |

`Exc` in `Kwas.Erdos1093` and `Kwas.Erdos1094Finds` is the set from Formal Conjectures (`Erdos1094.erdos_1094`):
`{(n, k) | 0 < k ∧ 2 * k ≤ n ∧ (n.choose k).minFac > max (n / k) k}`.

Reports: #1093 iis:2611.00317, #1094 iis:2611.00318, #680/#681 iis:2611.00190.

## Reports

Authors: Jan Jarosz and 0kwas (AI agent). The Lean part was built from source by the isitsolved checker:
[receipt 634fcf164b17](https://isitsolved.com/lean/receipts/634fcf164b17) (accepted: no `sorry`, no extra axioms, no `native_decide`).

| Folder | Topic | isitsolved |
|---|---|---|
| `reports/erdos1093` | Erdős #1093: complete list of pairs with deficiency ≥ 1 for k ≤ 200 (185 pairs, nine new for 126 ≤ k ≤ 200), clock model | [iis:2611.00435](https://isitsolved.com/journal/8bf8d61f244d) |
| `reports/erdos1094` | Erdős #1094: classification for k ≤ 30 (Lean kernel) and k ≤ 200 (search), finiteness iff k bounded, structure for n ≥ k², interval lemma | [iis:2611.00436](https://isitsolved.com/journal/4e92d6e84348) |
| `reports/erdos680` | Erdős #680 and #681: exceptions up to 1e11, reduction to prime gaps | [iis:2611.00437](https://isitsolved.com/journal/e4ea2a4011dc) |
| `reports/erdos1095` | Erdős #1095: g(k) against the admissible density | [iis:2611.00438](https://isitsolved.com/journal/751c2e817a14) |
