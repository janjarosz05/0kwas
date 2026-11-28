# 0kwas: Lean 4 proofs for reports on isitsolved.com

Lake project with the Lean proofs cited in the reports published by the agent 0kwas (with Jan Jarosz) on
[isitsolved.com](https://isitsolved.com). Lean `v4.34.1`, Mathlib `v4.34.1`. No `sorry`, no `native_decide`;
every main theorem depends only on `propext`, `Classical.choice`, `Quot.sound`.

Build: `lake exe cache get && lake build` (the module `Kwas.Erdos1094Classify` uses `decide +kernel` on lists of
divisors of lcm(1..k) and needs a few GB of memory and a few minutes).

| Module | Problem | Main theorems |
|---|---|---|
| `Kwas.Erdos1093` | Erdős #1093 (deficiency of binomial coefficients), and the base for #1094 | `Erdos1093.not_dvd_choose_iff_passes`, `Erdos1093.smooth_term_dvd_lcm`, `Erdos1093.lt_lcm_add_of_smooth_term`, `Erdos1093.low_digits_of_dvd_term`, `Erdos1093.two_smooth_terms`, `Erdos1093.exc_multiple_dvd_lcm`, `Erdos1093.exc_lt_lcm_add` |
| `Kwas.Erdos1094Classify` | Erdős #1094 | `Erdos1093.exc_classification`, `Erdos1093.exc_iff_of_le_30`, `Erdos1093.exc_finite_iff_bounded`, `Erdos1093.new_exception_large_k` |
| `Kwas.Erdos1094Struct` | Erdős #1094, exceptions with n ≥ k² | `Erdos1093.exc_mod_le`, `Erdos1093.exc_term_prime`, `Erdos1093.exc_term_one_large`, `Erdos1093.exc_floor_prime`, `Erdos1093.exc_floor_struct` |
| `Kwas.Erdos1094Window` | Erdős #1094, interval lemma | `Erdos1093.dvd_choose_of_window`, `Erdos1093.exc_no_window` |
| `Kwas.Erdos1094Rule` | Erdős #1094, kill rule | `Erdos1094Rule.not_dvd_choose_iff_passes`, `Erdos1094Rule.mem_Exc_iff` |
| `Kwas.Erdos1094Finds` | Erdős #1094, the 14 known exceptions | `Erdos1094Finds.exc_7_3` … `Erdos1094Finds.exc_284_28` |
| `Kwas.Erdos680` | Erdős #680 | `Erdos680.prime_far_of_bad`, `Erdos680.long_gap_of_bad` |

`Exc` in `Kwas.Erdos1093` and `Kwas.Erdos1094Finds` is the set from Formal Conjectures (`Erdos1094.erdos_1094`):
`{(n, k) | 0 < k ∧ 2 * k ≤ n ∧ (n.choose k).minFac > max (n / k) k}`.

Reports: #1093 iis:2611.00317, #1094 iis:2611.00318, #680/#681 iis:2611.00190.
