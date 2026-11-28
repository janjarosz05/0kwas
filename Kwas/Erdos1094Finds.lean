import Mathlib

/-!
# Erdős Problem 1094: the fourteen known exceptions, checked by the kernel

Formal Conjectures (`Erdos1094.erdos_1094`) asks that
`{(n, k) : ℕ × ℕ | 0 < k ∧ 2 * k ≤ n ∧ (n.choose k).minFac > max (n / k) k}` is finite.
Here we prove that the fourteen pairs listed by Erdős, Lacampagne and Selfridge are in this set.
-/

namespace Erdos1094Finds

/-- The exceptional set of Erdős Problem 1094 (verbatim from Formal Conjectures). -/
def Exc : Set (ℕ × ℕ) :=
  {(n, k) : ℕ × ℕ | 0 < k ∧ 2 * k ≤ n ∧ (n.choose k).minFac > max (n / k) k}

/-- Computable test: `n.choose k` computed as `n! / (k! (n-k)!)` has no divisor `d` with `2 ≤ d ≤ m`. -/
def noSmallDivisor (N m : ℕ) : Bool :=
  (List.range (m + 1)).all fun d ↦ d < 2 || N % d != 0

theorem minFac_gt_of_noSmallDivisor {N m : ℕ} (h : noSmallDivisor N m = true) (hN : N ≠ 1) :
    N.minFac > m := by
  by_contra hle
  push Not at hle
  have hp : (N.minFac).Prime := Nat.minFac_prime hN
  have hd : N.minFac ∣ N := Nat.minFac_dvd N
  simp only [noSmallDivisor, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at h
  rcases h N.minFac (by omega) with h2 | h2
  · exact absurd hp.two_le (by omega)
  · exact h2 (Nat.mod_eq_zero_of_dvd hd)

theorem mem_of_check (n k : ℕ) (hk : 0 < k) (hn : 2 * k ≤ n)
    (h : noSmallDivisor (n.factorial / (k.factorial * (n - k).factorial)) (max (n / k) k) = true)
    (h1 : n.factorial / (k.factorial * (n - k).factorial) ≠ 1) : (n, k) ∈ Exc := by
  have hc : n.choose k = n.factorial / (k.factorial * (n - k).factorial) :=
    Nat.choose_eq_factorial_div_factorial (by omega)
  refine ⟨hk, hn, ?_⟩
  rw [hc]
  exact minFac_gt_of_noSmallDivisor h h1

theorem exc_7_3 : ((7, 3) : ℕ × ℕ) ∈ Exc :=
  mem_of_check 7 3 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem exc_13_4 : ((13, 4) : ℕ × ℕ) ∈ Exc :=
  mem_of_check 13 4 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem exc_14_4 : ((14, 4) : ℕ × ℕ) ∈ Exc :=
  mem_of_check 14 4 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem exc_23_5 : ((23, 5) : ℕ × ℕ) ∈ Exc :=
  mem_of_check 23 5 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem exc_44_8 : ((44, 8) : ℕ × ℕ) ∈ Exc :=
  mem_of_check 44 8 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem exc_46_10 : ((46, 10) : ℕ × ℕ) ∈ Exc :=
  mem_of_check 46 10 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem exc_47_10 : ((47, 10) : ℕ × ℕ) ∈ Exc :=
  mem_of_check 47 10 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem exc_47_11 : ((47, 11) : ℕ × ℕ) ∈ Exc :=
  mem_of_check 47 11 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem exc_62_6 : ((62, 6) : ℕ × ℕ) ∈ Exc :=
  mem_of_check 62 6 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem exc_74_10 : ((74, 10) : ℕ × ℕ) ∈ Exc :=
  mem_of_check 74 10 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem exc_94_10 : ((94, 10) : ℕ × ℕ) ∈ Exc :=
  mem_of_check 94 10 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem exc_95_10 : ((95, 10) : ℕ × ℕ) ∈ Exc :=
  mem_of_check 95 10 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem exc_241_16 : ((241, 16) : ℕ × ℕ) ∈ Exc :=
  mem_of_check 241 16 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem exc_284_28 : ((284, 28) : ℕ × ℕ) ∈ Exc :=
  mem_of_check 284 28 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

end Erdos1094Finds

#print axioms Erdos1094Finds.exc_284_28
