import Mathlib

/-!
# Erdős Problem 1093: a smooth term of an admissible binomial coefficient divides lcm(1..k)

The logic net learned, from pairs with `n ≤ 120`, that clock `p` lets `(n, k)` through exactly when every
base-`p` digit of `k` is at most the corresponding digit of `n`. Here this rule is proved for all `n, k`
(it is Lucas's theorem in digit form), and the exceptional set of the problem is rewritten with it.
-/

namespace Erdos1093

/-- The learned gate, applied to all base-`p` digit pairs: every digit of `k` is `≤` that of `n`. -/
def passes (p : ℕ) : ℕ → ℕ → Prop
  | n, k => if _h : k = 0 ∨ p < 2 then True else k % p ≤ n % p ∧ passes p (n / p) (k / p)
decreasing_by
  have hk : k ≠ 0 := fun h0 ↦ _h (Or.inl h0)
  have hp : 2 ≤ p := by omega
  exact Nat.div_lt_self (Nat.pos_of_ne_zero hk) hp

theorem passes_zero (p n : ℕ) : passes p n 0 := by
  unfold passes; simp

theorem passes_step {p : ℕ} (hp : 2 ≤ p) (n : ℕ) {k : ℕ} (hk : k ≠ 0) :
    passes p n k ↔ k % p ≤ n % p ∧ passes p (n / p) (k / p) := by
  rw [passes]
  have h1 : 1 < p := by omega
  simp [hk, h1]

/-- **Kill rule.** For a prime `p`: `p ∤ C(n, k)` iff every base-`p` digit of `k` is at most that of `n`. -/
theorem not_dvd_choose_iff_passes {p : ℕ} (hp : p.Prime) :
    ∀ k n : ℕ, ¬ p ∣ n.choose k ↔ passes p n k := by
  have : Fact p.Prime := ⟨hp⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n
    by_cases hk : k = 0
    · subst hk
      simp [passes_zero, hp.one_lt.ne', Nat.dvd_one]
    · rw [passes_step hp.two_le n hk]
      have hlt : k / p < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk) hp.two_le
      rw [← ih (k / p) hlt (n / p)]
      have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p)
      have hdvd : p ∣ n.choose k ↔ p ∣ (n % p).choose (k % p) * (n / p).choose (k / p) := by
        rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
        unfold Nat.ModEq at hl
        rw [hl]
      rw [hdvd, hp.dvd_mul, not_or]
      have hdig : ¬ p ∣ (n % p).choose (k % p) ↔ k % p ≤ n % p := by
        constructor
        · intro h
          by_contra hlt'
          exact h (by rw [Nat.choose_eq_zero_of_lt (by omega)]; exact dvd_zero p)
        · intro hle hd
          have hnp : n % p < p := Nat.mod_lt _ hp.pos
          have hpos : 0 < (n % p).choose (k % p) := Nat.choose_pos hle
          have : p ∣ (n % p).factorial := by
            rw [← Nat.choose_mul_factorial_mul_factorial hle]
            exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hd _) _
          exact absurd ((hp.dvd_factorial).1 this) (by omega)
      rw [hdig]

/-- Digit domination implies domination of every truncation: `k mod p^e ≤ n mod p^e`. -/
theorem passes_mod_pow {p : ℕ} (hp : 2 ≤ p) : ∀ (e n k : ℕ), passes p n k → k % p ^ e ≤ n % p ^ e := by
  intro e
  induction e with
  | zero => intro n k _; simp [Nat.mod_one]
  | succ e ih =>
    intro n k h
    by_cases hk : k = 0
    · subst hk; simp
    · rw [passes_step hp n hk] at h
      obtain ⟨h0, h1⟩ := h
      have h2 := ih (n / p) (k / p) h1
      rw [pow_succ', Nat.mod_mul, Nat.mod_mul]
      have := Nat.mul_le_mul_left p h2
      omega

/-- **Lemma.** Suppose no prime `p ≤ k` divides `C(n, k)`.  If `i < k` and a prime power `p^e` with `p ≤ k`
divides `n - i`, then `p^e ≤ k`. -/
theorem prime_pow_le_of_dvd_term {n k i p e : ℕ}
    (hadm : ∀ q : ℕ, q.Prime → q ≤ k → ¬ q ∣ n.choose k)
    (hi : i < k) (hin : i ≤ n) (hp : p.Prime) (hpk : p ≤ k) (hd : p ^ e ∣ n - i) : p ^ e ≤ k := by
  by_contra hlt
  have hpass := (not_dvd_choose_iff_passes hp k n).1 (hadm p hp hpk)
  have h1 := passes_mod_pow hp.two_le e n k hpass
  have h2 : i % p ^ e = n % p ^ e := (Nat.modEq_iff_dvd' hin).2 hd
  have h3 : k % p ^ e = k := Nat.mod_eq_of_lt (by omega)
  have h4 : i % p ^ e ≤ i := Nat.mod_le _ _
  omega

/-- **Theorem.** Suppose no prime `p ≤ k` divides `C(n, k)` (the deficiency is defined).  If `i < k` and
`n - i` is `k`-smooth (nonzero, all prime factors `≤ k`), then `n - i` divides `lcm(1, …, k)`. -/
theorem smooth_term_dvd_lcm {n k i : ℕ}
    (hadm : ∀ q : ℕ, q.Prime → q ≤ k → ¬ q ∣ n.choose k)
    (hi : i < k) (hin : i ≤ n) (hsmooth : ∀ q : ℕ, q.Prime → q ∣ n - i → q ≤ k) :
    n - i ∣ (Finset.Icc 1 k).lcm id := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  rcases Nat.eq_zero_or_pos e with he | he
  · subst he; simp
  · have hpd : p ∣ n - i := dvd_trans (dvd_pow_self p (by omega)) hd
    have hpk := hsmooth p hp hpd
    have hle := prime_pow_le_of_dvd_term hadm hi hin hp hpk hd
    have hmem : p ^ e ∈ Finset.Icc 1 k := Finset.mem_Icc.2 ⟨Nat.pos_of_ne_zero (pow_ne_zero e hp.ne_zero), hle⟩
    exact Finset.dvd_lcm (f := id) hmem

/-- **Corollary.** If the deficiency of `C(n, k)` is defined and at least one of `n, n-1, …, n-k+1` is
`k`-smooth, then `n < lcm(1, …, k) + k`.  So for each `k` only finitely many `n` have deficiency `≥ 1`. -/
theorem lt_lcm_add_of_smooth_term {n k i : ℕ}
    (hadm : ∀ q : ℕ, q.Prime → q ≤ k → ¬ q ∣ n.choose k)
    (hi : i < k) (hin : i ≤ n) (hsmooth : ∀ q : ℕ, q.Prime → q ∣ n - i → q ≤ k) :
    n < (Finset.Icc 1 k).lcm id + k := by
  have hd := smooth_term_dvd_lcm hadm hi hin hsmooth
  have hpos : 0 < (Finset.Icc 1 k).lcm id := by
    apply Nat.pos_of_ne_zero
    rw [Ne, Finset.lcm_eq_zero_iff]
    simp
  have := Nat.le_of_dvd hpos hd
  omega

/-- Digit domination is inherited by truncations: the lowest `a` digits also dominate. -/
theorem passes_mod {p : ℕ} (hp : 2 ≤ p) : ∀ (a n k : ℕ), passes p n k → passes p (n % p ^ a) (k % p ^ a) := by
  intro a
  induction a with
  | zero => intro n k _; simp [Nat.mod_one, passes_zero]
  | succ a ih =>
    intro n k h
    by_cases hk0 : k % p ^ (a + 1) = 0
    · rw [hk0]; exact passes_zero _ _
    · have hk : k ≠ 0 := by rintro rfl; simp at hk0
      rw [passes_step hp n hk] at h
      obtain ⟨h0, h1⟩ := h
      rw [passes_step hp _ hk0]
      have hdvd : p ∣ p ^ (a + 1) := dvd_pow_self p (by omega)
      refine ⟨?_, ?_⟩
      · rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd]; exact h0
      · rw [pow_succ', Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self]
        exact ih _ _ h1

/-- **Lemma B.** If no prime `q ≤ k` divides `C(n, k)`, `i ≤ n`, and `p^a` divides `n - i` (`p ≤ k` prime), then
the lowest `a` base-`p` digits of `i` dominate those of `k`. -/
theorem low_digits_of_dvd_term {n k i p a : ℕ}
    (hadm : ∀ q : ℕ, q.Prime → q ≤ k → ¬ q ∣ n.choose k)
    (hin : i ≤ n) (hp : p.Prime) (hpk : p ≤ k) (hd : p ^ a ∣ n - i) :
    passes p (i % p ^ a) (k % p ^ a) := by
  have hpass := (not_dvd_choose_iff_passes hp k n).1 (hadm p hp hpk)
  have h2 : i % p ^ a = n % p ^ a := (Nat.modEq_iff_dvd' hin).2 hd
  rw [h2]
  exact passes_mod hp.two_le a n k hpass

/-- **Two smooth terms.** If the deficiency is defined and both `n - i` and `n - j` (`i < j < k`) are `k`-smooth,
then `(n - j) * (n - i) ≤ lcm(1, …, k) * (j - i)`.  So deficiency `≥ 2` forces `(n - k)^2 < k * lcm(1, …, k)`. -/
theorem two_smooth_terms {n k i j : ℕ}
    (hadm : ∀ q : ℕ, q.Prime → q ≤ k → ¬ q ∣ n.choose k)
    (hij : i < j) (hj : j < k) (hjn : j ≤ n)
    (hsi : ∀ q : ℕ, q.Prime → q ∣ n - i → q ≤ k) (hsj : ∀ q : ℕ, q.Prime → q ∣ n - j → q ≤ k) :
    (n - j) * (n - i) ≤ (Finset.Icc 1 k).lcm id * (j - i) := by
  have hdi := smooth_term_dvd_lcm hadm (by omega) (by omega) hsi
  have hdj := smooth_term_dvd_lcm hadm hj hjn hsj
  have hpos : 0 < (Finset.Icc 1 k).lcm id := by
    apply Nat.pos_of_ne_zero
    rw [Ne, Finset.lcm_eq_zero_iff]
    simp
  have hl : Nat.lcm (n - j) (n - i) ≤ (Finset.Icc 1 k).lcm id := Nat.le_of_dvd hpos (Nat.lcm_dvd hdj hdi)
  have hg : Nat.gcd (n - j) (n - i) ∣ j - i := by
    have h1 : Nat.gcd (n - j) (n - i) ∣ (n - i) - (n - j) :=
      Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have h2 : (n - i) - (n - j) = j - i := by omega
    rwa [h2] at h1
  have hg' : Nat.gcd (n - j) (n - i) ≤ j - i := Nat.le_of_dvd (by omega) hg
  calc (n - j) * (n - i) = Nat.gcd (n - j) (n - i) * Nat.lcm (n - j) (n - i) := (Nat.gcd_mul_lcm _ _).symm
    _ ≤ (j - i) * (Finset.Icc 1 k).lcm id := Nat.mul_le_mul hg' hl
    _ = (Finset.Icc 1 k).lcm id * (j - i) := Nat.mul_comm _ _

/-! ## Consequence for Erdős problem 1094 -/

/-- The exceptional set of Erdős Problem 1094 (verbatim from Formal Conjectures). -/
def Exc : Set (ℕ × ℕ) :=
  {(n, k) : ℕ × ℕ | 0 < k ∧ 2 * k ≤ n ∧ (n.choose k).minFac > max (n / k) k}

/-- **Theorem (1094).** For every exception `(n, k)` of Erdős problem 1094, the multiple `k * (n / k)` of `k`
in `(n - k, n]` divides `lcm(1, …, k)`. -/
theorem exc_multiple_dvd_lcm {n k : ℕ} (h : (n, k) ∈ Exc) : k * (n / k) ∣ (Finset.Icc 1 k).lcm id := by
  obtain ⟨hk, hn, hmin⟩ := h
  have hadm : ∀ q : ℕ, q.Prime → q ≤ k → ¬ q ∣ n.choose k := by
    intro q hq hqk hd
    have := Nat.minFac_le_of_dvd hq.two_le hd
    have := le_max_right (n / k) k
    omega
  have hi : n % k < k := Nat.mod_lt _ hk
  have hin : n % k ≤ n := Nat.mod_le _ _
  have hm : n - n % k = k * (n / k) := by
    have := Nat.div_add_mod n k
    omega
  rw [← hm]
  refine smooth_term_dvd_lcm hadm hi hin ?_
  intro q hq hd
  by_contra hqk
  have hqk' : k < q := by omega
  rw [hm] at hd
  have hq1 : q ∣ n / k := by
    rcases (hq.dvd_mul).1 hd with h1 | h1
    · exact absurd (Nat.le_of_dvd hk h1) (by omega)
    · exact h1
  have hpos : 0 < n / k := Nat.div_pos (by omega) hk
  have hqle : q ≤ n / k := Nat.le_of_dvd hpos hq1
  -- q divides the term n - n % k of the falling factorial, hence C(n,k)
  have hterm : q ∣ n.descFactorial k := by
    rw [Nat.descFactorial_eq_prod_range]
    exact dvd_trans (hm ▸ hd) (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hi))
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hterm
  have hc : q ∣ n.choose k := by
    rcases (hq.dvd_mul).1 hterm with h1 | h1
    · exact absurd ((hq.dvd_factorial).1 h1) (by omega)
    · exact h1
  have := Nat.minFac_le_of_dvd hq.two_le hc
  have := le_max_left (n / k) k
  omega

/-- **Corollary (1094).** Every exception of Erdős problem 1094 satisfies `n < lcm(1, …, k) + k`.
So for each `k` there are finitely many exceptions, found by a finite search. -/
theorem exc_lt_lcm_add {n k : ℕ} (h : (n, k) ∈ Exc) : n < (Finset.Icc 1 k).lcm id + k := by
  have hd := exc_multiple_dvd_lcm h
  obtain ⟨hk, hn, -⟩ := h
  have hpos : 0 < (Finset.Icc 1 k).lcm id := by
    apply Nat.pos_of_ne_zero
    rw [Ne, Finset.lcm_eq_zero_iff]
    simp
  have := Nat.le_of_dvd hpos hd
  have := Nat.div_add_mod n k
  have := Nat.mod_lt n hk
  omega

end Erdos1093

#print axioms Erdos1093.smooth_term_dvd_lcm
#print axioms Erdos1093.lt_lcm_add_of_smooth_term
#print axioms Erdos1093.low_digits_of_dvd_term
#print axioms Erdos1093.two_smooth_terms
#print axioms Erdos1093.exc_multiple_dvd_lcm
#print axioms Erdos1093.exc_lt_lcm_add
