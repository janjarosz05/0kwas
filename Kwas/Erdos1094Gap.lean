import Kwas.Erdos1094Window

/-! Erdős Problem 1094: prime gaps of length `L` in `(k/2, k]` exclude exceptions with `4k ≤ n` and
`8 n (L + 1) ≤ k²` (continues namespace Erdos1093). -/

namespace Erdos1093

/-- **Gap criterion.** Suppose every interval `(a, a + L]` with `k < 2 (a + 1)` and `a + L ≤ k` contains a prime.
If `4 * k ≤ n` and `8 * n * (L + 1) ≤ k * k`, then `(n, k)` is not an exception of Erdős problem 1094. -/
theorem not_exc_of_gap {n k L : ℕ} (h4 : 4 * k ≤ n) (hL : 8 * n * (L + 1) ≤ k * k)
    (hgap : ∀ a : ℕ, k < 2 * (a + 1) → a + L ≤ k → ∃ p : ℕ, p.Prime ∧ a < p ∧ p ≤ a + L) :
    (n, k) ∉ Exc := by
  intro he
  have hk : 0 < k := he.1
  have hM1 : (2 * n / k) * k ≤ 2 * n := Nat.div_mul_le_self _ _
  have hM2 : 2 * n < (2 * n / k + 1) * k := by
    have := Nat.lt_succ_iff.2 (le_refl (2 * n / k))
    exact (Nat.div_lt_iff_lt_mul hk).1 this
  have hM8 : 8 ≤ 2 * n / k := by
    rw [Nat.le_div_iff_mul_le hk]; omega
  obtain ⟨N, hN⟩ : ∃ N, 2 * n / k = N + 1 + 1 := ⟨2 * n / k - 2, by omega⟩
  rw [hN] at hM1 hM2
  have hNpos : 0 < N := by omega
  obtain ⟨d, rfl⟩ : ∃ d, n = k + d := ⟨n - k, by omega⟩
  -- window ((n-k)/N, n/(N+1)] = (d/N, (k+d)/(N+1)]
  have ha1 : (d / N) * N ≤ d := Nat.div_mul_le_self _ _
  have ha2 : d < (d / N + 1) * N := by
    have := Nat.lt_succ_iff.2 (le_refl (d / N))
    exact (Nat.div_lt_iff_lt_mul hNpos).1 this
  generalize d / N = a at ha1 ha2
  have e1 : (N + 1 + 1) * k = k * N + 2 * k := by ring
  have e2 : (N + 1 + 1 + 1) * k = k * N + 3 * k := by ring
  have hka : k * N ≤ 2 * d := by linarith
  have hkN : k ≤ k * N := Nat.le_mul_of_pos_right k hNpos
  have h2a : k < 2 * (a + 1) := by
    by_contra h
    push Not at h
    have h1 : 2 * (a + 1) * N ≤ k * N := Nat.mul_le_mul_right N h
    have h2 : 2 * (a + 1) * N = 2 * ((a + 1) * N) := by ring
    omega
  -- size: 2 (L+1)(N+1) N ≤ n
  have hA : (N + 1) * k ≤ 2 * (k + d) := by linarith [show (N + 1) * k = k * N + k by ring]
  have hB : N * k ≤ 2 * (k + d) := by linarith [show N * k = k * N by ring]
  have hC : (L + 1) * ((N + 1) * k) * (N * k) ≤ (L + 1) * (2 * (k + d)) * (2 * (k + d)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hA) hB
  have hD : (L + 1) * (2 * (k + d)) * (2 * (k + d)) * 2 ≤ (k + d) * (k * k) := by
    calc (L + 1) * (2 * (k + d)) * (2 * (k + d)) * 2 = (k + d) * (8 * (k + d) * (L + 1)) := by ring
      _ ≤ (k + d) * (k * k) := Nat.mul_le_mul_left _ hL
  have hE : ((L + 1) * (N + 1) * N * 2) * (k * k) ≤ (k + d) * (k * k) := by
    calc ((L + 1) * (N + 1) * N * 2) * (k * k) = (L + 1) * ((N + 1) * k) * (N * k) * 2 := by ring
      _ ≤ (L + 1) * (2 * (k + d)) * (2 * (k + d)) * 2 := Nat.mul_le_mul_right 2 hC
      _ ≤ (k + d) * (k * k) := hD
  have hF : (L + 1) * (N + 1) * N * 2 ≤ k + d := Nat.le_of_mul_le_mul_right hE (Nat.mul_pos hk hk)
  have e3 : (L + 1) * (N + 1) * N = L * (N + 1) * N + N * N + N := by ring
  -- right end: (a + L)(N+1) ≤ n
  have key : (a + L) * (N + 1) * N ≤ (k + d) * N := by
    have e4 : (a + L) * (N + 1) * N = a * N * N + a * N + L * (N + 1) * N := by ring
    have e5 : (k + d) * N = k * N + d * N := by ring
    have h5 : a * N * N ≤ d * N := Nat.mul_le_mul_right N ha1
    have h6 : (L * (N + 1) * N + N * N + N) * 2 ≤ k + d := by rw [← e3]; exact hF
    -- need a N + L (N+1) N ≤ k N ; a N ≤ d and k N > 2 d - k ... use 2n < (N+3)k
    have h7 : 2 * (k + d) < k * N + 3 * k := by linarith
    have h8 : 0 ≤ N * N := Nat.zero_le _
    linarith
  have hlen : (a + L) * (N + 1) ≤ k + d := Nat.le_of_mul_le_mul_right key hNpos
  have hb : a + L ≤ k := by
    by_contra h
    push Not at h
    have h1 : (k + 1) * (N + 1) ≤ (a + L) * (N + 1) := Nat.mul_le_mul_right _ h
    have h2 : (k + 1) * (N + 1) = k * N + k + N + 1 := by ring
    linarith
  obtain ⟨p, hp, hap, hpL⟩ := hgap a h2a hb
  refine exc_no_window (N := N + 1) he hp (by omega) (by omega) ?_ ?_
  · calc (N + 1) * p ≤ (N + 1) * (a + L) := Nat.mul_le_mul_left _ hpL
      _ = (a + L) * (N + 1) := Nat.mul_comm _ _
      _ ≤ k + d := hlen
  · have h1 : (a + 1) * N ≤ p * N := Nat.mul_le_mul_right _ hap
    have e : (N + 1) * p = p * N + p := by ring
    omega

end Erdos1093

#print axioms Erdos1093.not_exc_of_gap
