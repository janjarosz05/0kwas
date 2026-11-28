import Kwas.Erdos1093

/-! Erdős Problem 1094: Window (continues namespace Erdos1093). -/

namespace Erdos1093

/-- Interval lemma. `p` prime in `(k/2, k]` and `N * p ≤ n < N * p + k - p` imply `p ∣ C(n, k)`. -/
theorem dvd_choose_of_window {n k N p : ℕ} (hp : p.Prime) (hp2 : k < 2 * p) (hpk : p ≤ k)
    (hNp : N * p ≤ n) (hlow : n + p < N * p + k) : p ∣ n.choose k := by
  by_contra hnd
  have hpass := (not_dvd_choose_iff_passes hp k n).1 hnd
  have hk0 : k ≠ 0 := by have := hp.two_le; omega
  rw [passes_step hp.two_le n hk0] at hpass
  have h1 := hpass.1
  have hkmod : k % p = k - p := by
    rw [Nat.mod_eq_sub_mod hpk, Nat.mod_eq_of_lt (by omega)]
  have hdiv : N ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).2 hNp
  have hdm := Nat.mod_add_div n p
  have hm : p * N ≤ p * (n / p) := Nat.mul_le_mul_left p hdiv
  have hc : N * p = p * N := Nat.mul_comm N p
  omega

/-- An exception of Erdős 1094 has no prime in any window `((n - k)/(N - 1), n/N]` inside `(k/2, k]`. -/
theorem exc_no_window {n k N p : ℕ} (he : (n, k) ∈ Exc) (hp : p.Prime) (hp2 : k < 2 * p)
    (hpk : p ≤ k) (hNp : N * p ≤ n) (hlow : n + p < N * p + k) : False := by
  have hd := dvd_choose_of_window hp hp2 hpk hNp hlow
  have hle := Nat.minFac_le_of_dvd hp.two_le hd
  have h3 : (n.choose k).minFac > max (n / k) k := he.2.2
  have := le_max_right (n / k) k
  omega

end Erdos1093

#print axioms Erdos1093.dvd_choose_of_window
#print axioms Erdos1093.exc_no_window
