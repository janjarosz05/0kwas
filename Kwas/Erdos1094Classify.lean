import Kwas.Erdos1093

/-! Erdős Problem 1094: Classify (continues namespace Erdos1093). -/

namespace Erdos1093
/-! ## Kernel-checked classification of the exceptions of Erdős problem 1094 for small `k` -/

/-- Boolean digit test with fuel `f` (enough fuel = number of base-`p` digits of `k`). -/
def passesB (p : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, n, k => if k = 0 then true else decide (k % p ≤ n % p) && passesB p f (n / p) (k / p)

theorem passesB_of_passes {p : ℕ} (hp : 2 ≤ p) : ∀ (f n k : ℕ), passes p n k → passesB p f n k = true := by
  intro f
  induction f with
  | zero => intro n k _; rfl
  | succ f ih =>
    intro n k h
    unfold passesB
    by_cases hk : k = 0
    · simp [hk]
    · rw [passes_step hp n hk] at h
      simp [hk, h.1, ih _ _ h.2]

/-- some prime of the list, at most `max (n / k) k`, fails the digit test, hence divides `C(n, k)` -/
def killB (ps : List ℕ) (n k : ℕ) : Bool :=
  ps.any fun p => decide (p ≤ max (n / k) k) && !passesB p 8 n k

theorem not_exc_of_killB {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) {n k : ℕ} (h : killB ps n k = true) :
    (n, k) ∉ Exc := by
  rintro ⟨-, -, hmin⟩
  simp only [killB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨p, hp, hle, hfalse⟩ := h
  have hpr := hps p hp
  have hnd : ¬ p ∣ n.choose k := by
    intro hd
    have := Nat.minFac_le_of_dvd hpr.two_le hd
    omega
  have := passesB_of_passes hpr.two_le 8 n k ((not_dvd_choose_iff_passes hpr k n).1 hnd)
  rw [this] at hfalse
  exact absurd hfalse (by decide)

/-- all divisors of `∏ p^e` over a list of prime powers -/
def divs : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: t => (List.range (e + 1)).flatMap fun j => (divs t).map fun d => p ^ j * d

def prodPP : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: t => p ^ e * prodPP t

theorem mem_divs : ∀ (l : List (ℕ × ℕ)), (∀ x ∈ l, x.1.Prime) → ∀ m : ℕ, m ∣ prodPP l → m ∈ divs l
  | [], _, m, h => by
    simp only [prodPP, Nat.dvd_one] at h
    simp [divs, h]
  | (p, e) :: t, hl, m, h => by
    simp only [prodPP] at h
    obtain ⟨d1, d2, h1, h2, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
    have hp : p.Prime := hl (p, e) (by simp)
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).1 h1
    simp only [divs, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨j, by omega, d2, mem_divs t (fun x hx => hl x (by simp [hx])) d2 h2, rfl⟩

/-- the finite check for one `k`: every candidate `n = m + i` (`m` a divisor that is a multiple of `k`, `i < k`)
is too small, or known, or killed by a prime of the list -/
def chk (ps : List ℕ) (l : List (ℕ × ℕ)) (k : ℕ) (known : List ℕ) : Bool :=
  (divs l).all fun m => (List.range k).all fun i =>
    (m % k != 0) || decide (m + i < 2 * k) || known.contains (m + i) || killB ps (m + i) k

theorem mem_known_of_chk {ps : List ℕ} {l : List (ℕ × ℕ)} {k : ℕ} {known : List ℕ}
    (hps : ∀ p ∈ ps, p.Prime) (hl : ∀ x ∈ l, x.1.Prime)
    (hL : ∀ b ∈ Finset.Icc 1 k, b ∣ prodPP l) (h : chk ps l k known = true)
    {n : ℕ} (he : (n, k) ∈ Exc) : n ∈ known := by
  have hd := exc_multiple_dvd_lcm he
  have hk : 0 < k := he.1
  have h2k : 2 * k ≤ n := he.2.1
  have hd' : k * (n / k) ∣ prodPP l := dvd_trans hd (Finset.lcm_dvd (fun b hb => hL b hb))
  have hmem := mem_divs l hl _ hd'
  have hi : n % k < k := Nat.mod_lt _ hk
  have hn : k * (n / k) + n % k = n := Nat.div_add_mod n k
  simp only [chk, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq,
    List.contains_iff_mem] at h
  have := h _ hmem _ hi
  rw [hn] at this
  rcases this with ((h1 | h1) | h1) | h1
  · exact absurd (Nat.mul_mod_right k (n / k)) h1
  · omega
  · exact h1
  · exact absurd he (not_exc_of_killB hps h1)

def ps : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]

theorem ps_prime : ∀ p ∈ ps, p.Prime := by decide +kernel

theorem exc_k1 {n : ℕ} (he : (n, 1) ∈ Exc) : n ∈ ([] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := []) ps_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) he

theorem exc_k2 {n : ℕ} (he : (n, 2) ∈ Exc) : n ∈ ([] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(2, 1)]) ps_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) he

theorem exc_k3 {n : ℕ} (he : (n, 3) ∈ Exc) : n ∈ ([7] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(2, 1), (3, 1)]) ps_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) he

theorem exc_k4 {n : ℕ} (he : (n, 4) ∈ Exc) : n ∈ ([13, 14] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(2, 2), (3, 1)]) ps_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) he

theorem exc_k5 {n : ℕ} (he : (n, 5) ∈ Exc) : n ∈ ([23] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(2, 2), (3, 1), (5, 1)]) ps_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) he

theorem exc_k6 {n : ℕ} (he : (n, 6) ∈ Exc) : n ∈ ([62] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(2, 2), (3, 1), (5, 1)]) ps_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) he

theorem exc_k7 {n : ℕ} (he : (n, 7) ∈ Exc) : n ∈ ([] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(2, 2), (3, 1), (5, 1), (7, 1)]) ps_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) he

theorem exc_k8 {n : ℕ} (he : (n, 8) ∈ Exc) : n ∈ ([44] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(2, 3), (3, 1), (5, 1), (7, 1)]) ps_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) he

theorem exc_k9 {n : ℕ} (he : (n, 9) ∈ Exc) : n ∈ ([] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(2, 3), (3, 2), (5, 1), (7, 1)]) ps_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) he

theorem exc_k10 {n : ℕ} (he : (n, 10) ∈ Exc) : n ∈ ([46, 47, 74, 94, 95] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(2, 3), (3, 2), (5, 1), (7, 1)]) ps_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) he

theorem exc_k11 {n : ℕ} (he : (n, 11) ∈ Exc) : n ∈ ([47] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1)]) ps_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) he

theorem exc_k12 {n : ℕ} (he : (n, 12) ∈ Exc) : n ∈ ([] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1)]) ps_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) he

theorem exc_k13 {n : ℕ} (he : (n, 13) ∈ Exc) : n ∈ ([] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1)]) ps_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) he

theorem exc_k14 {n : ℕ} (he : (n, 14) ∈ Exc) : n ∈ ([] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1)]) ps_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) he

theorem exc_k15 {n : ℕ} (he : (n, 15) ∈ Exc) : n ∈ ([] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1)]) ps_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) he

theorem exc_k16 {n : ℕ} (he : (n, 16) ∈ Exc) : n ∈ ([241] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1)]) ps_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) he

theorem exc_k17 {n : ℕ} (he : (n, 17) ∈ Exc) : n ∈ ([] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)]) ps_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) he

theorem exc_k18 {n : ℕ} (he : (n, 18) ∈ Exc) : n ∈ ([] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)]) ps_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) he

theorem exc_k19 {n : ℕ} (he : (n, 19) ∈ Exc) : n ∈ ([] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]) ps_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) he

theorem exc_k20 {n : ℕ} (he : (n, 20) ∈ Exc) : n ∈ ([] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]) ps_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) he

theorem exc_k21 {n : ℕ} (he : (n, 21) ∈ Exc) : n ∈ ([] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]) ps_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) he

theorem exc_k22 {n : ℕ} (he : (n, 22) ∈ Exc) : n ∈ ([] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]) ps_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) he

theorem exc_k23 {n : ℕ} (he : (n, 23) ∈ Exc) : n ∈ ([] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)]) ps_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) he

theorem exc_k24 {n : ℕ} (he : (n, 24) ∈ Exc) : n ∈ ([] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)]) ps_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) he

theorem exc_k25 {n : ℕ} (he : (n, 25) ∈ Exc) : n ∈ ([] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)]) ps_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) he

theorem exc_k26 {n : ℕ} (he : (n, 26) ∈ Exc) : n ∈ ([] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)]) ps_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) he

theorem exc_k27 {n : ℕ} (he : (n, 27) ∈ Exc) : n ∈ ([] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(2, 4), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)]) ps_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) he

theorem exc_k28 {n : ℕ} (he : (n, 28) ∈ Exc) : n ∈ ([284] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(2, 4), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)]) ps_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) he

theorem exc_k29 {n : ℕ} (he : (n, 29) ∈ Exc) : n ∈ ([] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(2, 4), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1)]) ps_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) he

theorem exc_k30 {n : ℕ} (he : (n, 30) ∈ Exc) : n ∈ ([] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(2, 4), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1)]) ps_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) he

/-- The 14 exceptions of Erdős–Lacampagne–Selfridge. -/
def known14 : Finset (ℕ × ℕ) := {(7, 3), (13, 4), (14, 4), (23, 5), (62, 6), (44, 8), (46, 10), (47, 10), (74, 10), (94, 10), (95, 10), (47, 11), (241, 16), (284, 28)}

/-- **Classification for `k ≤ 30`.** Every exception `(n, k)` of Erdős problem 1094 with `k ≤ 30`
(and any `n`) is one of the 14 known exceptions. -/
theorem exc_classification {n k : ℕ} (he : (n, k) ∈ Exc) (hk : k ≤ 30) : (n, k) ∈ known14 := by
  have hk0 : 0 < k := he.1
  interval_cases k
  · exact absurd (exc_k1 he) (by simp)
  · exact absurd (exc_k2 he) (by simp)
  · obtain rfl : n = 7 := by simpa using exc_k3 he
    decide
  · have h := exc_k4 he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide
  · obtain rfl : n = 23 := by simpa using exc_k5 he
    decide
  · obtain rfl : n = 62 := by simpa using exc_k6 he
    decide
  · exact absurd (exc_k7 he) (by simp)
  · obtain rfl : n = 44 := by simpa using exc_k8 he
    decide
  · exact absurd (exc_k9 he) (by simp)
  · have h := exc_k10 he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
  · obtain rfl : n = 47 := by simpa using exc_k11 he
    decide
  · exact absurd (exc_k12 he) (by simp)
  · exact absurd (exc_k13 he) (by simp)
  · exact absurd (exc_k14 he) (by simp)
  · exact absurd (exc_k15 he) (by simp)
  · obtain rfl : n = 241 := by simpa using exc_k16 he
    decide
  · exact absurd (exc_k17 he) (by simp)
  · exact absurd (exc_k18 he) (by simp)
  · exact absurd (exc_k19 he) (by simp)
  · exact absurd (exc_k20 he) (by simp)
  · exact absurd (exc_k21 he) (by simp)
  · exact absurd (exc_k22 he) (by simp)
  · exact absurd (exc_k23 he) (by simp)
  · exact absurd (exc_k24 he) (by simp)
  · exact absurd (exc_k25 he) (by simp)
  · exact absurd (exc_k26 he) (by simp)
  · exact absurd (exc_k27 he) (by simp)
  · obtain rfl : n = 284 := by simpa using exc_k28 he
    decide
  · exact absurd (exc_k29 he) (by simp)
  · exact absurd (exc_k30 he) (by simp)

/-! ## The 14 known pairs are exceptions (kernel computation of the binomial coefficients) -/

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

theorem known14_subset {x : ℕ × ℕ} (hx : x ∈ known14) : x ∈ Exc := by
  simp only [known14, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exc_7_3
  · exact exc_13_4
  · exact exc_14_4
  · exact exc_23_5
  · exact exc_62_6
  · exact exc_44_8
  · exact exc_46_10
  · exact exc_47_10
  · exact exc_74_10
  · exact exc_94_10
  · exact exc_95_10
  · exact exc_47_11
  · exact exc_241_16
  · exact exc_284_28

/-- **Exact classification for `k ≤ 30`**: for every `n`, `(n, k)` is an exception iff it is one of the 14. -/
theorem exc_iff_of_le_30 {n k : ℕ} (hk : k ≤ 30) : (n, k) ∈ Exc ↔ (n, k) ∈ known14 :=
  ⟨fun he => exc_classification he hk, known14_subset⟩

theorem lcm_pos' (k : ℕ) : 0 < (Finset.Icc 1 k).lcm id := by
  apply Nat.pos_of_ne_zero
  rw [Ne, Finset.lcm_eq_zero_iff]
  simp

/-- **Reduction.** The Formal Conjectures statement of Erdős problem 1094 (`Exc` is finite) holds
iff the exceptions have bounded `k`. -/
theorem exc_finite_iff_bounded : Exc.Finite ↔ ∃ K : ℕ, ∀ n k : ℕ, (n, k) ∈ Exc → k ≤ K := by
  constructor
  · intro h
    obtain ⟨K, hK⟩ := (h.image Prod.snd).bddAbove
    exact ⟨K, fun n k he => hK ⟨(n, k), he, rfl⟩⟩
  · rintro ⟨K, hK⟩
    refine Set.Finite.subset
      (Finset.finite_toSet (Finset.range ((Finset.Icc 1 K).lcm id + K) ×ˢ Finset.range (K + 1))) ?_
    rintro ⟨n, k⟩ he
    have hk := hK n k he
    have hn := exc_lt_lcm_add he
    have hdvd : (Finset.Icc 1 k).lcm id ∣ (Finset.Icc 1 K).lcm id :=
      Finset.lcm_dvd fun b hb => Finset.dvd_lcm (f := id)
        (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hb).1, le_trans (Finset.mem_Icc.1 hb).2 hk⟩)
    have hle := Nat.le_of_dvd (lcm_pos' K) hdvd
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    constructor <;> omega

/-- Any further exception has `k ≥ 31`. -/
theorem new_exception_large_k {n k : ℕ} (he : (n, k) ∈ Exc) (hnew : (n, k) ∉ known14) : 31 ≤ k := by
  by_contra h
  exact hnew (exc_classification he (by omega))

end Erdos1093

#print axioms Erdos1093.exc_classification
#print axioms Erdos1093.exc_iff_of_le_30
#print axioms Erdos1093.exc_finite_iff_bounded
#print axioms Erdos1093.new_exception_large_k
