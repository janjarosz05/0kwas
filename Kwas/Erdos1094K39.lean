import Kwas.Erdos1094Split

/-! Erdős Problem 1094: no exception with `k = 39` (kernel check in 8 parts). -/

namespace Erdos1093

theorem part39_0_0_0 : chkM ps 1 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)] 39 [] = true := by decide +kernel

theorem part39_0_0_1 : chkM ps 29 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)] 39 [] = true := by decide +kernel

theorem part39_0_1_0 : chkM ps 31 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)] 39 [] = true := by decide +kernel

theorem part39_0_1_1 : chkM ps 899 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)] 39 [] = true := by decide +kernel

theorem part39_1_0_0 : chkM ps 37 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)] 39 [] = true := by decide +kernel

theorem part39_1_0_1 : chkM ps 1073 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)] 39 [] = true := by decide +kernel

theorem part39_1_1_0 : chkM ps 1147 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)] 39 [] = true := by decide +kernel

theorem part39_1_1_1 : chkM ps 33263 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)] 39 [] = true := by decide +kernel

theorem chk39 : chk ps [(37, 1), (31, 1), (29, 1), (2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)] 39 [] = true := by
  rw [← chkM_one]
  rw [chkM_cons, List.all_eq_true]
  intro j0 hj0
  rw [List.mem_range] at hj0
  interval_cases j0
  · rw [chkM_cons, List.all_eq_true]
    intro j1 hj1
    rw [List.mem_range] at hj1
    interval_cases j1
    · rw [chkM_cons, List.all_eq_true]
      intro j2 hj2
      rw [List.mem_range] at hj2
      interval_cases j2
      · exact part39_0_0_0
      · exact part39_0_0_1
    · rw [chkM_cons, List.all_eq_true]
      intro j2 hj2
      rw [List.mem_range] at hj2
      interval_cases j2
      · exact part39_0_1_0
      · exact part39_0_1_1
  · rw [chkM_cons, List.all_eq_true]
    intro j1 hj1
    rw [List.mem_range] at hj1
    interval_cases j1
    · rw [chkM_cons, List.all_eq_true]
      intro j2 hj2
      rw [List.mem_range] at hj2
      interval_cases j2
      · exact part39_1_0_0
      · exact part39_1_0_1
    · rw [chkM_cons, List.all_eq_true]
      intro j2 hj2
      rw [List.mem_range] at hj2
      interval_cases j2
      · exact part39_1_1_0
      · exact part39_1_1_1

theorem exc_k39 {n : ℕ} (he : (n, 39) ∈ Exc) : n ∈ ([] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(37, 1), (31, 1), (29, 1), (2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)]) ps_prime (by decide +kernel) (by decide +kernel) chk39 he

end Erdos1093
