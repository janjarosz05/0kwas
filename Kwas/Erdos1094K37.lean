import Kwas.Erdos1094Split

/-! Erdős Problem 1094: no exception with `k = 37` (kernel check in 32 parts, elaborated one at a time to bound memory). -/

namespace Erdos1093

set_option Elab.async false

theorem part37_0_0_0_0_0 : chkM ps 1 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_0_0_0_0_1 : chkM ps 19 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_0_0_0_1_0 : chkM ps 23 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_0_0_0_1_1 : chkM ps 437 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_0_0_1_0_0 : chkM ps 29 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_0_0_1_0_1 : chkM ps 551 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_0_0_1_1_0 : chkM ps 667 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_0_0_1_1_1 : chkM ps 12673 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_0_1_0_0_0 : chkM ps 31 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_0_1_0_0_1 : chkM ps 589 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_0_1_0_1_0 : chkM ps 713 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_0_1_0_1_1 : chkM ps 13547 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_0_1_1_0_0 : chkM ps 899 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_0_1_1_0_1 : chkM ps 17081 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_0_1_1_1_0 : chkM ps 20677 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_0_1_1_1_1 : chkM ps 392863 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_1_0_0_0_0 : chkM ps 37 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_1_0_0_0_1 : chkM ps 703 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_1_0_0_1_0 : chkM ps 851 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_1_0_0_1_1 : chkM ps 16169 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_1_0_1_0_0 : chkM ps 1073 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_1_0_1_0_1 : chkM ps 20387 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_1_0_1_1_0 : chkM ps 24679 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_1_0_1_1_1 : chkM ps 468901 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_1_1_0_0_0 : chkM ps 1147 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_1_1_0_0_1 : chkM ps 21793 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_1_1_0_1_0 : chkM ps 26381 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_1_1_0_1_1 : chkM ps 501239 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_1_1_1_0_0 : chkM ps 33263 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_1_1_1_0_1 : chkM ps 631997 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_1_1_1_1_0 : chkM ps 765049 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem part37_1_1_1_1_1 : chkM ps 14535931 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by decide +kernel

theorem chk37 : chk ps [(37, 1), (31, 1), (29, 1), (23, 1), (19, 1), (2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)] 37 [] = true := by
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
      · rw [chkM_cons, List.all_eq_true]
        intro j3 hj3
        rw [List.mem_range] at hj3
        interval_cases j3
        · rw [chkM_cons, List.all_eq_true]
          intro j4 hj4
          rw [List.mem_range] at hj4
          interval_cases j4
          · exact part37_0_0_0_0_0
          · exact part37_0_0_0_0_1
        · rw [chkM_cons, List.all_eq_true]
          intro j4 hj4
          rw [List.mem_range] at hj4
          interval_cases j4
          · exact part37_0_0_0_1_0
          · exact part37_0_0_0_1_1
      · rw [chkM_cons, List.all_eq_true]
        intro j3 hj3
        rw [List.mem_range] at hj3
        interval_cases j3
        · rw [chkM_cons, List.all_eq_true]
          intro j4 hj4
          rw [List.mem_range] at hj4
          interval_cases j4
          · exact part37_0_0_1_0_0
          · exact part37_0_0_1_0_1
        · rw [chkM_cons, List.all_eq_true]
          intro j4 hj4
          rw [List.mem_range] at hj4
          interval_cases j4
          · exact part37_0_0_1_1_0
          · exact part37_0_0_1_1_1
    · rw [chkM_cons, List.all_eq_true]
      intro j2 hj2
      rw [List.mem_range] at hj2
      interval_cases j2
      · rw [chkM_cons, List.all_eq_true]
        intro j3 hj3
        rw [List.mem_range] at hj3
        interval_cases j3
        · rw [chkM_cons, List.all_eq_true]
          intro j4 hj4
          rw [List.mem_range] at hj4
          interval_cases j4
          · exact part37_0_1_0_0_0
          · exact part37_0_1_0_0_1
        · rw [chkM_cons, List.all_eq_true]
          intro j4 hj4
          rw [List.mem_range] at hj4
          interval_cases j4
          · exact part37_0_1_0_1_0
          · exact part37_0_1_0_1_1
      · rw [chkM_cons, List.all_eq_true]
        intro j3 hj3
        rw [List.mem_range] at hj3
        interval_cases j3
        · rw [chkM_cons, List.all_eq_true]
          intro j4 hj4
          rw [List.mem_range] at hj4
          interval_cases j4
          · exact part37_0_1_1_0_0
          · exact part37_0_1_1_0_1
        · rw [chkM_cons, List.all_eq_true]
          intro j4 hj4
          rw [List.mem_range] at hj4
          interval_cases j4
          · exact part37_0_1_1_1_0
          · exact part37_0_1_1_1_1
  · rw [chkM_cons, List.all_eq_true]
    intro j1 hj1
    rw [List.mem_range] at hj1
    interval_cases j1
    · rw [chkM_cons, List.all_eq_true]
      intro j2 hj2
      rw [List.mem_range] at hj2
      interval_cases j2
      · rw [chkM_cons, List.all_eq_true]
        intro j3 hj3
        rw [List.mem_range] at hj3
        interval_cases j3
        · rw [chkM_cons, List.all_eq_true]
          intro j4 hj4
          rw [List.mem_range] at hj4
          interval_cases j4
          · exact part37_1_0_0_0_0
          · exact part37_1_0_0_0_1
        · rw [chkM_cons, List.all_eq_true]
          intro j4 hj4
          rw [List.mem_range] at hj4
          interval_cases j4
          · exact part37_1_0_0_1_0
          · exact part37_1_0_0_1_1
      · rw [chkM_cons, List.all_eq_true]
        intro j3 hj3
        rw [List.mem_range] at hj3
        interval_cases j3
        · rw [chkM_cons, List.all_eq_true]
          intro j4 hj4
          rw [List.mem_range] at hj4
          interval_cases j4
          · exact part37_1_0_1_0_0
          · exact part37_1_0_1_0_1
        · rw [chkM_cons, List.all_eq_true]
          intro j4 hj4
          rw [List.mem_range] at hj4
          interval_cases j4
          · exact part37_1_0_1_1_0
          · exact part37_1_0_1_1_1
    · rw [chkM_cons, List.all_eq_true]
      intro j2 hj2
      rw [List.mem_range] at hj2
      interval_cases j2
      · rw [chkM_cons, List.all_eq_true]
        intro j3 hj3
        rw [List.mem_range] at hj3
        interval_cases j3
        · rw [chkM_cons, List.all_eq_true]
          intro j4 hj4
          rw [List.mem_range] at hj4
          interval_cases j4
          · exact part37_1_1_0_0_0
          · exact part37_1_1_0_0_1
        · rw [chkM_cons, List.all_eq_true]
          intro j4 hj4
          rw [List.mem_range] at hj4
          interval_cases j4
          · exact part37_1_1_0_1_0
          · exact part37_1_1_0_1_1
      · rw [chkM_cons, List.all_eq_true]
        intro j3 hj3
        rw [List.mem_range] at hj3
        interval_cases j3
        · rw [chkM_cons, List.all_eq_true]
          intro j4 hj4
          rw [List.mem_range] at hj4
          interval_cases j4
          · exact part37_1_1_1_0_0
          · exact part37_1_1_1_0_1
        · rw [chkM_cons, List.all_eq_true]
          intro j4 hj4
          rw [List.mem_range] at hj4
          interval_cases j4
          · exact part37_1_1_1_1_0
          · exact part37_1_1_1_1_1

theorem exc_k37 {n : ℕ} (he : (n, 37) ∈ Exc) : n ∈ ([] : List ℕ) :=
  mem_known_of_chk (ps := ps) (l := [(37, 1), (31, 1), (29, 1), (23, 1), (19, 1), (2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)]) ps_prime (by decide +kernel) (by decide +kernel) chk37 he

end Erdos1093
