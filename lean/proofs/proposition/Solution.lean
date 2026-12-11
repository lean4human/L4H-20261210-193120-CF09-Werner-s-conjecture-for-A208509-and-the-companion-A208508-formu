import Target

open Polynomial

private theorem stage_coefficients (s k : ℕ) :
    (a208509Pair s).2.coeff k = (s.choose (2*k+1) : ℤ) + ((s+1).choose (2*k+1) : ℤ) ∧
    (a208509Pair s).1.coeff k = (s.choose (2*k) : ℤ) + ((s+1).choose (2*k) : ℤ) -
      (if k = 0 then 1 else 0) := by
  induction s generalizing k with
  | zero =>
    cases k with
    | zero => norm_num [a208509Pair]
    | succ k =>
      simp [a208509Pair, Nat.choose_eq_zero_of_lt (show 0 < 2 * (k+1) by omega),
        Nat.choose_eq_zero_of_lt (show 0 < 2 * (k+1) + 1 by omega),
        Nat.choose_eq_zero_of_lt (show 1 < 2 * (k+1) by omega),
        Nat.choose_eq_zero_of_lt (show 1 < 2 * (k+1) + 1 by omega), coeff_one]
  | succ s ih =>
    have hpascal (a t : ℕ) :
        ((a+1).choose (t+1) : ℤ) = (a.choose t : ℤ) + (a.choose (t+1) : ℤ) := by
      exact_mod_cast Nat.choose_succ_succ' a t
    constructor
    · change ((a208509Pair s).1 + (a208509Pair s).2 + 1).coeff k = _
      rw [coeff_add, coeff_add, (ih k).1, (ih k).2, coeff_one]
      rw [hpascal (s+1) (2*k), hpascal s (2*k)]
      ring
    · cases k with
      | zero =>
        change ((a208509Pair s).1 + X * (a208509Pair s).2).coeff 0 = _
        rw [coeff_add, coeff_X_mul_zero, (ih 0).2]
        simp
      | succ k =>
        change ((a208509Pair s).1 + X * (a208509Pair s).2).coeff (k+1) = _
        rw [coeff_add, coeff_X_mul, (ih (k+1)).2, (ih k).1]
        simp only [Nat.succ_ne_zero, ite_false, sub_zero]
        have he : 2*(k+1) = (2*k+1)+1 := by omega
        simp only [he]
        change _ = ((s+1).choose ((2*k+1)+1) : ℤ) + ((s+1+1).choose ((2*k+1)+1) : ℤ)
        rw [hpascal (s+1) (2*k+1), hpascal s (2*k+1)]
        ring

private theorem coefficient_formulas (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    (a208509V n).coeff k = ((n - 1).choose (2 * k + 1) : ℤ) + (n.choose (2 * k + 1) : ℤ) ∧
    (a208509U n).coeff k = ((n - 1).choose (2 * k) : ℤ) + (n.choose (2 * k) : ℤ) -
      (if k = 0 then 1 else 0) := by
  simpa only [a208509V, a208509U, Nat.sub_add_cancel hn] using stage_coefficients (n-1) k

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨coefficient_formulas, ?_⟩
  intro n hn
  constructor
  · apply degree_eq_of_le_of_coeff_ne_zero
    · apply (degree_le_iff_coeff_zero _ _).2
      intro k hk
      have hk' : (n-1)/2 < k := by exact_mod_cast hk
      rw [(coefficient_formulas n hn k).1,
        Nat.choose_eq_zero_of_lt (show n-1 < 2*k+1 by omega),
        Nat.choose_eq_zero_of_lt (show n < 2*k+1 by omega)]
      simp
    · rw [(coefficient_formulas n hn ((n-1)/2)).1]
      have hpos : 0 < n.choose (2*((n-1)/2)+1) := Nat.choose_pos (by omega)
      have hnon : (0 : ℤ) ≤ ↑((n-1).choose (2*((n-1)/2)+1)) := by positivity
      exact (add_pos_of_nonneg_of_pos hnon (by exact_mod_cast hpos)).ne'
  · apply degree_eq_of_le_of_coeff_ne_zero
    · apply (degree_le_iff_coeff_zero _ _).2
      intro k hk
      have hk' : n/2 < k := by exact_mod_cast hk
      rw [(coefficient_formulas n hn k).2,
        Nat.choose_eq_zero_of_lt (show n-1 < 2*k by omega),
        Nat.choose_eq_zero_of_lt (show n < 2*k by omega)]
      simp [show k ≠ 0 by omega]
    · rw [(coefficient_formulas n hn (n/2)).2]
      by_cases hz : n/2 = 0
      · simp [hz]
      · simp only [hz, ite_false, sub_zero]
        have hpos : 0 < n.choose (2*(n/2)) := Nat.choose_pos (by omega)
        have hnon : (0 : ℤ) ≤ ↑((n-1).choose (2*(n/2))) := by positivity
        exact (add_pos_of_nonneg_of_pos hnon (by exact_mod_cast hpos)).ne'
