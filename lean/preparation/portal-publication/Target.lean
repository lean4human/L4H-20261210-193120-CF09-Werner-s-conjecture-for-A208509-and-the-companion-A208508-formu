import Mathlib

open Polynomial

-- Source (note.tex, eq. (pair)): polynomials in ℤ[x] with u_1 = v_1 = 1 and
-- u_{n+1} = u_n + x v_n, v_{n+1} = u_n + v_n + 1.
-- `a208509Pair s` is the pair (u_{s+1}, v_{s+1}) (stage s corresponds to n = s+1).
noncomputable def a208509Pair : ℕ → Polynomial ℤ × Polynomial ℤ
  | 0 => (1, 1)
  | s + 1 => ((a208509Pair s).1 + X * (a208509Pair s).2,
              (a208509Pair s).1 + (a208509Pair s).2 + 1)

-- u_n for n ≥ 1 (source index)
noncomputable def a208509U (n : ℕ) : Polynomial ℤ := (a208509Pair (n - 1)).1

-- v_n for n ≥ 1 (source index)
noncomputable def a208509V (n : ℕ) : Polynomial ℤ := (a208509Pair (n - 1)).2

def wishpool_target_prop : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∀ k : ℕ,
      (a208509V n).coeff k = ((n - 1).choose (2 * k + 1) : ℤ) + (n.choose (2 * k + 1) : ℤ) ∧
      (a208509U n).coeff k =
        ((n - 1).choose (2 * k) : ℤ) + (n.choose (2 * k) : ℤ) - (if k = 0 then 1 else 0)) ∧
  (∀ n : ℕ, 1 ≤ n →
      (a208509V n).degree = (((n - 1) / 2 : ℕ) : WithBot ℕ) ∧
      (a208509U n).degree = ((n / 2 : ℕ) : WithBot ℕ))
