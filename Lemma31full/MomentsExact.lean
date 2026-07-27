import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace DirichletExact

/-! A small algebraic layer for Dirichlet moment recurrences.

    The integral is deliberately absent here.  Once the analytic moment formula
    is supplied, these identities are the exact coefficient-side certificate.
-/

def rising (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (a + n) * rising a n

theorem rising_succ (a : ℝ) (n : ℕ) :
    rising a (n + 1) = (a + n) * rising a n := by
  rfl

theorem rising_pos {a : ℝ} (ha : 0 < a) : ∀ n : ℕ, 0 < rising a n
  | 0 => by simp [rising]
  | n + 1 => by
      rw [rising_succ]
      positivity

theorem moment_coeff_succ {α A : ℝ} (hα : 0 < α) (hA : 0 < A) (n : ℕ) :
    rising α (n + 1) / rising A (n + 1) =
      ((α + n) / (A + n)) * (rising α n / rising A n) := by
  rw [rising_succ, rising_succ]
  have hA_n : A + n ≠ 0 := by positivity
  have hR : rising A n ≠ 0 := ne_of_gt (rising_pos hA n)
  field_simp [hA_n, hR]
  ring

end DirichletExact
