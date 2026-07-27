import Lemma31full.MomentsExact

namespace DirichletExact

/-! Coefficient layer for the Appell F₁ series.

    The analytic sum and its convergence are intentionally absent.  This file
    isolates the exact adjacent-coefficient identity needed before proving the
    Horn PDE by reindexing.
-/

def appellCoeff (ρ u v c : ℝ) (m n : ℕ) : ℝ :=
  (rising ρ (m + n) * rising u m * rising v n) /
    (rising c (m + n) * (m.factorial : ℝ) * (n.factorial : ℝ))

theorem appellCoeff_succ_left {ρ u v c : ℝ} (hc : 0 < c) (m n : ℕ) :
    appellCoeff ρ u v c (m + 1) n =
      ((ρ + (m + n)) * (u + m)) /
        ((c + (m + n)) * (m + 1)) * appellCoeff ρ u v c m n := by
  unfold appellCoeff
  have hcmn : c + (m + n) ≠ 0 := by positivity
  have hrc : rising c (m + n) ≠ 0 := ne_of_gt (rising_pos hc (m + n))
  have hfac : (m.factorial : ℝ) ≠ 0 := by positivity
  have hfac_succ : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
  rw [show m + 1 + n = (m + n) + 1 by omega, rising_succ,
    rising_succ, Nat.factorial_succ]
  norm_num at *
  field_simp [hcmn, hrc, hfac, hfac_succ]
  ring

theorem appellCoeff_succ_right {ρ u v c : ℝ} (hc : 0 < c) (m n : ℕ) :
    appellCoeff ρ u v c m (n + 1) =
      ((ρ + (m + n)) * (v + n)) /
        ((c + (m + n)) * (n + 1)) * appellCoeff ρ u v c m n := by
  unfold appellCoeff
  have hcmn : c + (m + n) ≠ 0 := by positivity
  have hrc : rising c (m + n) ≠ 0 := ne_of_gt (rising_pos hc (m + n))
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hfac_succ : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
  rw [show m + (n + 1) = (m + n) + 1 by omega, rising_succ,
    rising_succ, Nat.factorial_succ]
  norm_num at *
  field_simp [hcmn, hrc, hfac, hfac_succ]
  ring

end DirichletExact
