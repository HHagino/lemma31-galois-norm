import Mathlib.Probability.Distributions.Beta

open MeasureTheory

namespace DirichletExact

/-! The first exact certificate for the Dirichlet/Beta prototype.

    This is a theorem, not a floating-point approximation: the normalized
    Beta density has total mass exactly one for positive parameters.
-/

theorem beta_density_error_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫⁻ x : ℝ, betaPDF α β x = 1 := by
  exact lintegral_betaPDF_eq_one hα hβ

theorem beta_period_gamma_identity {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    beta α β = (betaIntegral α β).re := by
  exact beta_eq_betaIntegralReal α β hα hβ

end DirichletExact
