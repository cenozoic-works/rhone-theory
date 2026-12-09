module

public import Rhone.Diffusion.MullerRatchet.AudiffrenPardouxTruncated
public import Rhone.Diffusion.MullerRatchet.AudiffrenPardouxInfiniteSimplex
public import Rhone.Diffusion.MullerRatchet.AudiffrenPardouxInfiniteLaw

@[expose] public section

namespace Rhone.Palomar.AudiffrenPardouxInfiniteRatchet

open MeasureTheory Rhone.Diffusion Rhone.Diffusion.AudiffrenPardouxInfiniteLaw
open scoped NNReal ENNReal

/-- Source: audiffren_pardoux2013, Theorems 1 and 2, pp. 2–3 (arXiv:1303.2037v1). -/
theorem exists_apInfiniteSimplex_theorem1_and_theorem2 {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) :
    ∃ P : (ℕ → ℝ) → Measure C(ℝ≥0, ℕ → ℝ), ∃ T : ℝ≥0, ∃ p : ℝ,
      0 < T ∧ 0 < p ∧ p < 1 ∧
      IsAPMarkovFamily α lam P ∧
      ∀ x0 ∈ infiniteSimplex, FiniteSecondLoad x0 →
        IsAPInfiniteSimplexLaw α lam x0 (P x0) ∧
        (∀ n : ℕ,
          P x0 {w | ((((n : ℝ≥0) * T : ℝ≥0) : ℝ≥0∞) < apInfClickTime w)} ≤
            ENNReal.ofReal ((1 - p) ^ n)) ∧
        (∀ᵐ w ∂P x0, apInfClickTime w < ⊤) ∧
        (∀ᵐ w ∂P x0, ∃ τ : ℝ≥0, ∀ t : ℝ≥0, τ ≤ t → w t 0 = 0) ∧
        (∀ η : ℝ, 0 < η → η < -Real.log (1 - p) / (T : ℝ) →
          ∫⁻ w, ENNReal.ofReal (Real.exp (η * (apInfClickTime w).toReal)) ∂P x0 ≤
            ENNReal.ofReal (Real.exp (η * (T : ℝ)) /
              (1 - Real.exp (η * (T : ℝ)) * (1 - p)))) := by
  obtain ⟨T, p, hT, hp0, hp1, hFam, hRest⟩ :=
    audiffren_pardoux_infinite_simplex_theorem1_and_theorem2 hα hlam
  exact ⟨apInfLaw α lam, T, p, hT, hp0, hp1, hFam, hRest⟩

end Rhone.Palomar.AudiffrenPardouxInfiniteRatchet
