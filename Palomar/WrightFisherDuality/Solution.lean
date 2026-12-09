module

public import Rhone.Coalescent.DiffusionBlockProcessDuality

@[expose] public section

namespace Rhone.Palomar.WrightFisherDuality

open MeasureTheory Rhone.Diffusion Rhone.Coalescent Rhone.Probability
open scoped NNReal

theorem existsUnique_wfLaw_moment_duality {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃! P : Measure C(ℝ≥0, ℝ), IsWrightFisherDiffusionLaw x P ∧
      ∀ (n : ℕ) (k : Fin (n + 1)) (t : ℝ≥0),
        ∫ w, w t ^ (k : ℕ) ∂P =
          ∑ j, NormedSpace.exp ((t : ℝ) • blockQ n) k j * x ^ (j : ℕ) :=
  Rhone.Coalescent.existsUnique_wfLaw_moment_duality hx

theorem wfLaw_unique {x : ℝ} {P Q : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDiffusionLaw x P) (hQ : IsWrightFisherDiffusionLaw x Q) : P = Q :=
  hP.unique hQ

theorem wfHistMoment_eq_integral {x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDiffusionLaw x P) (S : Finset ℝ≥0) (e : ℝ≥0 → ℕ) (k : ℕ) (u : ℝ≥0) :
    wfHistMoment P S e k u = ∫ w, w u ^ k * ∏ r ∈ S, w r ^ e r ∂P := by
  unfold wfHistMoment
  rw [Real.toNNReal_coe]
  refine integral_congr_ae ?_
  filter_upwards [hP.mem] with w hw
  have hc : ∀ y : ℝ≥0, clampUnit (w y) = w y := fun y => clampUnit_of_mem (hw y)
  simp only [hc]

theorem wfLaw_moment_duality_markov {x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDiffusionLaw x P) (S : Finset ℝ≥0) (e : ℝ≥0 → ℕ) {s t : ℝ≥0}
    (hS : ∀ r ∈ S, r ≤ s) (hst : s ≤ t) (n m : ℕ) (hm : m < n + 1) :
    ∫ w, w t ^ m * ∏ r ∈ S, w r ^ e r ∂P =
      ∑ j : Fin (n + 1), NormedSpace.exp (((t : ℝ) - s) • blockQ n) ⟨m, hm⟩ j *
        ∫ w, w s ^ (j : ℕ) * ∏ r ∈ S, w r ^ e r ∂P := by
  have h := wfHistMoment_eq_blockChain_hist hP S e hS n m hm
    (t := (t : ℝ)) (NNReal.coe_le_coe.mpr hst)
  rw [wfHistMoment_eq_integral hP] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [wfHistMoment_eq_integral hP]
  rfl

end Rhone.Palomar.WrightFisherDuality
