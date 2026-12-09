/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Diffusion.WrightFisher.ClassicalPathLimit

/-!
# The classical Wright–Fisher path limit along an even number of gene copies

Source: lucon2009_selection, Definitions 1.2–1.3, eq. (1)–(2), Lemma 1.1, pp. 1–2. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set MarkovChain
open scoped NNReal BoundedContinuousFunction

/-- Source: lucon2009_selection, Lemma 1.1, pp. 1–2. -/
theorem wfClassicalSMChain_evenCopies_pathLaw_converges
    (s : ℝ) {theta1 theta2 : ℝ}
    (htheta1 : 0 ≤ theta1) (htheta2 : 0 ≤ theta2)
    (c : ∀ m : ℕ, Fin (2 * m + 1)) {x : ℝ}
    (hx : Tendsto (fun m : ℕ => ((c m : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) atTop (𝓝 x)) :
    ∃ P : Measure C(ℝ≥0, ℝ),
      IsWrightFisherSelectionMutationDiffusionLaw s theta1 theta2 x P ∧
      ∀ F : C(ℝ≥0, ℝ) →ᵇ ℝ,
        Tendsto (fun m : ℕ =>
          ∫ ω, F (rescaledPath ((2 * m : ℕ) : ℝ) fun k => ((ω k : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ))
            ∂((wfClassicalSMChain s theta1 theta2 (2 * m)).pathLaw (c m)))
          atTop (𝓝 (∫ w, F w ∂P)) := by
  let i : ∀ N : ℕ, Fin (N + 1) := fun N =>
    ⟨((c (N / 2) : Fin (2 * (N / 2) + 1)) : ℕ), by
      have := (c (N / 2)).isLt
      omega⟩
  have hxi : Tendsto (fun N : ℕ => ((i N : ℕ) : ℝ) / N) atTop (𝓝 x) := by
    have h1 : Tendsto (fun N : ℕ => ((c (N / 2) : ℕ) : ℝ) / ((2 * (N / 2) : ℕ) : ℝ)) atTop
        (𝓝 x) := hx.comp (Nat.tendsto_div_const_atTop (by norm_num))
    have h2 : Tendsto (fun N : ℕ => ((2 * (N / 2) : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      have hlow : Tendsto (fun N : ℕ => 1 - 1 / (N : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          tendsto_one_div_atTop_nhds_zero_nat
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with N hN
        have hNr : (0 : ℝ) < N := by exact_mod_cast hN
        have : (N : ℝ) ≤ ((2 * (N / 2) : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega)
        rw [show (1 : ℝ) - 1 / N = ((N : ℝ) - 1) / N by field_simp]
        exact div_le_div_of_nonneg_right (by linarith) hNr.le
      · filter_upwards [eventually_ge_atTop 1] with N hN
        have hNr : (0 : ℝ) < N := by exact_mod_cast hN
        have : ((2 * (N / 2) : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega)
        exact (div_le_one hNr).2 this
    have h3 := h1.mul h2
    rw [mul_one] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN2 : (0 : ℝ) < ((2 * (N / 2) : ℕ) : ℝ) := by exact_mod_cast (by omega)
    change _ = (((c (N / 2) : Fin (2 * (N / 2) + 1)) : ℕ) : ℝ) / (N : ℝ)
    field_simp
  obtain ⟨P, hP, hconv⟩ := wfClassicalSMChain_pathLaw_converges s htheta1 htheta2 i hxi
  refine ⟨P, hP, fun F => ?_⟩
  have hmul : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun m => by simp only [id]; omega) tendsto_id
  refine ((hconv F).comp hmul).congr fun m => ?_
  have hcast : ∀ a b : ℕ, a = b →
      ((c a : Fin (2 * a + 1)) : ℕ) = ((c b : Fin (2 * b + 1)) : ℕ) := by
    rintro a b rfl
    rfl
  have hi : i (2 * m) = c m :=
    Fin.ext (hcast _ _ (Nat.mul_div_cancel_left m (by norm_num)))
  simp only [Function.comp]
  rw [hi]

end Rhone.Diffusion
