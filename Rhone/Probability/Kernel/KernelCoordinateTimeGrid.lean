/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.Kernel.KernelFiniteTimeLaw

/-! # Ordered observation grids of a kernel coordinate law -/

@[expose] public section

namespace Rhone.Probability

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

variable {S : Type*} [MeasurableSpace S]

open scoped NNReal ENNReal

theorem kernelCoordinateLaw_map_timeGrid (K : ℝ≥0 → Kernel S S)
    (x : S) {L : Measure (ℝ≥0 → S)}
    (hL : IsProjectiveLimit (α := fun _ : ℝ≥0 => S) L (kernelFiniteTimeLaw K x))
    {n : ℕ} (t : Fin n → ℝ≥0) (ht : StrictMono t) :
    L.map (fun ω i => ω (t i)) = timeGrid K 0 t x := by
  classical
  let J : Finset ℝ≥0 := Finset.univ.image t
  have hn : J.card = n := by simp [J, Finset.card_image_of_injective _ ht.injective]
  let a := J.orderIsoOfFin hn
  let j (i : Fin n) : J := ⟨t i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  have hj : StrictMono j := fun _ _ h => ht h
  have hja : a.symm ∘ j = id := (a.symm.strictMono.comp hj).eq_id
  have ha (i : Fin n) : a.symm (j i) = i := congrFun hja i
  have hat (i : Fin n) : (a i : ℝ≥0) = t i := by
    have h := congrArg a (ha i)
    rw [a.apply_symm_apply] at h
    exact congrArg Subtype.val h.symm
  have hr : Measurable (J.restrict : (ℝ≥0 → S) → J → S) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.1
  have he : Measurable (fun (p : J → S) i => p (j i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (j i)
  have hf : Measurable (fun (p : Fin n → S) (i : J) => p (a.symm i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (a.symm i)
  have h := congrArg (fun μ : Measure (J → S) => μ.map (fun p i => p (j i))) (hL J)
  change (L.map J.restrict).map _ = (kernelFiniteTimeLaw K x J).map _ at h
  rw [kernelFiniteTimeLaw_eq_card K x J hn, Measure.map_map he hr, Measure.map_map he hf] at h
  have ht' : (fun i => (a i : ℝ≥0)) = t := funext hat
  change L.map (fun ω i => ω (t i)) =
    (timeGrid K 0 (fun i => (a i : ℝ≥0)) x).map (fun p i => p (a.symm (j i))) at h
  simp_rw [ha, ht'] at h
  rw [show (fun (p : Fin n → S) i => p i) = id from rfl, Measure.map_id] at h
  exact h

theorem kernelCoordinateLaw_lintegral_pair (K : ℝ≥0 → Kernel S S)
    [∀ h, IsMarkovKernel (K h)] (x : S) {L : Measure (ℝ≥0 → S)}
    (hL : IsProjectiveLimit (α := fun _ : ℝ≥0 => S) L (kernelFiniteTimeLaw K x))
    {s t : ℝ≥0} (hst : s < t) {F : S × S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (ω s, ω t) ∂L = ∫⁻ y, ∫⁻ z, F (y, z) ∂K (t - s) y ∂K s x := by
  let T : Fin 2 → ℝ≥0 := Fin.cons s (fun _ => t)
  have hT : StrictMono T := by
    intro i j hij
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst i
    subst j
    exact hst
  let G (p : Fin 2 → S) := F (p 0, p 1)
  have hG : Measurable G := hF.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  have hme : Measurable (fun (ω : ℝ≥0 → S) i => ω (T i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (T i)
  calc
    _ = ∫⁻ p, G p ∂timeGrid K 0 T x := by
      rw [← kernelCoordinateLaw_map_timeGrid K x hL T hT, lintegral_map hG hme]
      rfl
    _ = _ := by
      rw [timeGrid, Kernel.lintegral_comp _ _ _ hG, tsub_zero]
      congr 1
      funext y
      rw [Kernel.map_apply _ (measurable_timeGrid_cons 1),
        lintegral_map hG (measurable_timeGrid_cons 1), Kernel.lintegral_id_prod]
      · have he : (fun (p : Fin 1 → S) => G (Fin.cons y p)) =
            (fun z => F (y, z)) ∘ (fun p => p 0) := rfl
        have hFy : Measurable (fun z : S => F (y, z)) :=
          hF.comp (measurable_const.prodMk measurable_id)
        have hEval : Measurable (fun p : Fin 1 → S => p 0) := measurable_pi_apply 0
        rw [he]
        change (∫⁻ p : Fin 1 → S, F (y, p 0) ∂timeGrid K (T 0) (Fin.tail T) y) = _
        rw [← lintegral_map hFy hEval, ← Kernel.map_apply _ hEval, timeGrid_map_first]; rfl
      · exact hG.comp (measurable_timeGrid_cons 1)

end Rhone.Probability
