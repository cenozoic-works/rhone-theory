/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.SamplingLaws.PoissonKernel
public import Rhone.Probability.ExponentialArrivalCount
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Two-time law of a discrete trajectory on an exponential clock -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open Rhone.Probability
open scoped ENNReal NNReal

namespace Rhone.MarkovChain

variable {S : Type*} [MeasurableSpace S]

private theorem DiscreteProcess.setIntegral_eval_add (P : DiscreteProcess S) (x : S)
    (n k : ℕ) {A : Set S} (hA : MeasurableSet A) {g : S → ℝ} (hg : Measurable g)
    {M : ℝ} (hM : ∀ y, |g y| ≤ M) :
    (∫ ω in (fun ω : ℕ → S ↦ ω n) ⁻¹' A, g (ω (n + k)) ∂P.pathLaw x) =
      ∫ y in A, ∫ z, g z ∂(P.step ^ k) y ∂(P.step ^ n) x := by
  induction k generalizing g M with
  | zero =>
    simp only [Nat.add_zero, pow_zero]
    have hdir (y : S) : ∫ z, g z ∂((1 : Kernel S S) y) = g y := by
      change ∫ z, g z ∂Kernel.id y = _
      rw [Kernel.id_apply, integral_dirac' _ y hg.stronglyMeasurable]
    simp_rw [hdir]
    rw [← P.map_eval_eq_power x n]
    exact (setIntegral_map hA hg.aestronglyMeasurable (measurable_pi_apply n).aemeasurable).symm
  | succ k ih =>
    have hfilt : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) (n + k)]
        ((fun ω : ℕ → S ↦ ω n) ⁻¹' A) :=
      (DiscreteProcess.measurable_eval_piLE (S := S) n).mono (Filtration.piLE.mono (Nat.le_add_right _ _)) le_rfl hA
    rw [Nat.add_succ, P.setIntegral_eval_succ x (n + k) hg hM hfilt]
    have hmeas : Measurable (fun y ↦ ∫ z, g z ∂P.step y) :=
      (hg.stronglyMeasurable.integral_kernel).measurable
    have hbound (y : S) : |∫ z, g z ∂P.step y| ≤ M := by
      simpa only [← Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
        (norm_integral_le_of_norm_le_const (μ := P.step y)
          (Eventually.of_forall fun z ↦ (Real.norm_eq_abs (g z)).trans_le (hM z)))
    rw [ih hmeas hbound]
    apply setIntegral_congr_fun hA
    intro y _
    rw [pow_succ']
    have hint : Integrable g ((P.step ∘ₖ (P.step ^ k)) y) :=
      Integrable.of_bound hg.aestronglyMeasurable M
        (Eventually.of_forall fun z ↦ (Real.norm_eq_abs (g z)).trans_le (hM z))
    exact (Kernel.integral_comp (η := P.step) (κ := P.step ^ k) (a := y) hint).symm

theorem DiscreteProcess.map_eval_pair (P : DiscreteProcess S) (x : S) (n k : ℕ) :
    (P.pathLaw x).map (fun ω ↦ (ω n, ω (n + k))) = ((P.step ^ n) x) ⊗ₘ (P.step ^ k) := by
  have heval : Measurable (fun ω : ℕ → S ↦ (ω n, ω (n + k))) :=
    (measurable_pi_apply n).prodMk (measurable_pi_apply (n + k))
  let _ : IsProbabilityMeasure ((P.pathLaw x).map (fun ω ↦ (ω n, ω (n + k)))) :=
    (Measure.isProbabilityMeasure_map_iff heval.aemeasurable).mpr inferInstance
  apply Measure.ext_prod
  intro A B hA hB
  let g : S → ℝ := B.indicator (fun _ ↦ 1)
  have hg : Measurable g := measurable_const.indicator hB
  have hM (y : S) : |g y| ≤ 1 := by
    by_cases hy : y ∈ B <;> simp [g, hy]
  have hi := P.setIntegral_eval_add x n k hA hg hM
  rw [Measure.map_apply heval (hA.prod hB), Measure.compProd_apply_prod hA hB]
  have he : (fun ω : ℕ → S ↦ (ω n, ω (n + k))) ⁻¹' (A ×ˢ B) =
      ((fun ω : ℕ → S ↦ ω (n + k)) ⁻¹' B) ∩ ((fun ω : ℕ → S ↦ ω n) ⁻¹' A) := by
    ext ω
    exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩
  have hleft :
      (∫ ω in (fun ω : ℕ → S ↦ ω n) ⁻¹' A, g (ω (n + k)) ∂P.pathLaw x) =
        ((P.pathLaw x) ((fun ω : ℕ → S ↦ (ω n, ω (n + k))) ⁻¹' (A ×ˢ B))).toReal := by
    change ∫ ω in (fun ω : ℕ → S ↦ ω n) ⁻¹' A, B.indicator (fun _ ↦ (1 : ℝ)) (ω (n + k))
        ∂P.pathLaw x = _
    have hi' : (fun ω : ℕ → S ↦ B.indicator (fun _ ↦ (1 : ℝ)) (ω (n + k))) =
        (((fun ω : ℕ → S ↦ ω (n + k)) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ))) := by
      funext ω
      by_cases h : ω (n + k) ∈ B <;> simp [Set.indicator, h]
    have hmeasB := (measurable_pi_apply (X := fun _ : ℕ ↦ S) (n + k)) hB
    rw [hi', integral_indicator hmeasB, setIntegral_const, measureReal_def,
      Measure.restrict_apply hmeasB, ← he]
    simp
  have hright :
      (∫ y in A, ∫ z, g z ∂(P.step ^ k) y ∂(P.step ^ n) x) =
        (∫⁻ y in A, (P.step ^ k) y B ∂(P.step ^ n) x).toReal := by
    have hint (y : S) : ∫ z, g z ∂(P.step ^ k) y = ((P.step ^ k) y B).toReal := by
      rw [integral_indicator hB, setIntegral_const]
      simp [measureReal_def]
    simp_rw [hint]
    rw [integral_toReal (Kernel.measurable_coe _ hB).aemeasurable]
    exact Eventually.of_forall fun y ↦ measure_lt_top ((P.step ^ k) y) B
  rw [hleft, hright] at hi
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ?_).mp hi
  rw [← Measure.compProd_apply_prod hA hB]
  exact measure_ne_top _ _

theorem DiscreteProcess.map_poisson_index_pair (P : DiscreteProcess S) (x : S) (r s : ℝ≥0) :
    ((P.pathLaw x).prod ((poissonMeasure r).prod (poissonMeasure s))).map
        (fun q : (ℕ → S) × (ℕ × ℕ) ↦ (q.1 q.2.1, q.1 (q.2.1 + q.2.2))) =
      (poissonizedKernel P.step r x) ⊗ₘ (poissonizedKernel P.step s) := by
  let ev : (ℕ → S) × (ℕ × ℕ) → S × S := fun q ↦ (q.1 q.2.1, q.1 (q.2.1 + q.2.2))
  have hev : Measurable ev :=
    measurable_from_prod_countable_left (fun q ↦
      (measurable_pi_apply q.1).prodMk (measurable_pi_apply (q.1 + q.2)))
  let _ : IsProbabilityMeasure
      (((P.pathLaw x).prod ((poissonMeasure r).prod (poissonMeasure s))).map ev) :=
    (Measure.isProbabilityMeasure_map_iff hev.aemeasurable).mpr inferInstance
  change (((P.pathLaw x).prod ((poissonMeasure r).prod (poissonMeasure s))).map ev) = _
  apply Measure.ext_prod
  intro A B hA hB
  rw [Measure.map_apply hev (hA.prod hB), Measure.prod_apply_symm (hev (hA.prod hB)),
    Measure.compProd_apply_prod hA hB]
  have hmass (q : ℕ × ℕ) :
      P.pathLaw x ((fun ω ↦ (ω, q)) ⁻¹' (ev ⁻¹' (A ×ˢ B))) =
        ∫⁻ y in A, (P.step ^ q.2) y B ∂(P.step ^ q.1) x := by
    have hp : Measurable (fun ω : ℕ → S ↦ (ω q.1, ω (q.1 + q.2))) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    rw [show (fun ω : ℕ → S ↦ (ω, q)) ⁻¹' (ev ⁻¹' (A ×ˢ B)) =
        (fun ω : ℕ → S ↦ (ω q.1, ω (q.1 + q.2))) ⁻¹' (A ×ˢ B) from rfl,
      ← Measure.map_apply hp (hA.prod hB), P.map_eval_pair,
      Measure.compProd_apply_prod hA hB]
  simp_rw [hmass]
  rw [lintegral_prod _ Measurable.of_discrete.aemeasurable,
    ← lintegral_indicator hA, poissonizedKernel_apply P.step r x,
    Measure.lintegral_bind (Kernel.aemeasurable _)
      ((Kernel.measurable_coe _ hB).indicator hA).aemeasurable]
  simp_rw [lintegral_indicator hA, poissonizedKernel_apply_set P.step s _ hB]
  apply lintegral_congr
  intro n
  have hm : Measurable (fun q : ℕ × S ↦ (P.step ^ q.1) q.2 B) :=
    measurable_from_prod_countable_right (fun k ↦ Kernel.measurable_coe (P.step ^ k) hB)
  exact lintegral_lintegral_swap hm.aemeasurable

theorem DiscreteProcess.map_exponential_time_pair (P : DiscreteProcess S) (x : S)
    {r : ℝ≥0} (hr : 0 < r) (t d : ℝ≥0) :
    ((P.pathLaw x).prod (Rhone.Probability.exponentialClock r)).map
      (fun q : (ℕ → S) × (ℕ → ℝ) ↦
        (q.1 (Rhone.Probability.exponentialArrivalCount t q.2),
          q.1 (Rhone.Probability.exponentialArrivalCount ((t : ℝ) + d) q.2))) =
      (poissonizedKernel P.step (r * t) x) ⊗ₘ (poissonizedKernel P.step (r * d)) := by
  have hbr : ∀ᵐ w ∂exponentialClock r,
      w ∈ exponentialCountEvent ((t : ℝ) + d) (exponentialArrivalCount ((t : ℝ) + d) w) :=
    exponentialArrivalCount_ae_bracket hr (t + d)
  let _ : IsProbabilityMeasure (expMeasure (r : ℝ)) :=
    isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  have hmono : ∀ᵐ w ∂exponentialClock r,
      exponentialArrivalCount (t : ℝ) w ≤ exponentialArrivalCount ((t : ℝ) + d) w := by
    filter_upwards [ae_exponentialClock_nonneg (r : ℝ), exponentialArrivalCount_ae_bracket hr t, hbr]
      with w hw ht hu
    have hm : Monotone (exponentialArrival w) :=
      fun i j hij ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) fun k _ _ ↦ hw k
    by_contra! h
    exact (not_le_of_gt hu.2) ((hm (Nat.succ_le_of_lt h)).trans
      (ht.1.trans (le_add_of_nonneg_right d.coe_nonneg)))
  let increment (w : ℕ → ℝ) : ℕ × ℕ :=
    (exponentialArrivalCount t w, exponentialArrivalCount ((t : ℝ) + d) w - exponentialArrivalCount t w)
  let ev : (ℕ → S) × (ℕ × ℕ) → S × S := fun q ↦ (q.1 q.2.1, q.1 (q.2.1 + q.2.2))
  have hi : Measurable increment :=
    (Measurable.of_discrete (f := fun p : ℕ × ℕ ↦ (p.1, p.2 - p.1))).comp
      ((measurable_exponentialArrivalCount (t : ℝ)).prodMk (measurable_exponentialArrivalCount _))
  have hev : Measurable ev :=
    measurable_from_prod_countable_left (fun q ↦
      (measurable_pi_apply q.1).prodMk (measurable_pi_apply (q.1 + q.2)))
  trans ((P.pathLaw x).prod (Rhone.Probability.exponentialClock r)).map (ev ∘ Prod.map id increment)
  · apply Measure.map_congr
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hmono] with q hq
    change (q.1 (exponentialArrivalCount t q.2), q.1 (exponentialArrivalCount ((t : ℝ) + d) q.2)) =
      (q.1 (exponentialArrivalCount t q.2), q.1 (exponentialArrivalCount t q.2 +
        (exponentialArrivalCount ((t : ℝ) + d) q.2 - exponentialArrivalCount t q.2)))
    rw [Nat.add_sub_of_le hq]
  · rw [← Measure.map_map hev (measurable_id.prodMap hi), ← Measure.map_prod_map _ _ measurable_id hi,
      Measure.map_id, show (Rhone.Probability.exponentialClock r).map increment =
        _ from Rhone.Probability.map_exponentialArrivalCount_increment hr t d]
    exact P.map_poisson_index_pair x _ _

end Rhone.MarkovChain
