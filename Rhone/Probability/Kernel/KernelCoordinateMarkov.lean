/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.ProcessConstruction.NaturalHistoryCylinders
public import Rhone.Probability.Kernel.KernelTimeGridMartingaleTest
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Deterministic Markov conditioning from chronological finite-time laws -/

@[expose] public section

namespace Rhone.Probability

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω S : Type*} [MeasurableSpace Ω] [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
variable (K : ℝ≥0 → Kernel S S) [∀ t, IsMarkovKernel (K t)]

theorem setIntegral_future_of_kernelCoordinateLaw
    (x : S) {L : Measure (ℝ≥0 → S)}
    (hL : IsProjectiveLimit (α := fun _ : ℝ≥0 => S) L (kernelFiniteTimeLaw K x))
    {μ : Measure Ω} (X : ℝ≥0 → Ω → S) (hX : ∀ t, StronglyMeasurable (X t))
    (hμ : μ.map (fun ω t => X t ω) = L) {s d : ℝ≥0} (hd : 0 < d)
    {g : S → ℝ} (hg : Measurable g) (hg₀ : ∀ y, 0 ≤ g y)
    (hgK : ∀ y, Integrable g (K d y))
    (hPast : Integrable (fun ω => ∫ y, g y ∂K d (X s ω)) μ)
    (hFuture : Integrable (fun ω => g (X (s + d) ω)) μ)
    {A : Set Ω} (hA : MeasurableSet[(Filtration.natural X hX) s] A) :
    (∫ ω in A, ∫ y, g y ∂K d (X s ω) ∂μ) = ∫ ω in A, g (X (s + d) ω) ∂μ := by
  apply setIntegral_eq_of_naturalHistoryCylinders X hX s hPast hFuture _ hA
  classical
  rintro B ⟨C, hC, rfl⟩
  obtain ⟨J, H, hH, rfl⟩ := (mem_measurableCylinders C).mp hC
  let T : Finset ℝ≥0 := insert s (J.image Subtype.val)
  have hs : s ∈ T := Finset.mem_insert_self _ _
  have hmax (t : ℝ≥0) (ht : t ∈ T) : t ≤ s := by
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact le_rfl
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      exact i.property
  obtain ⟨r, hr⟩ : ∃ r, T.card = r + 1 :=
    ⟨T.card - 1, by have hh := Finset.card_pos.mpr ⟨s, hs⟩; omega⟩
  let a := T.orderIsoOfFin hr
  let t (i : Fin (r + 1)) : ℝ≥0 := a i
  have ht : StrictMono t := fun _ _ h => a.strictMono h
  have htLast : t (Fin.last r) = s := by
    apply le_antisymm (hmax _ (a _).property)
    let j : T := ⟨s, hs⟩
    have h := ht.monotone (Fin.le_last (a.symm j))
    simpa only [t, a.apply_symm_apply] using h
  let u : Fin (r + 2) → ℝ≥0 := Fin.snoc t (s + d)
  have hu : StrictMono u := by
    intro i j hij
    induction j using Fin.lastCases with
    | cast j =>
      induction i using Fin.lastCases with
      | cast i => simpa only [u, Fin.snoc_castSucc] using ht (Fin.castSucc_lt_castSucc_iff.mp hij)
      | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
    | last =>
      induction i using Fin.lastCases with
      | cast i =>
        have hlt : t (Fin.last r) < s + d := by
          rw [htLast]
          exact lt_add_of_pos_right _ hd
        simpa only [u, Fin.snoc_castSucc, Fin.snoc_last] using
          (ht.monotone (Fin.le_last i)).trans_lt hlt
      | last => exact (lt_irrefl _ hij).elim
  let j (i : J) : T := ⟨i.val.val, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i.property)⟩
  let obs (p : Fin (r + 1) → S) (i : J) : S := p (a.symm (j i))
  have hobs : Measurable obs :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (a.symm (j i))
  let B : Set Ω := (fun ω (i : Set.Iic s) => X i ω) ⁻¹' cylinder J H
  have hrJ : Measurable (J.restrict : (Set.Iic s → S) → J → S) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.1
  have hBm : MeasurableSet B := ((Measurable.of_eval fun i => (hX i).measurable) : Measurable
    (fun ω (i : Set.Iic s) => X i ω)) (hrJ hH)
  have hB (ω : Ω) : obs (fun i => X (t i) ω) ∈ H ↔ ω ∈ B := by
    change _ ↔ J.restrict (fun (i : Set.Iic s) => X i ω) ∈ H
    have he : obs (fun i => X (t i) ω) = J.restrict (fun (i : Set.Iic s) => X i ω) := by
      funext i
      change X (a (a.symm (j i))) ω = X i.val.val ω
      rw [a.apply_symm_apply]
    rw [he]
  let G : S → ℝ≥0∞ := fun y => ENNReal.ofReal (g y)
  have hG : Measurable G := ENNReal.continuous_ofReal.measurable.comp hg
  let F (p : Fin (r + 1) → S) : ℝ≥0∞ := H.indicator 1 (obs p)
  have hF : Measurable F := (measurable_const.indicator hH).comp hobs
  have hEval : Measurable (fun (ω : ℝ≥0 → S) i => ω (u i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (u i)
  have hEvalX : Measurable (fun ω i => X (u i) ω) :=
    measurable_pi_iff.mpr fun i => (hX (u i)).measurable
  have hgrid : μ.map (fun ω i => X (u i) ω) = timeGrid K 0 u x := by
    have h := kernelCoordinateLaw_map_timeGrid K x hL u hu
    rw [← hμ, Measure.map_map hEval (Measurable.of_eval fun i => (hX i).measurable)] at h
    exact h
  have hprefix : Measurable (fun (p : Fin (r + 2) → S) (i : Fin (r + 1)) => p i.castSucc) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.castSucc
  have htest := lintegral_timeGrid_transition_test K hG 0 u x hF
  have he : u (Fin.last (r + 1)) - u (Fin.last r).castSucc = d := by
    simp [u, htLast]
  have hLeft : Measurable (fun p : Fin (r + 2) → S =>
      F (fun i => p i.castSucc) * G (p (Fin.last (r + 1)))) :=
    (hF.comp hprefix).mul (hG.comp (measurable_pi_apply _))
  have hRight : Measurable (fun p : Fin (r + 2) → S =>
      F (fun i => p i.castSucc) * (∫⁻ y, G y ∂K d (p (Fin.last r).castSucc))) :=
    (hF.comp hprefix).mul ((hG.lintegral_kernel (κ := K d)).comp (measurable_pi_apply _))
  rw [he, ← hgrid, lintegral_map hLeft hEvalX, lintegral_map hRight hEvalX] at htest
  have hind (ω : Ω) (c : ℝ≥0∞) :
      F (fun i => X (u i.castSucc) ω) * c = B.indicator (fun _ => c) ω := by
    have hpre : (fun i => X (u i.castSucc) ω) = fun i => X (t i) ω := by
      funext i
      simp only [u, Fin.snoc_castSucc]
    rw [hpre]
    by_cases hω : ω ∈ B
    · simp [F, Set.indicator_of_mem ((hB ω).mpr hω), Set.indicator_of_mem hω]
    · simp [F, Set.indicator_of_notMem (mt (hB ω).mp hω), Set.indicator_of_notMem hω]
  have hl : u (Fin.last (r + 1)) = s + d := by simp [u]
  have hp : u (Fin.last r).castSucc = s := by simp [u, htLast]
  have hpayoff : (fun ω =>
      F (fun i => X (u i.castSucc) ω) * G (X (u (Fin.last (r + 1))) ω)) =
      B.indicator (fun ω => G (X (s + d) ω)) := by
    funext ω
    rw [hl, hind]
    by_cases hω : ω ∈ B <;> simp [hω]
  have hcond : (fun ω =>
      F (fun i => X (u i.castSucc) ω) * (∫⁻ y, G y ∂K d (X (u (Fin.last r).castSucc) ω))) =
      B.indicator (fun ω => ∫⁻ y, G y ∂K d (X s ω)) := by
    funext ω
    rw [hp, hind]
    by_cases hω : ω ∈ B <;> simp [hω]
  change (∫⁻ ω, F (fun i => X (u i.castSucc) ω) * G (X (u (Fin.last (r + 1))) ω) ∂μ) =
    ∫⁻ ω, F (fun i => X (u i.castSucc) ω) *
      (∫⁻ y, G y ∂K d (X (u (Fin.last r).castSucc) ω)) ∂μ at htest
  rw [hpayoff, hcond, lintegral_indicator hBm, lintegral_indicator hBm] at htest
  have hp₀ (ω : Ω) : 0 ≤ ∫ y, g y ∂K d (X s ω) := integral_nonneg hg₀
  have hmap (ω : Ω) :
      (∫⁻ y, G y ∂K d (X s ω)) = ENNReal.ofReal (∫ y, g y ∂K d (X s ω)) :=
    (ofReal_integral_eq_lintegral_ofReal (hgK _) (ae_of_all _ hg₀)).symm
  simp_rw [hmap, G] at htest
  rw [← ofReal_integral_eq_lintegral_ofReal hFuture.integrableOn (ae_of_all _ fun ω => hg₀ _),
    ← ofReal_integral_eq_lintegral_ofReal hPast.integrableOn (ae_of_all _ hp₀)] at htest
  exact ((ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun ω => hg₀ _) (integral_nonneg hp₀)).mp
    htest).symm

end Rhone.Probability
