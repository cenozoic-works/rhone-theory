/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.Cubature.CompactConvexCubature
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.LinearAlgebra.Projection

/-! # Finite-dimensional cubature on a measurable carrier -/

@[expose] public section

namespace Rhone.Probability

open Finset MeasureTheory Set
open scoped ENNReal NNReal

private theorem centered_integral_mem_convexHull_of_full_submodule
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] (μ : Measure X) [IsProbabilityMeasure μ]
    (g : X → E) (hI : Integrable g μ) (hzero : ∫ x, g x ∂μ = 0)
    (s : Set E) (hs : ∀ᵐ x ∂μ, g x ∈ s)
    (hfull : ∀ U : Submodule ℝ E, (∀ᵐ x ∂μ, g x ∈ U) → U = ⊤) :
    (0 : E) ∈ convexHull ℝ s := by
  let A := affineSpan ℝ s
  have hA : ∀ᵐ x ∂μ, g x ∈ A := hs.mono fun _ hx => mem_affineSpan ℝ hx
  have hA₀ : (0 : E) ∈ A := by
    have h := A.convex.integral_mem A.closed_of_finiteDimensional hA hI
    rwa [hzero] at h
  have hd : ∀ᵐ x ∂μ, g x ∈ A.direction := by
    filter_upwards [hA] with x hx
    have h := (AffineSubspace.vsub_right_mem_direction_iff_mem hA₀ (g x)).mpr hx
    simpa only [vsub_eq_sub, sub_zero] using h
  have hAtop : A = ⊤ :=
    (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨0, hA₀⟩).mp (hfull _ hd)
  have hint : (interior (convexHull ℝ s)).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hAtop
  by_contra hn
  have hn' : (0 : E) ∉ interior (convexHull ℝ s) := fun h => hn (interior_subset h)
  obtain ⟨ℓ, hℓ, hmax⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point (convex_convexHull ℝ s) hn' hint
  have hsign : 0 ≤ᵐ[μ] fun x => -(ℓ (g x)) := by
    filter_upwards [hs] with x hx
    exact neg_nonneg.mpr (by simpa using hmax _ (subset_convexHull ℝ s hx))
  have hℓI : Integrable (fun x => ℓ (g x)) μ := ℓ.integrable_comp hI
  have hℓ₀ : (∫ x, -(ℓ (g x)) ∂μ) = 0 := by
    rw [integral_neg, ℓ.integral_comp_comm hI, hzero, map_zero, neg_zero]
  have hz := (integral_eq_zero_iff_of_nonneg_ae hsign hℓI.neg).mp hℓ₀
  have hker : ∀ᵐ x ∂μ, g x ∈ ℓ.toLinearMap.ker := by
    filter_upwards [hz] with x hx
    exact LinearMap.mem_ker.mpr (neg_eq_zero.mp hx)
  apply hℓ
  ext x
  have hx : x ∈ ℓ.toLinearMap.ker := by rw [hfull _ hker]; trivial
  exact LinearMap.mem_ker.mp hx

theorem integral_mem_convexHull_of_ae_mem
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → E) (hI : Integrable f μ) (s : Set E) (hs : ∀ᵐ x ∂μ, f x ∈ s) :
    (∫ x, f x ∂μ) ∈ convexHull ℝ s := by
  classical
  let m := ∫ x, f x ∂μ
  let g (x : X) := f x - m
  have hgI : Integrable g μ := hI.sub (integrable_const _)
  have hg₀ : (∫ x, g x ∂μ) = 0 := by
    change (∫ x, f x - m ∂μ) = 0
    rw [integral_sub hI (integrable_const _), integral_const]
    simp [m]
  let P (d : ℕ) := ∃ W : Submodule ℝ E, Module.finrank ℝ W = d ∧ ∀ᵐ x ∂μ, g x ∈ W
  have hP : ∃ d, P d :=
    ⟨_, ⊤, rfl, ae_of_all μ (fun _ => Submodule.mem_top)⟩
  obtain ⟨W, hdim, hW⟩ := Nat.find_spec hP
  obtain ⟨V, hWV⟩ := W.exists_isCompl
  let proj : E →L[ℝ] W := (W.projectionOnto V hWV).toContinuousLinearMap
  have hproj {x : E} (hx : x ∈ W) : (proj x : E) = x :=
    congrArg Subtype.val (W.projectionOnto_apply_of_mem_left hWV hx)
  let h (x : X) : W := proj (g x)
  have hhI : Integrable h μ := proj.integrable_comp hgI
  have hh₀ : (∫ x, h x ∂μ) = 0 := by
    change (∫ x, proj (g x) ∂μ) = 0
    rw [proj.integral_comp_comm hgI, hg₀, map_zero]
  have hfull : ∀ U : Submodule ℝ W, (∀ᵐ x ∂μ, h x ∈ U) → U = ⊤ := by
    intro U hU
    by_contra hne
    have hsmall : Module.finrank ℝ U < Module.finrank ℝ W := Submodule.finrank_lt hne
    have hU' : ∀ᵐ x ∂μ, g x ∈ U.map W.subtype := by
      filter_upwards [hW, hU] with x hx hx'
      exact Submodule.mem_map.mpr ⟨h x, hx', hproj hx⟩
    have hmin := Nat.find_min' hP (show P (Module.finrank ℝ (U.map W.subtype)) from
      ⟨_, rfl, hU'⟩)
    exact (not_lt_of_ge hmin) ((Submodule.finrank_map_le W.subtype U).trans_lt (hdim ▸ hsmall))
  let s' : Set W := {w | (w : E) + m ∈ s}
  have hs' : ∀ᵐ x ∂μ, h x ∈ s' := by
    filter_upwards [hs, hW] with x hx hx'
    change (proj (g x) : E) + m ∈ s
    rw [hproj hx']
    simpa [g] using hx
  have hm := centered_integral_mem_convexHull_of_full_submodule μ h hhI hh₀ s' hs' hfull
  let e : W →ᵃ[ℝ] E := W.subtype.toAffineMap + AffineMap.const ℝ W m
  have he : e '' s' ⊆ s := by
    rintro _ ⟨w, hw, rfl⟩
    exact hw
  have hf : e 0 ∈ e '' convexHull ℝ s' := mem_image_of_mem e hm
  rw [e.image_convexHull] at hf
  have hf' := convexHull_mono (𝕜 := ℝ) he hf
  change ((0 : W) : E) + m ∈ convexHull ℝ s at hf'
  simpa only [Submodule.coe_zero, zero_add] using hf'

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

local notation "N" => Module.finrank ℝ E + 1

theorem exists_positive_cubature_of_integrable_ae_mem
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → E) (hI : Integrable f μ)
    {s : Set X} (hs : ∀ᵐ x ∂μ, x ∈ s) :
    ∃ (n : ℕ), n ≤ N ∧ ∃ (x : Fin n → s) (w : Fin n → ℝ),
      (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧ (∑ i, w i • f (x i)) = ∫ p, f p ∂μ := by
  let F : s → E := fun x => f x
  have hmem : (∫ p, f p ∂μ) ∈ convexHull ℝ (Set.range F) :=
    integral_mem_convexHull_of_ae_mem μ f hI _
      (hs.mono (fun x hx => ⟨⟨x, hx⟩, rfl⟩))
  obtain ⟨I, inst, z, w, hz, hInd, hw, hsum, hmoment⟩ :=
    eq_pos_convex_span_of_mem_convexHull hmem
  let e := Fintype.equivFin I
  have hcard : Fintype.card I ≤ N :=
    hInd.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (Set.range z))) 1)
  choose x hx using fun i => hz (Set.mem_range_self i)
  refine ⟨Fintype.card I, hcard, x ∘ e.symm, w ∘ e.symm, fun j => hw _, ?_, ?_⟩
  · exact (Fintype.sum_equiv e.symm _ w fun _ => rfl).trans hsum
  · refine Eq.trans (Fintype.sum_equiv e.symm _ (fun i => w i • z i) fun i => ?_) hmoment
    change w (e.symm i) • F (x (e.symm i)) = w (e.symm i) • z (e.symm i)
    rw [hx]

theorem exists_positive_finite_measure_cubature_of_integrable_ae_mem
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → E) (hI : Integrable f μ)
    {s : Set X} (hs : ∀ᵐ x ∂μ, x ∈ s) :
    ∃ (n : ℕ), n ≤ N ∧ ∃ (x : Fin n → s) (w : Fin n → ℝ≥0),
      (∀ i, 0 < w i) ∧ (∑ i, (w i : ℝ)) = μ.real Set.univ ∧
        (∑ i, (w i : ℝ) • f (x i)) = ∫ p, f p ∂μ := by
  classical
  by_cases hzero : μ Set.univ = 0
  · have hz := Measure.measure_univ_eq_zero.mp hzero
    exact ⟨0, Nat.zero_le _, Fin.elim0, Fin.elim0, by simp, by simp [hz], by simp [hz]⟩
  let c := μ Set.univ
  let P : Measure X := c⁻¹ • μ
  let _ : IsProbabilityMeasure P := ⟨by
    change (c⁻¹ • μ) Set.univ = 1
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hzero (measure_ne_top _ _)⟩
  have hIP : Integrable f P := hI.smul_measure (ENNReal.inv_ne_top.mpr hzero)
  have hsP : ∀ᵐ x ∂P, x ∈ s := hs.filter_mono (Measure.ae_smul_measure_le c⁻¹)
  obtain ⟨n, hn, x, w, hw, hsum, he⟩ := exists_positive_cubature_of_integrable_ae_mem P f hIP hsP
  have hc : 0 < c.toReal := ENNReal.toReal_pos hzero (measure_ne_top _ _)
  let z (i : Fin n) : ℝ≥0 := ⟨c.toReal * w i, mul_nonneg hc.le (hw i).le⟩
  refine ⟨n, hn, x, z, fun i => mul_pos hc (hw i), ?_, ?_⟩
  · change (∑ i, c.toReal * w i) = c.toReal
    rw [← mul_sum, hsum, mul_one]
  · have hscale : c.toReal • (∫ p, f p ∂P) = ∫ p, f p ∂μ := by
      simp only [P, integral_smul_measure, ENNReal.toReal_inv, smul_smul,
        mul_inv_cancel₀ hc.ne', one_smul]
    change (∑ i, (c.toReal * w i) • f (x i)) = ∫ p, f p ∂μ
    simp only [← smul_smul, ← smul_sum, he, hscale]

private theorem sum_eq_sum_embedding_zero_off {I J A : Type*} [Fintype I] [Fintype J]
    [AddCommMonoid A] (e : I ↪ J) (f : J → A) (hf : ∀ j ∉ Set.range e, f j = 0) :
    ∑ j, f j = ∑ i, f (e i) := by
  classical
  calc
    _ = ∑ j ∈ univ.image e, f j := (sum_subset (subset_univ _) fun j _ hj =>
      hf j (fun ⟨i, hi⟩ => hj (mem_image.mpr ⟨i, mem_univ _, hi⟩))).symm
    _ = _ := sum_image e.injective.injOn

theorem exists_finite_measure_cubature_of_integrable_ae_mem
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → E) (hI : Integrable f μ)
    {s : Set X} (hNonempty : s.Nonempty) (hs : ∀ᵐ x ∂μ, x ∈ s) :
    ∃ (x : Fin N → s) (w : Fin N → ℝ≥0),
      (∑ i, (w i : ℝ)) = μ.real Set.univ ∧
        (∑ i, (w i : ℝ) • f (x i)) = ∫ p, f p ∂μ := by
  classical
  obtain ⟨n, hn, x, w, _, hsum, he⟩ :=
    exists_positive_finite_measure_cubature_of_integrable_ae_mem μ f hI hs
  let e : Fin n ↪ Fin N := Fin.castLEEmb hn
  let x' : Fin N → s := Function.extend e x (fun _ => ⟨hNonempty.some, hNonempty.some_mem⟩)
  let w' : Fin N → ℝ≥0 := Function.extend e w (fun _ => 0)
  have hzero (j : Fin N) (hj : j ∉ Set.range e) : w' j = 0 :=
    Function.extend_apply' _ _ _ hj
  refine ⟨x', w', ?_, ?_⟩
  · rw [sum_eq_sum_embedding_zero_off e (fun j => (w' j : ℝ))
      (fun j hj => by rw [hzero j hj, NNReal.coe_zero])]
    simpa only [w', e.injective.extend_apply] using hsum
  · rw [sum_eq_sum_embedding_zero_off e
      (fun j => (w' j : ℝ) • f (x' j))
      (fun j hj => by rw [hzero j hj, NNReal.coe_zero, zero_smul])]
    simpa only [x', w', e.injective.extend_apply] using he

theorem exists_finite_measure_cubature_of_integrableOn
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → E)
    {s : Set X} (hs : MeasurableSet s) (hI : IntegrableOn f s μ) :
    ∃ (n : ℕ), n ≤ N ∧ ∃ (x : Fin n → s) (w : Fin n → ℝ≥0),
      (∀ i, 0 < w i) ∧ (∑ i, (w i : ℝ)) = μ.real s ∧
        (∑ i, (w i : ℝ) • f (x i)) = ∫ p in s, f p ∂μ := by
  obtain ⟨n, hn, x, w, hw, hs', he⟩ :=
    exists_positive_finite_measure_cubature_of_integrable_ae_mem (μ.restrict s) f hI
      (ae_restrict_mem hs)
  refine ⟨n, hn, x, w, hw, ?_, he⟩
  simpa only [measureReal_def, Measure.restrict_apply_univ] using hs'

end Rhone.Probability
