/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! # Setwise convergence under common finite domination -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal Topology

namespace Rhone.Probability

variable {X : Type*} [MeasurableSpace X]

theorem tendsto_measureReal_of_dominated_piSystem
    (m : Measure X) [IsFiniteMeasure m] (M : ℕ → Measure X) (N : Measure X)
    (hM : ∀ n, M n ≤ m) (hN : N ≤ m)
    (C : Set (Set X)) (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C)
    (hπ : IsPiSystem C)
    (hUniv : Tendsto (fun n ↦ (M n).real Set.univ) atTop (𝓝 (N.real Set.univ)))
    (hC : ∀ A ∈ C, Tendsto (fun n ↦ (M n).real A) atTop (𝓝 (N.real A))) :
    ∀ A : Set X, MeasurableSet A → Tendsto (fun n ↦ (M n).real A) atTop (𝓝 (N.real A)) := by
  let : ∀ n, IsFiniteMeasure (M n) := fun n ↦ isFiniteMeasure_of_le m (hM n)
  let : IsFiniteMeasure N := isFiniteMeasure_of_le m hN
  apply MeasurableSpace.induction_on_inter (C := fun A _ ↦
    Tendsto (fun n ↦ (M n).real A) atTop (𝓝 (N.real A))) hgen hπ
  · simpa only [measureReal_empty] using tendsto_const_nhds
  · exact hC
  · intro A hA h
    simpa only [measureReal_compl hA] using hUniv.sub h
  · intro A hd hmeas hA
    have happ (k : ℕ) :
        Tendsto (fun n ↦ (M n).real (Set.accumulate A k)) atTop
          (𝓝 (N.real (Set.accumulate A k))) := by
      induction k with
      | zero => simpa only [Set.accumulate_zero_nat] using hA 0
      | succ k ih =>
        have hh : Disjoint (Set.accumulate A k) (A (k+1)) := by
          rw [Set.accumulate, Set.disjoint_iUnion_left]
          intro j
          rw [Set.disjoint_iUnion_left]
          intro hj
          exact hd (Nat.ne_of_lt (Nat.lt_succ_of_le hj))
        have he (P : Measure X) [IsFiniteMeasure P] :
            P.real (Set.accumulate A (k+1)) = P.real (Set.accumulate A k) + P.real (A (k+1)) := by
          rw [Set.accumulate_succ, measureReal_union hh (hmeas _) (measure_ne_top _ _) (measure_ne_top _ _)]
        simp_rw [he]
        exact ih.add (hA (k+1))
    let S := ⋃ k, A k
    have hsub (k : ℕ) : Set.accumulate A k ⊆ S := by
      change Set.accumulate A k ⊆ ⋃ j, A j
      rw [← Set.iUnion_accumulate]
      exact Set.subset_iUnion (Set.accumulate A) k
    have hmeasF (k : ℕ) : MeasurableSet (Set.accumulate A k) :=
      MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ hmeas j
    have hlim : Tendsto (fun k ↦ m.real (Set.accumulate A k)) atTop (𝓝 (m.real S)) := by
      have h := tendsto_measure_iUnion_accumulate (μ := m) (s := A)
      exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp h
    have herr (k : ℕ) (P : Measure X) [IsFiniteMeasure P] (hP : P ≤ m) :
        |P.real S - P.real (Set.accumulate A k)| ≤ m.real S - m.real (Set.accumulate A k) := by
      rw [abs_of_nonneg (sub_nonneg.mpr (measureReal_mono (hsub k))),
        ← measureReal_sdiff (hsub k) (hmeasF k), ← measureReal_sdiff (hsub k) (hmeasF k)]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (hP _)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hsmall := (Metric.tendsto_nhds.mp hlim) (ε / 3) (by positivity)
    obtain ⟨k,hk⟩ := hsmall.exists
    have hk' : m.real S - m.real (Set.accumulate A k) < ε / 3 := by
      rw [Real.dist_eq] at hk
      linarith only [neg_abs_le (m.real (Set.accumulate A k) - m.real S), hk]
    filter_upwards [(Metric.tendsto_nhds.mp (happ k)) (ε / 3) (by positivity)] with n hn
    have hc := herr k (M n) (hM n)
    have hd := herr k N hN
    change dist ((M n).real S) (N.real S) < ε
    calc
      _ ≤ dist ((M n).real S) ((M n).real (Set.accumulate A k)) +
        dist ((M n).real (Set.accumulate A k)) (N.real (Set.accumulate A k)) +
        dist (N.real (Set.accumulate A k)) (N.real S) := dist_triangle4 _ _ _ _
      _ < ε := by
        have h1 : dist ((M n).real S) ((M n).real (Set.accumulate A k)) ≤
            m.real S - m.real (Set.accumulate A k) := by rwa [Real.dist_eq]
        have h3 : dist (N.real (Set.accumulate A k)) (N.real S) ≤
            m.real S - m.real (Set.accumulate A k) := by
          rwa [dist_comm, Real.dist_eq]
        linarith only [h1,h3,hk',hn]

theorem tendsto_setIntegral_prod_of_coordinate_tests
    {I : Type*} [Fintype I] (μ : Measure X) [IsFiniteMeasure μ]
    (f : I → X → ℝ) (fₙ : ℕ → I → X → ℝ)
    (hf : ∀ i, Measurable (f i)) (hfₙ : ∀ n i, Measurable (fₙ n i))
    (hb : ∀ i x, f i x ∈ Set.Icc 0 1) (hbₙ : ∀ n i x, fₙ n i x ∈ Set.Icc 0 1)
    (hlim : ∀ i (A : Set X), MeasurableSet A →
      Tendsto (fun n ↦ ∫ x in A, fₙ n i x ∂μ) atTop (𝓝 (∫ x in A, f i x ∂μ)))
    (B : Set (I → X)) (hB : MeasurableSet B) :
    Tendsto (fun n ↦ ∫ x in B, ∏ i, fₙ n i (x i) ∂(Measure.pi (fun _ ↦ μ)))
      atTop (𝓝 (∫ x in B, ∏ i, f i (x i) ∂(Measure.pi (fun _ ↦ μ)))) := by
  let m := Measure.pi (fun _ : I ↦ μ)
  let w (g : I → X → ℝ) (x : I → X) := ∏ i, g i (x i)
  let M (g : I → X → ℝ) := m.withDensity (fun x ↦ ENNReal.ofReal (w g x))
  have hw (g : I → X → ℝ) (hg : ∀ i, Measurable (g i)) : Measurable (w g) :=
    Finset.measurable_prod _ (fun i _ ↦ (hg i).comp (measurable_pi_apply i))
  have hneg (g : I → X → ℝ) (h : ∀ i x, g i x ∈ Set.Icc 0 1) (x : I → X) :
      0 ≤ w g x := Finset.prod_nonneg fun i _ ↦ (h i (x i)).1
  have hone (g : I → X → ℝ) (h : ∀ i x, g i x ∈ Set.Icc 0 1) (x : I → X) :
      w g x ≤ 1 := Finset.prod_le_one₀ (fun i _ ↦ (h i (x i)).1) (fun i _ ↦ (h i (x i)).2)
  have hm (g : I → X → ℝ) (h : ∀ i x, g i x ∈ Set.Icc 0 1) : M g ≤ m := by
    apply Measure.le_iff.mpr
    intro S hS
    rw [withDensity_apply _ hS, ← Measure.restrict_apply_univ, ← lintegral_one]
    exact lintegral_mono fun x ↦ ENNReal.ofReal_le_one.mpr (hone g h x)
  have he (g : I → X → ℝ) (hg : ∀ i, Measurable (g i))
      (h : ∀ i x, g i x ∈ Set.Icc 0 1) (S : Set (I → X)) (hS : MeasurableSet S) :
      (M g).real S = ∫ x in S, w g x ∂m := by
    have hi : Integrable (w g) (m.restrict S) :=
      Integrable.of_bound (hw g hg).aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hneg g h x)]; exact hone g h x)
    rw [measureReal_def, withDensity_apply _ hS, ← ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall (hneg g h)),
      ENNReal.toReal_ofReal (integral_nonneg (hneg g h))]
  let C : Set (Set (I → X)) := Set.pi Set.univ '' Set.pi Set.univ (fun _ : I ↦ {S : Set X | MeasurableSet S})
  have hgen : inferInstanceAs (MeasurableSpace (I → X)) = MeasurableSpace.generateFrom C := by
    symm
    exact generateFrom_eq_pi (fun _ ↦ MeasurableSpace.generateFrom_measurableSet)
      (fun _ ↦ (Measure.toFiniteSpanningSetsIn μ).isCountablySpanning)
  have hπ : IsPiSystem C := IsPiSystem.pi (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
  have hrect (S : I → Set X) (hS : ∀ i, MeasurableSet (S i)) :
      Tendsto (fun n ↦ (M (fₙ n)).real (Set.pi Set.univ S)) atTop
        (𝓝 ((M f).real (Set.pi Set.univ S))) := by
    have hrectMeas : MeasurableSet (Set.pi Set.univ S) :=
      MeasurableSet.pi Set.countable_univ fun i _ ↦ hS i
    have hr (g : I → X → ℝ) (hg : ∀ i, Measurable (g i))
        (h : ∀ i x, g i x ∈ Set.Icc 0 1) :
        (M g).real (Set.pi Set.univ S) = ∏ i, ∫ x in S i, g i x ∂μ := by
      rw [he g hg h _ hrectMeas, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
    simp_rw [hr (fₙ _) (hfₙ _) (hbₙ _), hr f hf hb]
    exact tendsto_finsetProd _ (fun i _ ↦ hlim i (S i) (hS i))
  have hUniv : Tendsto (fun n ↦ (M (fₙ n)).real Set.univ) atTop (𝓝 ((M f).real Set.univ)) := by
    simpa only [Set.pi_univ] using hrect (fun _ ↦ Set.univ) (fun _ ↦ MeasurableSet.univ)
  have ht := tendsto_measureReal_of_dominated_piSystem m (fun n ↦ M (fₙ n)) (M f)
    (fun n ↦ hm (fₙ n) (hbₙ n)) (hm f hb) C hgen hπ hUniv
    (fun S hS ↦ by
      obtain ⟨A,hA,rfl⟩ := hS
      exact hrect A fun i ↦ hA i (Set.mem_univ i)) B hB
  simpa only [he (fₙ _) (hfₙ _) (hbₙ _) B hB, he f hf hb B hB] using ht

theorem tendsto_integral_mul_of_tendsto_setIntegral
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) (fₙ : ℕ → X → ℝ)
    (hf : Measurable f) (hfₙ : ∀ n, Measurable (fₙ n))
    (hb : ∀ x, ‖f x‖ ≤ 1) (hbₙ : ∀ n x, ‖fₙ n x‖ ≤ 1)
    (hlim : ∀ A : Set X, MeasurableSet A →
      Tendsto (fun n ↦ ∫ x in A, fₙ n x ∂μ) atTop (𝓝 (∫ x in A, f x ∂μ)))
    (g : X → ℝ) (hg : Integrable g μ) :
    Tendsto (fun n ↦ ∫ x, g x * fₙ n x ∂μ) atTop (𝓝 (∫ x, g x * f x ∂μ)) := by
  let P (u : X → ℝ) := Integrable u μ ∧
    Tendsto (fun n ↦ ∫ x, u x * fₙ n x ∂μ) atTop (𝓝 (∫ x, u x * f x ∂μ))
  have hi (u : X → ℝ) (hu : Integrable u μ) (a : X → ℝ) (ha : Measurable a) (hba : ∀ x, ‖a x‖ ≤ 1) :
      Integrable (fun x ↦ u x * a x) μ := by
    refine hu.norm.mono' (hu.aestronglyMeasurable.mul ha.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hba x)
  have h0 (c : ℝ) (A : Set X) (hA : MeasurableSet A) : P (A.indicator fun _ ↦ c) := by
    refine ⟨(integrable_const c).indicator hA, ?_⟩
    simp only [← Set.indicator_mul_left, integral_indicator hA, integral_const_mul]
    exact (hlim A hA).const_mul c
  have hadd (u v : X → ℝ) (hu : P u) (hv : P v) : P (u + v) := by
    refine ⟨hu.1.add hv.1, ?_⟩
    have he (a : X → ℝ) (ha : Measurable a) (hba : ∀ x, ‖a x‖ ≤ 1) :
        (∫ x, (u+v) x * a x ∂μ) = (∫ x, u x * a x ∂μ) + ∫ x, v x * a x ∂μ := by
      simp only [Pi.add_apply, add_mul]
      exact integral_add (hi u hu.1 a ha hba) (hi v hv.1 a ha hba)
    simp_rw [he (fₙ _) (hfₙ _) (hbₙ _), he f hf hb]
    exact hu.2.add hv.2
  have herror (u : X → ℝ) (hu : Integrable u μ)
      (a : X → ℝ) (ha : Measurable a) (hba : ∀ x, ‖a x‖ ≤ 1) :
      dist (∫ x, g x * a x ∂μ) (∫ x, u x * a x ∂μ) ≤ (eLpNorm (g-u) 1 μ).toReal := by
    rw [Real.dist_eq, ← integral_sub (hi g hg a ha hba) (hi u hu a ha hba)]
    have he : (eLpNorm (g-u) 1 μ).toReal = ∫ x, ‖(g-u) x‖ ∂μ := by
      rw [eLpNorm_one_eq_lintegral_enorm (hg.sub hu).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_enorm (hg.sub hu),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    rw [he, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le ((hg.sub hu).norm) (Eventually.of_forall fun x ↦ by
      rw [← sub_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hba x))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨u,hu,hPu⟩ := MemLp.induction_dense ENNReal.one_ne_top P
    (fun c A hA _ δ _ ↦ ⟨A.indicator (fun _ ↦ c), by simp, h0 c A hA⟩)
    hadd (memLp_one_iff_integrable.mpr hg) (ENNReal.ofReal_pos.mpr (show 0 < ε/4 by positivity)).ne'
  have he : (eLpNorm (g-u) 1 μ).toReal ≤ ε/4 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq (ENNReal.toReal_ofReal (by positivity))
  filter_upwards [(Metric.tendsto_nhds.mp hPu.2) (ε / 4) (by positivity)] with n hn
  have h₁ := (herror u hPu.1 (fₙ n) (hfₙ n) (hbₙ n)).trans he
  have h₂ := (herror u hPu.1 f hf hb).trans he
  have h₂' := h₂
  rw [dist_comm] at h₂'
  exact (dist_triangle4 _ (∫ x, u x * fₙ n x ∂μ)
    (∫ x, u x * f x ∂μ) _).trans_lt (by linarith only [h₁,hn,h₂',hε])

end Rhone.Probability
