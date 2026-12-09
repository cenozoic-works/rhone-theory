/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.ObservationChannel.IdentifiableQuotient
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.ParallelComp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-! # Measure-theoretic observation channels, Blackwell refinement, and data processing -/

@[expose] public section

open scoped BigOperators ENNReal ProbabilityTheory
namespace Rhone.Statistics.ObservationChannel

open MeasureTheory ProbabilityTheory
open Rhone.Statistics.DependenceBudget

structure MeasureObsChannel (M Ω : Type*) [MeasurableSpace Ω] where
  law : M → Measure Ω
  isProb : ∀ m, IsProbabilityMeasure (law m)

attribute [instance] MeasureObsChannel.isProb

noncomputable def MeasureObsChannel.prod {M Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (Φ₁ : MeasureObsChannel M Ω₁) (Φ₂ : MeasureObsChannel M Ω₂) :
    MeasureObsChannel M (Ω₁ × Ω₂) where
  law := fun m => (Φ₁.law m).prod (Φ₂.law m)
  isProb := fun _ => inferInstance

def MeasureRefines {M Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (Φ₁ : MeasureObsChannel M Ω₁) (Φ₂ : MeasureObsChannel M Ω₂) : Prop :=
  ∃ κ : Kernel Ω₁ Ω₂, IsMarkovKernel κ ∧ ∀ m, κ ∘ₘ Φ₁.law m = Φ₂.law m

theorem measureRefines_refl {M Ω : Type*} [MeasurableSpace Ω]
    (Φ : MeasureObsChannel M Ω) : MeasureRefines Φ Φ :=
  ⟨Kernel.id, inferInstance, fun m => Measure.id_comp (μ := Φ.law m)⟩

theorem measureRefines_trans {M Ω₁ Ω₂ Ω₃ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]
    {Φ₁ : MeasureObsChannel M Ω₁} {Φ₂ : MeasureObsChannel M Ω₂} {Φ₃ : MeasureObsChannel M Ω₃}
    (h₁₂ : MeasureRefines Φ₁ Φ₂) (h₂₃ : MeasureRefines Φ₂ Φ₃) : MeasureRefines Φ₁ Φ₃ := by
  obtain ⟨κ₁, hκ₁, h₁⟩ := h₁₂
  obtain ⟨κ₂, hκ₂, h₂⟩ := h₂₃
  refine ⟨κ₂ ∘ₖ κ₁, inferInstance, fun m => ?_⟩
  rw [← Measure.comp_assoc, h₁ m, h₂ m]

theorem measureRefines_of_measurable_map {M Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {Φ₁ : MeasureObsChannel M Ω₁} {Φ₂ : MeasureObsChannel M Ω₂}
    {f : Ω₁ → Ω₂} (hf : Measurable f) (hmap : ∀ m, (Φ₁.law m).map f = Φ₂.law m) :
    MeasureRefines Φ₁ Φ₂ := by
  refine ⟨Kernel.deterministic f hf, inferInstance, fun m => ?_⟩
  rw [Measure.deterministic_comp_eq_map, hmap m]

theorem measureRefines_prod_left {M Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (Φ₁ : MeasureObsChannel M Ω₁) (Φ₂ : MeasureObsChannel M Ω₂) :
    MeasureRefines (Φ₁.prod Φ₂) Φ₁ :=
  measureRefines_of_measurable_map measurable_fst fun m => by
    change ((Φ₁.law m).prod (Φ₂.law m)).map Prod.fst = Φ₁.law m
    simp [Measure.map_fst_prod]

theorem measureRefines_prod_right {M Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (Φ₁ : MeasureObsChannel M Ω₁) (Φ₂ : MeasureObsChannel M Ω₂) :
    MeasureRefines (Φ₁.prod Φ₂) Φ₂ :=
  measureRefines_of_measurable_map measurable_snd fun m => by
    change ((Φ₁.law m).prod (Φ₂.law m)).map Prod.snd = Φ₂.law m
    simp [Measure.map_snd_prod]

theorem parallelComp_comp_prod {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ : Measure α) (ν : Measure γ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ : Kernel α β) (η : Kernel γ δ) [IsFiniteKernel κ] [IsFiniteKernel η] :
    (κ ∥ₖ η) ∘ₘ (μ.prod ν) = (κ ∘ₘ μ).prod (η ∘ₘ ν) := by
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.bind_apply (hs.prod ht) (Kernel.aemeasurable _)]
  simp_rw [Kernel.parallelComp_apply_prod]
  have hmeas : Measurable (fun p : α × γ => κ p.1 s * η p.2 t) :=
    ((κ.measurable_coe hs).comp measurable_fst).mul ((η.measurable_coe ht).comp measurable_snd)
  rw [MeasureTheory.lintegral_prod _ hmeas.aemeasurable]
  simp_rw [lintegral_const_mul _ (η.measurable_coe ht)]
  rw [lintegral_mul_const _ (κ.measurable_coe hs),
    Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.bind_apply ht (Kernel.aemeasurable _)]

theorem measureRefines_prod_mono {M Ω₁ Ω₂ Ω₁' Ω₂' : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₁'] [MeasurableSpace Ω₂']
    {Φ₁ : MeasureObsChannel M Ω₁} {Ψ₁ : MeasureObsChannel M Ω₁'}
    {Φ₂ : MeasureObsChannel M Ω₂} {Ψ₂ : MeasureObsChannel M Ω₂'}
    (h₁ : MeasureRefines Φ₁ Ψ₁) (h₂ : MeasureRefines Φ₂ Ψ₂) :
    MeasureRefines (Φ₁.prod Φ₂) (Ψ₁.prod Ψ₂) := by
  obtain ⟨κ₁, hκ₁, heq₁⟩ := h₁
  obtain ⟨κ₂, hκ₂, heq₂⟩ := h₂
  refine ⟨κ₁ ∥ₖ κ₂, inferInstance, fun m => ?_⟩
  change (κ₁ ∥ₖ κ₂) ∘ₘ ((Φ₁.law m).prod (Φ₂.law m)) = (Ψ₁.law m).prod (Ψ₂.law m)
  rw [parallelComp_comp_prod, heq₁ m, heq₂ m]

noncomputable def tvMeasure {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω) : ℝ :=
  sSup { r : ℝ | ∃ A : Set Ω, MeasurableSet A ∧ r = |μ.real A - ν.real A| }

private lemma tvMeasure_set_nonempty {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω) :
    { r : ℝ | ∃ A : Set Ω, MeasurableSet A ∧ r = |μ.real A - ν.real A| }.Nonempty :=
  ⟨0, ∅, MeasurableSet.empty, by simp⟩

private lemma tvMeasure_set_bddAbove {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    BddAbove { r : ℝ | ∃ A : Set Ω, MeasurableSet A ∧ r = |μ.real A - ν.real A| } := by
  refine ⟨μ.real Set.univ + ν.real Set.univ, ?_⟩
  rintro r ⟨A, _, rfl⟩
  have hμ0 : 0 ≤ μ.real A := measureReal_nonneg
  have hν0 : 0 ≤ ν.real A := measureReal_nonneg
  have hμ1 : μ.real A ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ A)
  have hν1 : ν.real A ≤ ν.real Set.univ := measureReal_mono (Set.subset_univ A)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem tvMeasure_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω) :
    0 ≤ tvMeasure μ ν := by
  apply Real.sSup_nonneg
  rintro r ⟨A, _, rfl⟩
  exact abs_nonneg _

theorem tvMeasure_comm {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω) :
    tvMeasure μ ν = tvMeasure ν μ := by
  unfold tvMeasure
  congr 1
  ext r
  constructor <;> rintro ⟨A, hA, rfl⟩ <;> exact ⟨A, hA, abs_sub_comm _ _⟩

theorem tvMeasure_self {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    tvMeasure μ μ = 0 := by
  apply le_antisymm
  · apply csSup_le (tvMeasure_set_nonempty μ μ)
    rintro r ⟨A, _, rfl⟩
    simp
  · exact tvMeasure_nonneg μ μ

theorem tvMeasure_le_one {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvMeasure μ ν ≤ 1 := by
  apply csSup_le (tvMeasure_set_nonempty μ ν)
  rintro r ⟨A, _, rfl⟩
  have hμ0 : 0 ≤ μ.real A := measureReal_nonneg
  have hν0 : 0 ≤ ν.real A := measureReal_nonneg
  have hμ1 : μ.real A ≤ 1 := (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ
  have hν1 : ν.real A ≤ 1 := (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem abs_measureReal_sub_le_tvMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {A : Set Ω} (hA : MeasurableSet A) :
    |μ.real A - ν.real A| ≤ tvMeasure μ ν :=
  le_csSup (tvMeasure_set_bddAbove μ ν) ⟨A, hA, rfl⟩

theorem tvMeasure_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvMeasure μ ν = 0 ↔ μ = ν := by
  constructor
  · intro h0
    ext A hA
    have hle : |μ.real A - ν.real A| ≤ 0 := h0 ▸ abs_measureReal_sub_le_tvMeasure μ ν hA
    have heq : μ.real A = ν.real A := sub_eq_zero.mp (abs_nonpos_iff.mp hle)
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ A),
      ← ENNReal.ofReal_toReal (measure_ne_top ν A)]
    exact congrArg ENNReal.ofReal heq
  · rintro rfl
    exact tvMeasure_self μ

theorem tvMeasure_triangle {Ω : Type*} [MeasurableSpace Ω]
    (μ ν ρ : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    tvMeasure μ ρ ≤ tvMeasure μ ν + tvMeasure ν ρ := by
  apply csSup_le (tvMeasure_set_nonempty μ ρ)
  rintro r ⟨A, hA, rfl⟩
  calc
    |μ.real A - ρ.real A|
        ≤ |μ.real A - ν.real A| + |ν.real A - ρ.real A| := abs_sub_le _ _ _
    _ ≤ tvMeasure μ ν + tvMeasure ν ρ :=
        add_le_add (abs_measureReal_sub_le_tvMeasure μ ν hA)
          (abs_measureReal_sub_le_tvMeasure ν ρ hA)

private lemma integrable_of_measurable_unitInterval {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all μ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf01 x).1]
    exact (hf01 x).2)

private lemma fin_card_lt_eq {n m : ℕ} (hm : m ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter fun k : Fin n => k.1 < m).card = m := by
  have hinj : ∀ a ∈ Finset.range m, a < n := fun a ha => lt_of_lt_of_le (Finset.mem_range.mp ha) hm
  have hcard := Finset.card_nbij (fun k : Fin n => k.1)
    (s := (Finset.univ : Finset (Fin n)).filter fun k : Fin n => k.1 < m)
    (t := Finset.range m)
    (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
    (fun k₁ _ k₂ _ h => Fin.ext h)
    (fun a ha => ⟨⟨a, hinj a ha⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)
  rw [hcard, Finset.card_range]

theorem abs_integral_sub_le_tvMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → ℝ} (hf : Measurable f) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    |(∫ x, f x ∂μ) - (∫ x, f x ∂ν)| ≤ tvMeasure μ ν := by
  have hfμ : Integrable f μ := integrable_of_measurable_unitInterval μ hf hf01
  have hfν : Integrable f ν := integrable_of_measurable_unitInterval ν hf hf01
  have hstep : ∀ n : ℕ, 0 < n →
      |(∫ x, f x ∂μ) - (∫ x, f x ∂ν)| ≤ tvMeasure μ ν + 1 / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    let A : Fin n → Set Ω := fun k => { x : Ω | ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ) ≤ f x }
    have hA : ∀ k : Fin n, MeasurableSet (A k) := fun k => measurableSet_Ici.preimage hf
    let g : Ω → ℝ := fun x =>
      (1 / (n : ℝ)) * ∑ k : Fin n, (A k).indicator (fun _ => (1 : ℝ)) x
    have hind_int_μ : ∀ k : Fin n, Integrable ((A k).indicator (fun _ => (1 : ℝ))) μ :=
      fun k => (integrable_const (1 : ℝ)).indicator (hA k)
    have hind_int_ν : ∀ k : Fin n, Integrable ((A k).indicator (fun _ => (1 : ℝ))) ν :=
      fun k => (integrable_const (1 : ℝ)).indicator (hA k)
    have hgμ : Integrable g μ :=
      (integrable_finsetSum _ fun k _ => hind_int_μ k).const_mul (1 / (n : ℝ))
    have hgν : Integrable g ν :=
      (integrable_finsetSum _ fun k _ => hind_int_ν k).const_mul (1 / (n : ℝ))
    have hdiff_bounds : ∀ x, 0 ≤ f x - g x ∧ f x - g x ≤ 1 / (n : ℝ) := by
      intro x
      let m : ℕ := Nat.floor ((n : ℝ) * f x)
      have hnf0 : 0 ≤ (n : ℝ) * f x := mul_nonneg (le_of_lt hn_pos) (hf01 x).1
      have hnf_le : (n : ℝ) * f x ≤ (n : ℝ) := by nlinarith [(hf01 x).2]
      have hm_le_n : m ≤ n := Nat.floor_le_of_le hnf_le
      have hm_le : (m : ℝ) ≤ (n : ℝ) * f x := Nat.floor_le hnf0
      have hlt_m1 : (n : ℝ) * f x < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hsum_eq : (∑ k : Fin n, (A k).indicator (fun _ => (1 : ℝ)) x) = (m : ℝ) := by
        have hpt : ∀ k : Fin n,
            (A k).indicator (fun _ => (1 : ℝ)) x = if k.1 < m then (1 : ℝ) else 0 := by
          intro k
          have hmem : x ∈ A k ↔ k.1 < m := by
            change ((k.1 + 1 : ℕ) : ℝ) / (n : ℝ) ≤ f x ↔ k.1 < m
            rw [div_le_iff₀ hn_pos, mul_comm (f x) (n : ℝ), ← Nat.le_floor_iff hnf0]
            exact Nat.succ_le_iff
          by_cases hk : k.1 < m
          · rw [Set.indicator_of_mem (hmem.mpr hk), ite_eq_left hk]
          · rw [Set.indicator_of_notMem (mt hmem.mp hk), ite_eq_right hk]
        simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          fin_card_lt_eq hm_le_n]
      have hgx : g x = (m : ℝ) / (n : ℝ) := by
        dsimp only [g]
        rw [hsum_eq]
        ring
      rw [hgx]
      have h1 : (m : ℝ) / (n : ℝ) ≤ f x := (div_le_iff₀ hn_pos).mpr (by linarith)
      have h2 : f x < (m : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by
        rw [← add_div, lt_div_iff₀ hn_pos]
        linarith
      exact ⟨by linarith, by linarith⟩
    have hint_g_μ : (∫ x, g x ∂μ) = (1 / (n : ℝ)) * ∑ k : Fin n, μ.real (A k) := by
      dsimp only [g]
      rw [integral_const_mul, integral_finsetSum _ fun k _ => hind_int_μ k]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      exact integral_indicator_one (hA k)
    have hint_g_ν : (∫ x, g x ∂ν) = (1 / (n : ℝ)) * ∑ k : Fin n, ν.real (A k) := by
      dsimp only [g]
      rw [integral_const_mul, integral_finsetSum _ fun k _ => hind_int_ν k]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      exact integral_indicator_one (hA k)
    have hg_bound : |(∫ x, g x ∂μ) - (∫ x, g x ∂ν)| ≤ tvMeasure μ ν := by
      rw [hint_g_μ, hint_g_ν, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg (by positivity)]
      calc
        (1 / (n : ℝ)) * |∑ k : Fin n, (μ.real (A k) - ν.real (A k))|
            ≤ (1 / (n : ℝ)) * ∑ k : Fin n, |μ.real (A k) - ν.real (A k)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (n : ℝ)) * ∑ _k : Fin n, tvMeasure μ ν :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun k _ => abs_measureReal_sub_le_tvMeasure μ ν (hA k))
                (by positivity)
        _ = tvMeasure μ ν := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hn_ne]
    have hrem_μ0 : 0 ≤ ∫ x, (f x - g x) ∂μ :=
      integral_nonneg fun x => (hdiff_bounds x).1
    have hrem_μ1 : (∫ x, (f x - g x) ∂μ) ≤ 1 / (n : ℝ) := by
      calc
        (∫ x, (f x - g x) ∂μ) ≤ ∫ _x, (1 / (n : ℝ)) ∂μ :=
          integral_mono (hfμ.sub hgμ) (integrable_const _) fun x => (hdiff_bounds x).2
        _ = 1 / (n : ℝ) := by simp [integral_const, probReal_univ]
    have hrem_ν0 : 0 ≤ ∫ x, (f x - g x) ∂ν :=
      integral_nonneg fun x => (hdiff_bounds x).1
    have hrem_ν1 : (∫ x, (f x - g x) ∂ν) ≤ 1 / (n : ℝ) := by
      calc
        (∫ x, (f x - g x) ∂ν) ≤ ∫ _x, (1 / (n : ℝ)) ∂ν :=
          integral_mono (hfν.sub hgν) (integrable_const _) fun x => (hdiff_bounds x).2
        _ = 1 / (n : ℝ) := by simp [integral_const, probReal_univ]
    have hrem_bound : |(∫ x, (f x - g x) ∂μ) - (∫ x, (f x - g x) ∂ν)| ≤ 1 / (n : ℝ) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hsplit : (∫ x, f x ∂μ) - (∫ x, f x ∂ν) =
        ((∫ x, g x ∂μ) - (∫ x, g x ∂ν)) +
          ((∫ x, (f x - g x) ∂μ) - (∫ x, (f x - g x) ∂ν)) := by
      rw [integral_sub hfμ hgμ, integral_sub hfν hgν]
      ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add hg_bound hrem_bound)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hle := hstep (n + 1) (Nat.succ_pos n)
  have hcast : 1 / ((n + 1 : ℕ) : ℝ) < ε := by simpa [Nat.cast_add, Nat.cast_one] using hn
  linarith

private lemma comp_measureReal_eq_integral {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ : Measure Ω₁) [IsProbabilityMeasure μ]
    (κ : Kernel Ω₁ Ω₂) [IsMarkovKernel κ]
    {A : Set Ω₂} (hA : MeasurableSet A) :
    (κ ∘ₘ μ).real A = ∫ x, (κ x).real A ∂μ := by
  have hf : Measurable fun x => (κ x).real A := (κ.measurable_coe hA).ennreal_toReal
  have hf01 : ∀ x, 0 ≤ (κ x).real A ∧ (κ x).real A ≤ 1 := fun x =>
    ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ⟩
  have hf_int : Integrable (fun x => (κ x).real A) μ :=
    integrable_of_measurable_unitInterval μ hf hf01
  have hofReal : ENNReal.ofReal (∫ x, (κ x).real A ∂μ) = (κ ∘ₘ μ) A := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all μ fun x => (hf01 x).1),
      Measure.bind_apply hA (Kernel.aemeasurable _)]
    congr 1
    ext x
    exact ENNReal.ofReal_toReal (measure_ne_top (κ x) A)
  have hnn : 0 ≤ ∫ x, (κ x).real A ∂μ := integral_nonneg fun x => (hf01 x).1
  rw [Measure.real, ← hofReal, ENNReal.toReal_ofReal hnn]

theorem tvMeasure_comp_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ ν : Measure Ω₁) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel Ω₁ Ω₂) [IsMarkovKernel κ] :
    tvMeasure (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ tvMeasure μ ν := by
  apply csSup_le (tvMeasure_set_nonempty (κ ∘ₘ μ) (κ ∘ₘ ν))
  rintro r ⟨A, hA, rfl⟩
  rw [comp_measureReal_eq_integral μ κ hA, comp_measureReal_eq_integral ν κ hA]
  exact abs_integral_sub_le_tvMeasure μ ν ((κ.measurable_coe hA).ennreal_toReal)
    fun x => ⟨measureReal_nonneg,
      (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ⟩

theorem tvMeasure_bind_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ ν : Measure Ω₁) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel Ω₁ Ω₂) [IsMarkovKernel κ] :
    tvMeasure (μ.bind κ) (ν.bind κ) ≤ tvMeasure μ ν :=
  tvMeasure_comp_le μ ν κ

theorem measureRefines_tv_le {M Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {Φ₁ : MeasureObsChannel M Ω₁} {Φ₂ : MeasureObsChannel M Ω₂}
    (h : MeasureRefines Φ₁ Φ₂) (m₁ m₂ : M) :
    tvMeasure (Φ₂.law m₁) (Φ₂.law m₂) ≤ tvMeasure (Φ₁.law m₁) (Φ₁.law m₂) := by
  obtain ⟨κ, hκ, heq⟩ := h
  rw [← heq m₁, ← heq m₂]
  exact tvMeasure_comp_le (Φ₁.law m₁) (Φ₁.law m₂) κ

def MeasureObsEquiv {M Ω : Type*} [MeasurableSpace Ω]
    (Φ : MeasureObsChannel M Ω) (m₁ m₂ : M) : Prop :=
  Φ.law m₁ = Φ.law m₂

def measureObsSetoid {M Ω : Type*} [MeasurableSpace Ω]
    (Φ : MeasureObsChannel M Ω) : Setoid M where
  r := MeasureObsEquiv Φ
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

def MeasureIdentifiableQuotient {M Ω : Type*} [MeasurableSpace Ω]
    (Φ : MeasureObsChannel M Ω) : Type _ :=
  Quotient (measureObsSetoid Φ)

def measureQuotientMap {M Ω : Type*} [MeasurableSpace Ω]
    (Φ : MeasureObsChannel M Ω) : M → MeasureIdentifiableQuotient Φ :=
  Quotient.mk (measureObsSetoid Φ)

theorem measureQuotientMap_eq_iff {M Ω : Type*} [MeasurableSpace Ω]
    (Φ : MeasureObsChannel M Ω) (m₁ m₂ : M) :
    measureQuotientMap Φ m₁ = measureQuotientMap Φ m₂ ↔ MeasureObsEquiv Φ m₁ m₂ :=
  Quotient.eq (r := measureObsSetoid Φ)

def MeasureFiber {M Ω : Type*} [MeasurableSpace Ω]
    (Φ : MeasureObsChannel M Ω) (m : M) : Set M :=
  { m' | Φ.law m' = Φ.law m }

def MeasureSplitsFiber {M Ω : Type*} [MeasurableSpace Ω]
    (Φ : MeasureObsChannel M Ω) (F : Set M) : Prop :=
  ∃ m₁ ∈ F, ∃ m₂ ∈ F, Φ.law m₁ ≠ Φ.law m₂

def MeasureStrictRefines {M Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (Φ₁ : MeasureObsChannel M Ω₁) (Φ₂ : MeasureObsChannel M Ω₂) : Prop :=
  MeasureRefines Φ₁ Φ₂ ∧ ¬ MeasureRefines Φ₂ Φ₁

theorem measureRefines_obsEquiv {M Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {Φ₁ : MeasureObsChannel M Ω₁} {Φ₂ : MeasureObsChannel M Ω₂}
    (h : MeasureRefines Φ₁ Φ₂) {m₁ m₂ : M} (heq : MeasureObsEquiv Φ₁ m₁ m₂) :
    MeasureObsEquiv Φ₂ m₁ m₂ := by
  obtain ⟨κ, _, hκ⟩ := h
  change Φ₂.law m₁ = Φ₂.law m₂
  rw [← hκ m₁, ← hκ m₂, heq]

theorem measureRefines_fiber_subset {M Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {Φ₁ : MeasureObsChannel M Ω₁} {Φ₂ : MeasureObsChannel M Ω₂}
    (h : MeasureRefines Φ₁ Φ₂) (m : M) :
    MeasureFiber Φ₁ m ⊆ MeasureFiber Φ₂ m :=
  fun _ hm' => measureRefines_obsEquiv h hm'

theorem measureRefines_splitsFiber {M Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {Φ₁ : MeasureObsChannel M Ω₁} {Φ₂ : MeasureObsChannel M Ω₂}
    (h : MeasureRefines Φ₁ Φ₂) {F : Set M} (hs : MeasureSplitsFiber Φ₂ F) :
    MeasureSplitsFiber Φ₁ F := by
  obtain ⟨m₁, hm₁, m₂, hm₂, hne⟩ := hs
  exact ⟨m₁, hm₁, m₂, hm₂, fun heq => hne (measureRefines_obsEquiv h heq)⟩

theorem measure_no_garbling_splits_base_fiber {M Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (Φ₀ : MeasureObsChannel M Ω₁) (Ψ : MeasureObsChannel M Ω₂)
    (h : MeasureRefines Φ₀ Ψ) (m₀ : M) :
    ¬ MeasureSplitsFiber Ψ (MeasureFiber Φ₀ m₀) := by
  rintro ⟨m₁, hm₁, m₂, hm₂, hne⟩
  have heq : MeasureObsEquiv Φ₀ m₁ m₂ := hm₁.trans hm₂.symm
  exact hne (measureRefines_obsEquiv h heq)

theorem measure_strictRefinement_of_splits_base_fiber {M Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {Φ₀ : MeasureObsChannel M Ω₁} {Φ : MeasureObsChannel M Ω₂} {F : Set M}
    (href : MeasureRefines Φ Φ₀)
    (hconst : ∀ m₁ ∈ F, ∀ m₂ ∈ F, Φ₀.law m₁ = Φ₀.law m₂)
    (hsplit : MeasureSplitsFiber Φ F) :
    MeasureStrictRefines Φ Φ₀ := by
  refine ⟨href, ?_⟩
  intro hrev
  obtain ⟨m₁, hm₁, m₂, hm₂, hne⟩ := hsplit
  exact hne (measureRefines_obsEquiv hrev (hconst m₁ hm₁ m₂ hm₂))

theorem measureRefines_of_const_law {M Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (Φ : MeasureObsChannel M Ω₁) (Ψ : MeasureObsChannel M Ω₂)
    (μ : Measure Ω₂) [IsProbabilityMeasure μ]
    (hconst : ∀ m, Ψ.law m = μ) :
    MeasureRefines Φ Ψ := by
  refine ⟨Kernel.const Ω₁ μ, inferInstance, fun m => ?_⟩
  rw [Measure.const_comp, measure_univ, one_smul, hconst m]

structure MeasureCandidateLibrary (M Ω₀ : Type*) [MeasurableSpace Ω₀]
    (ι : Type*) [Fintype ι] (Φ₀ : MeasureObsChannel M Ω₀) where
  Space : ι → Type*
  [measSpace : ∀ i, MeasurableSpace (Space i)]
  channel : ∀ i, MeasureObsChannel M (Space i)
  refines : ∀ i, MeasureRefines (channel i) Φ₀
  cost : ι → ℝ
  cost_nonneg : ∀ i, 0 ≤ cost i

attribute [instance] MeasureCandidateLibrary.measSpace

theorem measureNextMeasurementOracle_splits_fiber {M Ω₀ ι : Type*}
    [MeasurableSpace Ω₀] [Fintype ι]
    {Φ₀ : MeasureObsChannel M Ω₀} (lib : MeasureCandidateLibrary M Ω₀ ι Φ₀)
    (F : Set M) (hconst : ∀ m₁ ∈ F, ∀ m₂ ∈ F, Φ₀.law m₁ = Φ₀.law m₂)
    (hex : ∃ i₀ : ι, MeasureSplitsFiber (lib.channel i₀) F) :
    ∃ iStar : ι,
      MeasureStrictRefines (lib.channel iStar) Φ₀ ∧
      MeasureSplitsFiber (lib.channel iStar) F ∧
      ∀ j : ι, MeasureSplitsFiber (lib.channel j) F → lib.cost iStar ≤ lib.cost j := by
  classical
  let S : Finset ι := Finset.univ.filter fun i => MeasureSplitsFiber (lib.channel i) F
  obtain ⟨i₀, hi₀⟩ := hex
  have hne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  obtain ⟨iStar, hiStarS, hmin⟩ := S.exists_min_image lib.cost hne
  have hsplit : MeasureSplitsFiber (lib.channel iStar) F := (Finset.mem_filter.mp hiStarS).2
  refine ⟨iStar,
    measure_strictRefinement_of_splits_base_fiber (lib.refines iStar) hconst hsplit,
    hsplit,
    fun j hj => hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩

theorem measureNextMeasurementOracle_splits_base_fiber {M Ω₀ ι : Type*}
    [MeasurableSpace Ω₀] [Fintype ι]
    {Φ₀ : MeasureObsChannel M Ω₀} (lib : MeasureCandidateLibrary M Ω₀ ι Φ₀) (m₀ : M)
    (hex : ∃ i₀ : ι, MeasureSplitsFiber (lib.channel i₀) (MeasureFiber Φ₀ m₀)) :
    ∃ iStar : ι,
      MeasureStrictRefines (lib.channel iStar) Φ₀ ∧
      MeasureSplitsFiber (lib.channel iStar) (MeasureFiber Φ₀ m₀) ∧
      ∀ j : ι, MeasureSplitsFiber (lib.channel j) (MeasureFiber Φ₀ m₀) →
        lib.cost iStar ≤ lib.cost j :=
  measureNextMeasurementOracle_splits_fiber lib (MeasureFiber Φ₀ m₀)
    (fun _ hm₁ _ hm₂ => hm₁.trans hm₂.symm) hex

noncomputable def lawToMeasure {X : Type*} [Fintype X] [MeasurableSpace X]
    (P : Law X) : Measure X :=
  ∑ x : X, ENNReal.ofReal (P.mass x) • Measure.dirac x

instance lawToMeasure_isProbabilityMeasure {X : Type*} [Fintype X] [MeasurableSpace X]
    (P : Law X) : IsProbabilityMeasure (lawToMeasure P) where
  measure_univ := by
    unfold lawToMeasure
    rw [Measure.finsetSum_apply]
    simp_rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => P.nonneg x), P.total, ENNReal.ofReal_one]

theorem lawToMeasure_apply_singleton {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Law X) (x : X) :
    lawToMeasure P {x} = ENNReal.ofReal (P.mass x) := by
  classical
  unfold lawToMeasure
  rw [Measure.finsetSum_apply]
  simp_rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply _ {x},
    Set.indicator_singleton, Pi.single_apply]
  simp

theorem lawToMeasure_real_singleton {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Law X) (x : X) :
    (lawToMeasure P).real {x} = P.mass x := by
  rw [Measure.real, lawToMeasure_apply_singleton, ENNReal.toReal_ofReal (P.nonneg x)]

theorem lawToMeasure_real_apply {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Law X) (A : Set X) :
    (lawToMeasure P).real A = ∑ x : X, P.mass x * A.indicator (fun _ => (1 : ℝ)) x := by
  have hA : MeasurableSet A := A.toFinite.measurableSet
  have hmeas : lawToMeasure P A =
      ENNReal.ofReal (∑ x : X, P.mass x * A.indicator (fun _ => (1 : ℝ)) x) := by
    unfold lawToMeasure
    rw [Measure.finsetSum_apply]
    rw [ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro x _
      rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
      by_cases hx : x ∈ A
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    · intro x _
      by_cases hx : x ∈ A
      · simp [Set.indicator_of_mem hx, P.nonneg x]
      · simp [Set.indicator_of_notMem hx]
  have hnn : 0 ≤ ∑ x : X, P.mass x * A.indicator (fun _ => (1 : ℝ)) x := by
    apply Finset.sum_nonneg
    intro x _
    by_cases hx : x ∈ A
    · simp [Set.indicator_of_mem hx, P.nonneg x]
    · simp [Set.indicator_of_notMem hx]
  rw [Measure.real, hmeas, ENNReal.toReal_ofReal hnn]

theorem lawToMeasure_injective {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] :
    Function.Injective (lawToMeasure (X := X)) := by
  intro P Q h
  apply law_ext
  intro x
  rw [← lawToMeasure_real_singleton P x, ← lawToMeasure_real_singleton Q x, h]

noncomputable def ObsChannel.toMeasureChannel {M X : Type*} [Fintype X] [MeasurableSpace X]
    (Φ : ObsChannel M X) : MeasureObsChannel M X where
  law := fun m => lawToMeasure (Φ.law m)
  isProb := fun m => lawToMeasure_isProbabilityMeasure (Φ.law m)

theorem tvMeasure_lawToMeasure_eq {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P Q : Law X) :
    tvMeasure (lawToMeasure P) (lawToMeasure Q) = totalVariation P Q := by
  apply le_antisymm
  · apply csSup_le (tvMeasure_set_nonempty (lawToMeasure P) (lawToMeasure Q))
    rintro r ⟨A, _, rfl⟩
    rw [lawToMeasure_real_apply P A, lawToMeasure_real_apply Q A]
    refine rejection_difference_le P Q (A.indicator fun _ => (1 : ℝ)) fun x => ?_
    by_cases hx : x ∈ A
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  · let A : Set X := { x : X | Q.mass x < P.mass x }
    have hA : MeasurableSet A := A.toFinite.measurableSet
    have hsum_diff : ∑ x : X, (P.mass x - Q.mass x) = 0 := by
      rw [Finset.sum_sub_distrib, P.total, Q.total, sub_self]
    have hpt : ∀ x : X,
        2 * ((P.mass x - Q.mass x) * A.indicator (fun _ => (1 : ℝ)) x) =
        |P.mass x - Q.mass x| + (P.mass x - Q.mass x) := by
      intro x
      by_cases hx : Q.mass x < P.mass x
      · have hmem : x ∈ A := hx
        rw [Set.indicator_of_mem hmem, abs_of_pos (sub_pos.mpr hx)]
        ring
      · have hnot : x ∉ A := hx
        rw [Set.indicator_of_notMem hnot,
          abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt hx))]
        ring
    have hdiff : (lawToMeasure P).real A - (lawToMeasure Q).real A = totalVariation P Q := by
      rw [lawToMeasure_real_apply P A, lawToMeasure_real_apply Q A, ← Finset.sum_sub_distrib]
      have h2 : 2 * ∑ x : X,
          (P.mass x * A.indicator (fun _ => (1 : ℝ)) x -
            Q.mass x * A.indicator (fun _ => (1 : ℝ)) x) =
          ∑ x : X, |P.mass x - Q.mass x| := by
        rw [Finset.mul_sum]
        have hrew : ∀ x : X,
            2 * (P.mass x * A.indicator (fun _ => (1 : ℝ)) x -
              Q.mass x * A.indicator (fun _ => (1 : ℝ)) x) =
            |P.mass x - Q.mass x| + (P.mass x - Q.mass x) := by
          intro x
          rw [← sub_mul]
          exact hpt x
        simp_rw [hrew]
        rw [Finset.sum_add_distrib, hsum_diff, add_zero]
      unfold totalVariation
      linarith
    calc
      totalVariation P Q
          = |(lawToMeasure P).real A - (lawToMeasure Q).real A| := by
            rw [hdiff, abs_of_nonneg (totalVariation_nonneg P Q)]
      _ ≤ tvMeasure (lawToMeasure P) (lawToMeasure Q) :=
            abs_measureReal_sub_le_tvMeasure (lawToMeasure P) (lawToMeasure Q) hA

theorem obsEquiv_iff_measureObsEquiv {M X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (Φ : ObsChannel M X) (m₁ m₂ : M) :
    ObsEquiv Φ m₁ m₂ ↔ MeasureObsEquiv Φ.toMeasureChannel m₁ m₂ :=
  lawToMeasure_injective.eq_iff.symm

theorem fiber_eq_measureFiber {M X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (Φ : ObsChannel M X) (m : M) :
    Fiber Φ m = MeasureFiber Φ.toMeasureChannel m := by
  ext m'
  exact obsEquiv_iff_measureObsEquiv Φ m' m

theorem splitsFiber_iff_measureSplitsFiber {M X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (Φ : ObsChannel M X) (F : Set M) :
    SplitsFiber Φ F ↔ MeasureSplitsFiber Φ.toMeasureChannel F := by
  constructor <;> rintro ⟨m₁, hm₁, m₂, hm₂, hne⟩
  · exact ⟨m₁, hm₁, m₂, hm₂, fun h => hne (lawToMeasure_injective h)⟩
  · exact ⟨m₁, hm₁, m₂, hm₂, fun h => hne (congrArg lawToMeasure h)⟩

noncomputable def kernelOfStochastic {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    (K : X → Law Y) : Kernel X Y where
  toFun := fun x => lawToMeasure (K x)
  measurable' := fun _ _ => (Set.toFinite _).measurableSet

instance kernelOfStochastic_isMarkovKernel {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    (K : X → Law Y) : IsMarkovKernel (kernelOfStochastic K) where
  isProbabilityMeasure := fun x => lawToMeasure_isProbabilityMeasure (K x)

noncomputable def stochasticOfKernel {X Y : Type*} [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (κ : Kernel X Y) [IsMarkovKernel κ] : X → Law Y :=
  fun x =>
    { mass := fun y => (κ x).real {y}
      nonneg := fun _ => measureReal_nonneg
      total := by
        have hdisj :
            ((Finset.univ : Finset Y) : Set Y).PairwiseDisjoint (fun y : Y => ({y} : Set Y)) :=
          fun a _ b _ hab => Set.disjoint_singleton.mpr hab
        have hsum : ∑ y : Y, (κ x).real {y} = (κ x).real (⋃ y ∈ (Finset.univ : Finset Y), {y}) :=
          (measureReal_biUnion_finset hdisj fun y _ => measurableSet_singleton y).symm
        rw [hsum]
        have huniv : (⋃ y ∈ (Finset.univ : Finset Y), ({y} : Set Y)) = Set.univ := by
          ext y; simp
        rw [huniv, probReal_univ] }

theorem lawToMeasure_stochasticOfKernel {X Y : Type*} [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (κ : Kernel X Y) [IsMarkovKernel κ] (x : X) :
    lawToMeasure (stochasticOfKernel κ x) = κ x := by
  refine Measure.ext_of_singleton fun y => ?_
  rw [lawToMeasure_apply_singleton]
  exact ENNReal.ofReal_toReal (measure_ne_top (κ x) {y})

theorem comp_lawToMeasure_eq_lawToMeasure_pushforward {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Law X) (K : X → Law Y) :
    kernelOfStochastic K ∘ₘ lawToMeasure P = lawToMeasure (pushforward P K) := by
  refine Measure.ext_of_singleton fun y => ?_
  rw [Measure.comp_eq_sum_of_countable, Measure.sum_fintype, Measure.finsetSum_apply]
  simp_rw [Measure.smul_apply, smul_eq_mul, lawToMeasure_apply_singleton]
  change (∑ x : X, ENNReal.ofReal (P.mass x) * lawToMeasure (K x) {y}) =
    ENNReal.ofReal (∑ x : X, P.mass x * (K x).mass y)
  simp_rw [lawToMeasure_apply_singleton,
    ← ENNReal.ofReal_mul (P.nonneg _)]
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (P.nonneg x) ((K x).nonneg y)]

theorem refines_iff_measureRefines {M X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (Φ₁ : ObsChannel M X) (Φ₂ : ObsChannel M Y) :
    Refines Φ₁ Φ₂ ↔ MeasureRefines Φ₁.toMeasureChannel Φ₂.toMeasureChannel := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨kernelOfStochastic K, inferInstance, fun m => ?_⟩
    change kernelOfStochastic K ∘ₘ lawToMeasure (Φ₁.law m) = lawToMeasure (Φ₂.law m)
    rw [comp_lawToMeasure_eq_lawToMeasure_pushforward, hK m]
  · rintro ⟨κ, hκ, hcomp⟩
    refine ⟨stochasticOfKernel κ, fun m => ?_⟩
    apply lawToMeasure_injective
    rw [← comp_lawToMeasure_eq_lawToMeasure_pushforward]
    have hkeq : kernelOfStochastic (stochasticOfKernel κ) = κ := by
      ext x : 1
      exact lawToMeasure_stochasticOfKernel κ x
    rw [hkeq]
    exact hcomp m

end Rhone.Statistics.ObservationChannel
