/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Skorokhod.SeparatedMeshCompactness
public import Rhone.MarkovChain.JumpProcesses.FiniteArrivalEvaluation
public import Rhone.Probability.Skorokhod.LogClockComplete
public import Rhone.MarkovChain.PathConvergence.SkorokhodLogClockEquivalence
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Compact containment and separated oscillation meshes -/

@[expose] public section

namespace Rhone.MarkovChain
open External.RandomTrees.Skorokhod Filter Topology MeasureTheory
open scoped ENNReal

def TimeMeshControlsOscillation {T : ℝ} {E : Type*} [MetricSpace E] {n : ℕ}
    (a : StrictTimeMesh n T) (p : D T E) (ε : ℝ) : Prop :=
  ∀ (t : Set.Icc (0 : ℝ) T) (j : Fin (n+2)), a.val j ≤ t →
    (∀ i, j < i → t < a.val i) → dist (p t) (p (a.val j)) ≤ ε

def separatedMeshOscillationBound {T : ℝ} {E : Type*} [MetricSpace E]
    (p : D T E) (δ ε : ℝ) : Prop :=
  ∃ n : ℕ, ∃ a : StrictTimeMesh n T,
    (∀ i j, i < j → (a.val i : ℝ) + δ ≤ (a.val j : ℝ)) ∧
    TimeMeshControlsOscillation a p ε

theorem separatedTimeMesh_index_le_floor {T δ : ℝ} {n : ℕ} (hδ : 0 < δ)
    (a : StrictTimeMesh n T)
    (hs : ∀ i j, i < j → (a.val i : ℝ) + δ ≤ (a.val j : ℝ)) :
    n ≤ ⌊T / δ⌋₊ := by
  have h (i : Fin (n+2)) : (i.val : ℝ) * δ ≤ a.val i := by
    induction i using Fin.induction with
    | zero => simpa using (a.val 0).property.1
    | succ i ih =>
      simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      have hh := hs i.castSucc i.succ Fin.castSucc_lt_succ
      change (i.val : ℝ) * δ ≤ (a.val i.castSucc : ℝ) at ih
      linarith
  have hh := h (Fin.last (n+1))
  rw [a.property.2.2] at hh
  have hle : (n : ℝ) ≤ T / δ := by
    apply (le_div_iff₀ hδ).2
    have hk : (n : ℝ) ≤ ((Fin.last (n+1)).val : ℝ) := by simp
    exact (mul_le_mul_of_nonneg_right hk hδ.le).trans hh
  exact Nat.le_floor hle

theorem timeMeshPath_approx_of_controlsOscillation {T : ℝ} {E : Type*} [MetricSpace E]
    {n : ℕ} (a : StrictTimeMesh n T) (p : D T E) {ε : ℝ}
    (h : TimeMeshControlsOscillation a p ε) :
    ∀ t, dist (p t) (timeMeshPath a (fun i => p (a.val i)) t) ≤ ε := by
  intro t
  change dist (p t) (timeMeshStep a.val a.property.2.1 (fun i => p (a.val i)) t) ≤ ε
  let A := Finset.univ.filter fun i => a.val i ≤ t
  have hA : A.Nonempty :=
    ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.property.2.1.le.trans t.property.1⟩⟩
  let j := A.max' hA
  have hj : j ∈ A := Finset.max'_mem A hA
  have hj₀ : a.val j ≤ t := (Finset.mem_filter.mp hj).2
  have hj₁ : ∀ i, j < i → t < a.val i := by
    intro i hi
    by_contra! ht
    have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩
    exact hi.not_ge (Finset.le_max' A i hiA)
  rw [timeMeshStep_eq_of_rank _ _ _ _ _ hj₀ hj₁]
  exact h t j hj₀ hj₁

theorem compactJ1LogDist_le_of_uniform_stateBound {T : ℝ} {E : Type*} [MetricSpace E]
    (p q : D T E) {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ t, dist (p t) (q t) ≤ ε) :
    compactJ1LogDist p q ≤ ε := by
  apply CompactJ1LogBudget.logDist_le
  refine ⟨hε,OrderIso.refl _,fun _ => by simpa using hε,?_ ,h⟩
  intro x y hxy
  have hn : 0 ≤ (y : ℝ) - x := sub_nonneg.mpr hxy
  have hlo := Real.exp_le_exp.mpr (neg_nonpos.mpr hε : -ε ≤ 0)
  have hup := Real.exp_le_exp.mpr hε
  simpa only [Real.exp_zero,one_mul,OrderIso.refl_apply] using
    And.intro (mul_le_mul_of_nonneg_right hlo hn) (mul_le_mul_of_nonneg_right hup hn)

theorem isCompact_closure_of_compactContainment_separatedMeshOscillation
    {T : ℝ} {E : Type*} [MetricSpace E] [CompleteSpace E]
    (hT : 0 ≤ T) (F : Set (D T E)) {B : Set E} (hB : IsCompact B)
    (hcontain : ∀ p ∈ F, ∀ t, p t ∈ B)
    (hmesh : ∀ ε > 0, ∃ δ > 0, ∀ p ∈ F, separatedMeshOscillationBound p δ ε) :
    IsCompact (closure F) := by
  let M : MetricSpace (D T E) := compactJ1LogMetric hT
  have htop := compactJ1LogMetric_topology (E := E) hT
  have hTot : @TotallyBounded _ M.toPseudoMetricSpace.toUniformSpace F := by
    apply (@Metric.totallyBounded_iff _ M.toPseudoMetricSpace F).mpr
    intro ε hε
    obtain ⟨δ,hδ,hm⟩ := hmesh (ε/3) (by positivity)
    let A := {q : D T E | ∃ n ≤ ⌊T / δ⌋₊, ∃ a : StrictTimeMesh n T,
      ∃ z : Fin (n+2) → E, (∀ i, z i ∈ B) ∧
      (∀ i j, i < j → (a.val i : ℝ) + δ ≤ (a.val j : ℝ)) ∧ q = timeMeshPath a z}
    have hc : @IsCompact (D T E) (External.RandomTrees.Skorokhod.instMetricSpace (T := T) (E := E)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace A := isCompact_separated_timeMeshPaths_of_isCompact hδ _ hB
    have hc' : @IsCompact _ M.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace A := by
      rw [htop]
      exact hc
    have htotA := @IsCompact.totallyBounded _ M.toPseudoMetricSpace.toUniformSpace _ hc'
    obtain ⟨s,hs,hcover⟩ := (@Metric.totallyBounded_iff _ M.toPseudoMetricSpace A).mp htotA
      (ε/3) (by positivity)
    refine ⟨s,hs,fun p hp => ?_⟩
    obtain ⟨n,a,ha,hosc⟩ := hm p hp
    let z : Fin (n+2) → E := fun i => p (a.val i)
    let q := timeMeshPath a z
    have hq : q ∈ A := ⟨n,separatedTimeMesh_index_le_floor hδ a ha,a,z,
      fun i => hcontain p hp (a.val i),ha,rfl⟩
    obtain ⟨r,hr,hqr⟩ := Set.mem_iUnion₂.mp (hcover hq)
    have hpq := compactJ1LogDist_le_of_uniform_stateBound p q (by positivity : 0 ≤ ε/3)
      (timeMeshPath_approx_of_controlsOscillation a p hosc)
    have htri := @dist_triangle _ M.toPseudoMetricSpace p q r
    change compactJ1LogDist p r ≤ compactJ1LogDist p q + compactJ1LogDist q r at htri
    have hqr' : compactJ1LogDist q r < ε/3 := hqr
    exact Set.mem_iUnion₂.mpr ⟨r,hr,show compactJ1LogDist p r < ε by linarith⟩
  have hC := @completeSpace_compactJ1LogMetric T E _ _ hT
  have hc : @IsCompact _ M.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (@closure _ M.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace F) := by
    let : UniformSpace (D T E) := M.toPseudoMetricSpace.toUniformSpace
    let : CompleteSpace (D T E) := hC
    exact hTot.closure.isCompact_of_isClosed isClosed_closure
  rw [htop] at hc
  exact hc

theorem exists_compact_of_compactContainment_separatedMeshOscillation
    {T : ℝ} {E Ω : Type*} [MetricSpace E] [CompleteSpace E] [MeasurableSpace Ω]
    (hT : 0 ≤ T) (R : Ω → D T E) (M : Set (Measure Ω))
    (hcontain : ∀ η : ℝ≥0∞, 0 < η → ∃ B : Set E, IsCompact B ∧
      ∀ μ ∈ M, μ {ω | ∀ t, R ω t ∈ B}ᶜ ≤ η)
    (hmesh : ∀ ε > 0, ∀ η : ℝ≥0∞, 0 < η → ∃ δ > 0,
      ∀ μ ∈ M, μ {ω | separatedMeshOscillationBound (R ω) δ ε}ᶜ ≤ η)
    (η : ℝ≥0∞) (hη : 0 < η) :
    ∃ K : Set (D T E), IsCompact K ∧ ∀ μ ∈ M, μ (R ⁻¹' K)ᶜ ≤ η := by
  classical
  let r : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  have hr : 0 < r := by simp [r]
  let ζ := min η 1
  have hζ : 0 < ζ := lt_min hη zero_lt_one
  let b (n : ℕ) := ζ * (r ^ n * (r * r))
  have hb (n : ℕ) : 0 < b n := by positivity
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  obtain ⟨B,hB,hBC⟩ := hcontain (ζ*r) (by positivity)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  choose δ hδ hδM using fun n => hmesh (e n) (he n) (b n) (hb n)
  let A := {p : D T E | ∀ t, p t ∈ B}
  let G (n : ℕ) := {p : D T E | separatedMeshOscillationBound p (δ n) (e n)}
  let F := A ∩ ⋂ n, G n
  have hc : IsCompact (closure F) := by
    apply isCompact_closure_of_compactContainment_separatedMeshOscillation hT F hB
      (fun p hp => hp.1)
    intro ε hε
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
    refine ⟨δ n,hδ n,fun p hp => ?_⟩
    obtain ⟨j,a,ha,hap⟩ := Set.mem_iInter.mp hp.2 n
    exact ⟨j,a,ha,fun t i hi hj => (hap t i hi hj).trans hn.le⟩
  refine ⟨closure F,hc,fun μ hμ => ?_⟩
  have hF : (R ⁻¹' F)ᶜ = (R ⁻¹' A)ᶜ ∪ ⋃ n, (R ⁻¹' G n)ᶜ := by
    change (R ⁻¹' (A ∩ ⋂ n, G n))ᶜ = (R ⁻¹' A)ᶜ ∪ ⋃ n, (R ⁻¹' G n)ᶜ
    rw [Set.preimage_inter,Set.preimage_iInter,Set.compl_inter,Set.compl_iInter]
  have hsum : ∑' n, b n = ζ * r := by
    have hh : r * 2 = 1 := ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
    calc
      _ = (ζ * (r*r)) * ∑' n : ℕ, r^n := by
        rw [← ENNReal.tsum_mul_left]
        congr 1
        funext n
        dsimp [b]
        ac_rfl
      _ = (ζ * (r*r)) * 2 := by rw [ENNReal.tsum_geometric_two]
      _ = ζ * r := by rw [mul_assoc, mul_assoc,hh,mul_one]
  have ht : ζ*r + ζ*r = ζ := by
    rw [← mul_add]
    have hh : r+r = 1 := (mul_two r).symm.trans (ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top)
    rw [hh,mul_one]
  calc
    μ (R ⁻¹' closure F)ᶜ ≤ μ (R ⁻¹' F)ᶜ := measure_mono
      (Set.compl_subset_compl.2 (Set.preimage_mono subset_closure))
    _ = μ ((R ⁻¹' A)ᶜ ∪ ⋃ n, (R ⁻¹' G n)ᶜ) := by rw [hF]
    _ ≤ μ (R ⁻¹' A)ᶜ + μ (⋃ n, (R ⁻¹' G n)ᶜ) := measure_union_le _ _
    _ ≤ ζ*r + ∑' n, b n := add_le_add (hBC μ hμ)
      ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n => hδM n μ hμ))
    _ = ζ := by rw [hsum,ht]
    _ ≤ η := min_le_left _ _

theorem isTightMeasureSet_of_compactContainment_separatedMeshOscillation
    {T : ℝ} {E : Type*} [MetricSpace E] [CompleteSpace E] [MeasurableSpace (D T E)]
    (hT : 0 ≤ T) (M : Set (Measure (D T E)))
    (hcontain : ∀ η : ℝ≥0∞, 0 < η → ∃ B : Set E, IsCompact B ∧
      ∀ μ ∈ M, μ {p : D T E | ∀ t, p t ∈ B}ᶜ ≤ η)
    (hmesh : ∀ ε > 0, ∀ η : ℝ≥0∞, 0 < η → ∃ δ > 0,
      ∀ μ ∈ M, μ {p | separatedMeshOscillationBound p δ ε}ᶜ ≤ η) :
    IsTightMeasureSet M := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro η hη
  simpa only [Set.preimage_id_eq,id_eq] using
    exists_compact_of_compactContainment_separatedMeshOscillation hT id M hcontain hmesh η hη

end Rhone.MarkovChain
