/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Statistics.VariableSizeSfs

/-! # The topology contribution to three-sample branch exposures -/

@[expose] public section
namespace Rhone.Statistics

open Coalescent Finset MarkovChain MeasureTheory
open scoped NNReal

/-- Source: kingman1982, sec. 1; fu1995, eq. (1). -/
theorem sfsBlockCount_three_at_three_lineages
    (π : Finpartition (univ : Finset (Fin 3))) (h : π.parts.card = 3) :
    sfsBlockCount 3 1 π = 3 ∧ sfsBlockCount 3 2 π = 0 := by
  classical
  obtain ⟨B, C, D, hBC, hBD, hCD, hp⟩ := card_eq_three.mp h
  have hB : B ∈ π.parts := by rw [hp]; simp
  have hC : C ∈ π.parts := by rw [hp]; simp
  have hD : D ∈ π.parts := by rw [hp]; simp
  have hBp := card_pos.mpr (π.nonempty_of_mem_parts hB)
  have hCp := card_pos.mpr (π.nonempty_of_mem_parts hC)
  have hDp := card_pos.mpr (π.nonempty_of_mem_parts hD)
  have hs := π.sum_card_parts
  rw [hp, sum_insert (by simp [hBC, hBD]), sum_pair hCD, card_univ, Fintype.card_fin] at hs
  have hB₁ : B.card = 1 := by omega
  have hC₁ : C.card = 1 := by omega
  have hD₁ : D.card = 1 := by omega
  unfold sfsBlockCount
  rw [hp]
  simp only [sum_insert (by simp [hBC, hBD] : B ∉ ({C, D} : Finset (Finset (Fin 3)))),
    sum_pair hCD, hB₁, hC₁, hD₁]
  norm_num

/-- Source: kingman1982, sec. 1; fu1995, eq. (1). -/
theorem sfsBlockCount_three_at_two_lineages
    (π : Finpartition (univ : Finset (Fin 3))) (h : π.parts.card = 2) :
    sfsBlockCount 3 1 π = 1 ∧ sfsBlockCount 3 2 π = 1 := by
  classical
  obtain ⟨B, C, hBC, hp⟩ := card_eq_two.mp h
  have hB : B ∈ π.parts := by rw [hp]; simp
  have hC : C ∈ π.parts := by rw [hp]; simp
  have hBp := card_pos.mpr (π.nonempty_of_mem_parts hB)
  have hCp := card_pos.mpr (π.nonempty_of_mem_parts hC)
  have hs := π.sum_card_parts
  rw [hp, sum_pair hBC, card_univ, Fintype.card_fin] at hs
  unfold sfsBlockCount
  simp only [hp, sum_pair hBC]
  rcases (show B.card = 1 ∧ C.card = 2 ∨ B.card = 2 ∧ C.card = 1 by omega) with
    ⟨hB₁, hC₂⟩ | ⟨hB₂, hC₁⟩
  · norm_num [hB₁, hC₂]
  · norm_num [hB₂, hC₁]

private theorem ae_three_partition_card {ν : ℝ → ℝ} (hν : IsSizeFunction ν) :
    ∀ᵐ q ∂variableSizeLaw 3 ν, (q.1 0).parts.card = 3 ∧ (q.1 1).parts.card = 2 := by
  have hm (k : ℕ) : Measurable (fun q : VariableSizePath 3 => (q.1 k).parts.card) :=
    (Measurable.of_discrete
      (f := fun π : Finpartition (univ : Finset (Fin 3)) => π.parts.card)).comp
      ((measurable_pi_apply k).comp measurable_fst)
  have hmeas :
      MeasurableSet {q : VariableSizePath 3 | (q.1 0).parts.card = 3 ∧ (q.1 1).parts.card = 2} :=
    (measurableSet_eq_fun (hm 0) measurable_const).inter
      (measurableSet_eq_fun (hm 1) measurable_const)
  rw [variableSizeLaw, ae_map_iff (measurable_variableSizePath 3 hν).aemeasurable hmeas]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (partition_path_countdown_general 3)]
    with p hp
  exact ⟨hp 0, hp 1⟩

/-- Source: kingman1982, sec. 1; griffiths_tavare1994, sec. 2; fu1995, eq. (1). -/
theorem ae_variableSizeThreeSfs_exposures {ν : ℝ → ℝ} (hν : IsSizeFunction ν) (θ : ℝ≥0) :
    ∀ᵐ q ∂variableSizeLaw 3 ν,
      (∑ b : KingmanMutationBranch 3,
        (if b.2.card = 1 then (1 : ℝ) else 0) * variableSizeBranchMutationRate 3 θ q b) =
          (θ : ℝ) / 2 * (3 * q.2 1 + (q.2 2 - q.2 1)) ∧
      (∑ b : KingmanMutationBranch 3,
        (if b.2.card = 2 then (1 : ℝ) else 0) * variableSizeBranchMutationRate 3 θ q b) =
          (θ : ℝ) / 2 * (q.2 2 - q.2 1) := by
  filter_upwards [ae_three_partition_card hν, ae_variableSizeLaw_zero 3 hν,
    ae_variableSizeLaw_mono 3 hν] with q hcard hzero hmono
  obtain ⟨hc₁, hc₂⟩ := hcard
  obtain ⟨h₁, h₂⟩ := sfsBlockCount_three_at_three_lineages _ hc₁
  obtain ⟨h₃, h₄⟩ := sfsBlockCount_three_at_two_lineages _ hc₂
  have hs₁ : 0 ≤ (θ : ℝ) / 2 * (q.2 1 - q.2 0) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (hmono 0 (by decide)))
  have hs₂ : 0 ≤ (θ : ℝ) / 2 * (q.2 2 - q.2 1) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (hmono 1 (by decide)))
  simp only [sum_variableSizeBranchMutationRate_sfs]
  let W (i : ℕ) (m : Fin 2) :=
    (if 1 < (q.1 m.val).parts.card then sfsBlockCount 3 i (q.1 m.val) else 0) *
      max 0 ((θ : ℝ) / 2 * (q.2 (m.val + 1) - q.2 m.val))
  change (∑ m : Fin 2, W 1 m) = (θ : ℝ) / 2 * (3 * q.2 1 + (q.2 2 - q.2 1)) ∧
    (∑ m : Fin 2, W 2 m) = (θ : ℝ) / 2 * (q.2 2 - q.2 1)
  simp only [Fin.sum_univ_two]
  change (if 1 < (q.1 0).parts.card then sfsBlockCount 3 1 (q.1 0) else 0) *
      max 0 ((θ : ℝ) / 2 * (q.2 1 - q.2 0)) +
    (if 1 < (q.1 1).parts.card then sfsBlockCount 3 1 (q.1 1) else 0) *
      max 0 ((θ : ℝ) / 2 * (q.2 2 - q.2 1)) =
      (θ : ℝ) / 2 * (3 * q.2 1 + (q.2 2 - q.2 1)) ∧
    (if 1 < (q.1 0).parts.card then sfsBlockCount 3 2 (q.1 0) else 0) *
      max 0 ((θ : ℝ) / 2 * (q.2 1 - q.2 0)) +
    (if 1 < (q.1 1).parts.card then sfsBlockCount 3 2 (q.1 1) else 0) *
      max 0 ((θ : ℝ) / 2 * (q.2 2 - q.2 1)) = (θ : ℝ) / 2 * (q.2 2 - q.2 1)
  rw [max_eq_right hs₁, max_eq_right hs₂, hzero, hc₁, hc₂, h₁, h₂, h₃, h₄]
  constructor
  · norm_num
    ring
  · norm_num

/-- Source: kingman1982, sec. 1; griffiths_tavare1994, sec. 2. -/
theorem variableSizeLaw_three_clock_pair {ν : ℝ → ℝ} (hν : IsSizeFunction ν) :
    (variableSizeLaw 3 ν).map (fun q => (q.2 1, q.2 2)) =
      clockLaw.map (fun e =>
        (cumIntensityInv ν (e 0 / 3), cumIntensityInv ν (e 0 / 3 + e 1))) := by
  classical
  let f (e : ℕ → ℝ) := (cumIntensityInv ν (e 0 / 3), cumIntensityInv ν (e 0 / 3 + e 1))
  have hf : Measurable f :=
    hν.measurable_cumIntensityInv.comp (by fun_prop) |>.prodMk
      (hν.measurable_cumIntensityInv.comp (by fun_prop))
  rw [variableSizeLaw, Measure.map_map (by fun_prop) (measurable_variableSizePath 3 hν)]
  calc
    _ = ((partitionChain (Fin 3)).jumpHoldLaw ⊥).map (f ∘ Prod.snd) := by
      apply Measure.map_congr
      filter_upwards [ae_jumpTime_eq_clockTime 3] with p hp
      change (cumIntensityInv ν ((partitionChain (Fin 3)).jumpTime p 1),
        cumIntensityInv ν ((partitionChain (Fin 3)).jumpTime p 2)) = f p.2
      rw [hp 1 (by decide), hp 2 (by decide)]
      have h₁ : kingmanClockTime 3 p.2 1 = p.2 0 / 3 := by
        norm_num [kingmanClockTime, coalRate, sum_range_succ]
      have h₂ : kingmanClockTime 3 p.2 2 = p.2 0 / 3 + p.2 1 := by
        norm_num [kingmanClockTime, coalRate, sum_range_succ]
      rw [h₁, h₂]
    _ = _ := by
      rw [← Measure.map_map hf measurable_snd, RateChain.jumpHoldLaw, Measure.map_snd_prod]
      simp [f]

end Rhone.Statistics
