/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.VariableSizeSfsReduction
public import Rhone.Coalescent.KingmanFiniteRewards
public import Rhone.Coalescent.Lambda.StarSemigroup
public import Rhone.MarkovChain.Trajectory

/-! # Instantaneous neutral spectrum from the Kingman partition semigroup -/

@[expose] public section

namespace Rhone.Statistics

open Coalescent Finset MeasureTheory MarkovChain Matrix
open scoped NNReal

private abbrev Partition (n : ℕ) := Finpartition (univ : Finset (Fin n))

private noncomputable def jumpLevel (n : ℕ) :
    Matrix (Fin (n + 1)) (Partition n) ℝ :=
  Matrix.of fun k π => (partitionChain (Fin n)).jumpChain.stepN (n - k.val) ⊥ π

private theorem jumpLevel_zero_of_card_ne (n : ℕ) (k : Fin (n + 1)) (π : Partition n)
    (h : π.parts.card ≠ max k.val (min n 1)) : jumpLevel n k π = 0 := by
  unfold jumpLevel
  rw [Matrix.of_apply, ← FinChain.pathLaw_real_eval]
  have he : ∀ᵐ ω ∂(partitionChain (Fin n)).jumpChain.pathLaw ⊥, ω (n - k.val) ≠ π := by
    filter_upwards [partition_path_countdown_general n] with ω hω heq
    apply h
    rw [← heq, hω, Nat.sub_sub_self k.is_le]
  have hz : (partitionChain (Fin n)).jumpChain.pathLaw ⊥
      {ω | ω (n - k.val) = π} = 0 := measure_eq_zero_iff_ae_notMem.mpr he
  rw [measureReal_def, hz, ENNReal.toReal_zero]

private theorem rate_mul_jumpChain_sub {S : Type*} [Fintype S] [DecidableEq S]
    (R : RateChain S) (x y : S) :
    R.Q x y = R.rate x * (R.jumpChain.P x y - if x = y then 1 else 0) := by
  rw [RateChain.jumpChain_P, RateChain.jumpMatrix]
  by_cases hx : R.rate x = 0
  · simp only [hx, ↓reduceIte, zero_mul]
    by_cases hxy : x = y
    · subst y
      simpa only [RateChain.rate, neg_eq_zero] using hx
    · have hr := R.rate_eq_sum x
      have hle : R.Q x y ≤ R.rate x := by
        rw [hr]
        apply single_le_sum (fun z hz => R.off_diag_nonneg x z (mem_erase.mp hz).1.symm)
        exact mem_erase.mpr ⟨Ne.symm hxy, mem_univ _⟩
      exact le_antisymm (hx ▸ hle) (R.off_diag_nonneg x y hxy)
  · by_cases hxy : x = y
    · subst y
      have hq : R.Q x x ≠ 0 := fun hz => hx (by simp [RateChain.rate, hz])
      simp [RateChain.rate, hq]
    · simp [hx, hxy, mul_div_cancel₀ _ hx]

private theorem jumpLevel_intertwines (n : ℕ) (hn : 1 ≤ n) (k : Fin (n + 1))
    (σ : Partition n) :
    (∑ i, (blockChain n).Q k i * jumpLevel n i σ) =
      ∑ π, jumpLevel n k π * (partitionChain (Fin n)).Q π σ := by
  have hQ (π : Partition n) :
      jumpLevel n k π * (partitionChain (Fin n)).Q π σ =
        (coalRate k.val : ℝ) * (jumpLevel n k π *
          ((partitionChain (Fin n)).jumpChain.P π σ - if π = σ then 1 else 0)) := by
    by_cases hk : π.parts.card = max k.val (min n 1)
    · rw [rate_mul_jumpChain_sub, partitionChain_rate, hk]
      have he : coalRate (max k.val (min n 1)) = coalRate k.val := by
        by_cases hk' : 1 ≤ k.val
        · rw [max_eq_left ((min_le_right _ _).trans hk')]
        · rw [coalRate_eq_zero (by omega), coalRate_eq_zero (by omega)]
      rw [he]
      ring
    · rw [jumpLevel_zero_of_card_ne n k π hk, zero_mul, zero_mul, mul_zero]
  simp_rw [hQ, ← mul_sum, mul_sub, sum_sub_distrib,
    mul_ite, mul_one, mul_zero, sum_ite_eq']
  simp only [mem_univ, ↓reduceIte]
  by_cases hk : 1 ≤ k.val
  · rw [blockChain_Q, sum_blockQ_mul n k hk]
    congr 1
    congr 1
    unfold jumpLevel
    simp only [Matrix.of_apply]
    rw [show n - (k.val - 1) = n - k.val + 1 by have := k.is_le; omega,
      FinChain.stepN_succ', Matrix.mul_apply]
  · have hk0 : (coalRate k.val : ℝ) = 0 := by rw [coalRate_eq_zero (by omega), Rat.cast_zero]
    rw [hk0, zero_mul, blockChain_Q]
    have h : k.val = 0 := by omega
    simp [blockQ, h, coalRate_eq_zero (by decide : (0 : ℕ) ≤ 1)]

private theorem partition_semigroup_eq_jumpLevel_mixture (n : ℕ) (hn : 1 ≤ n) (t : ℝ)
    (π : Partition n) :
    (partitionChain (Fin n)).semigroup t ⊥ π =
      ∑ k : Fin (n + 1), (blockChain n).semigroup t (Fin.last n) k * jumpLevel n k π := by
  let f (s : ℝ) (ρ : Partition n) :=
    ∑ k : Fin (n + 1), (blockChain n).semigroup s (Fin.last n) k * jumpLevel n k ρ
  have hd (s : ℝ) (ρ : Partition n) :
      HasDerivAt (fun u => f u ρ) (∑ σ, f s σ * (partitionChain (Fin n)).Q σ ρ) s := by
    have hd₀ := HasDerivAt.fun_sum (u := univ) fun k _ =>
      ((blockChain n).hasDerivAt_semigroup s (Fin.last n) k).mul_const (jumpLevel n k ρ)
    convert hd₀ using 1
    let W (k : Fin (n + 1)) := (blockChain n).semigroup s (Fin.last n) k
    calc
      _ = ∑ k, W k * ∑ σ, jumpLevel n k σ * (partitionChain (Fin n)).Q σ ρ := by
        simp only [f, W, sum_mul, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro k _
        apply sum_congr rfl
        intro σ _
        ring
      _ = ∑ k, W k * ∑ i, (blockChain n).Q k i * jumpLevel n i ρ := by
        simp_rw [jumpLevel_intertwines n hn]
      _ = _ := by
        simp only [W, Matrix.mul_apply, sum_mul, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro k _
        ring
  have h := (partitionChain (Fin n)).eq_sum_semigroup_of_forward f hd t π
  have hf0 (ρ : Partition n) : f 0 ρ = if ρ = ⊥ then 1 else 0 := by
    simp [f, RateChain.semigroup_zero, Matrix.one_apply, jumpLevel, FinChain.stepN_zero,
      eq_comm]
  rw [show ∑ σ, f 0 σ * (partitionChain (Fin n)).semigroup t σ π =
      (partitionChain (Fin n)).semigroup t ⊥ π by
    simp [hf0, ite_mul]] at h
  exact h.symm

private theorem jumpLevel_sfs (n i : ℕ) (hi : 1 ≤ i) (hin : i < n)
    (k : Fin (n + 1)) (hk : 2 ≤ k.val) :
    ∑ π, jumpLevel n k π * sfsBlockCount n i π =
      (k.val : ℝ) * ((subtendProb n k i : ℚ) : ℝ) := by
  let R := (partitionChain (Fin n)).jumpChain
  have h := integral_sfsBlockCount_level hk k.is_le hi hin
  have h' : (∫ ω : ℕ → Partition n, sfsBlockCount n i (ω (n - k.val)) ∂R.pathLaw ⊥) =
      ∑ π, jumpLevel n k π * sfsBlockCount n i π := by
    rw [← integral_map (measurable_pi_apply (n - k.val)).aemeasurable
      (Measurable.of_discrete (f := sfsBlockCount n i)).aestronglyMeasurable,
      integral_fintype Integrable.of_finite]
    apply sum_congr rfl
    intro π _
    rw [measureReal_def, FinChain.map_eval_singleton, ENNReal.toReal_ofReal (R.stepN_nonneg _ _ _)]
    rfl
  exact h'.symm.trans h

private theorem semigroup_sfs_eq_lineage_sum (n i : ℕ) (hi : 1 ≤ i) (hin : i < n)
    (t : ℝ) :
    (∑ π, (partitionChain (Fin n)).semigroup t ⊥ π * sfsBlockCount n i π) =
      ∑ k ∈ Icc 2 n, (k : ℝ) * ((subtendProb n k i : ℚ) : ℝ) * lineageLaw n t k := by
  have hn : 1 ≤ n := by omega
  simp_rw [partition_semigroup_eq_jumpLevel_mixture n hn, sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc, ← mul_sum, blockChain_semigroup_last_eq_lineageLaw n hn]
  let F (k : ℕ) := (k : ℝ) * ((subtendProb n k i : ℚ) : ℝ) * lineageLaw n t k
  have hcell (k : Fin (n + 1)) :
      lineageLaw n t k * ∑ π, jumpLevel n k π * sfsBlockCount n i π =
        if 2 ≤ k.val then F k else 0 := by
    split_ifs with hk
    · rw [jumpLevel_sfs n i hi hin k hk]
      unfold F
      ring
    · have hzero : ∑ π, jumpLevel n k π * sfsBlockCount n i π = 0 := by
        apply sum_eq_zero
        intro π _
        by_cases hcard : π.parts.card = 1
        · have ht : π = ⊤ := finpartition_eq_top_of_card_parts_le_one π (by omega)
          rw [ht]
          have hexcl (B : Finset (Fin n)) (hB : B ∈ (⊤ : Partition n).parts) :
              B.card ≠ i := by
            have hBu : B = univ := mem_singleton.mp ((Finpartition.parts_top_subset _) hB)
            rw [hBu, card_univ, Fintype.card_fin]
            exact Nat.ne_of_gt hin
          unfold sfsBlockCount
          rw [sum_eq_zero (fun B hB => ite_eq_right (hexcl B hB)), mul_zero]
        · have hmax : max k.val (min n 1) = 1 := by omega
          rw [jumpLevel_zero_of_card_ne n k π (by rwa [hmax]), zero_mul]
      rw [hzero, mul_zero]
  simp_rw [hcell]
  rw [Fin.sum_univ_eq_sum_range (fun k => if 2 ≤ k then F k else 0)]
  have hsub : Icc 2 n ⊆ range (n + 1) := fun k hk => mem_range.mpr (by
    have := (mem_Icc.mp hk).2
    omega)
  rw [← sum_subset hsub]
  · apply sum_congr rfl
    intro k hk
    rw [ite_eq_left (mem_Icc.mp hk).1]
    unfold F
    ring
  · intro k hk hnk
    have h : ¬2 ≤ k := fun h2 => hnk (mem_Icc.mpr ⟨h2, by have := mem_range.mp hk; omega⟩)
    exact ite_eq_right h

/-- Source: kingman1982, Thm 3; polanski_kimmel2003, p. 428, eq. (1). -/
theorem variableSizeMarkedLaw_sfs_mean_semigroup {ν : ℝ → ℝ}
    (hν : IsSizeFunction ν)
    (hiν : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0))
    {n i : ℕ} (hi : 1 ≤ i) (hin : i < n) (θ : ℝ≥0) :
    (∫ x, markedKingmanSfs n i x ∂variableSizeMarkedLaw n ν θ) =
      (θ : ℝ) / 2 * ∫ t in Set.Ioi 0, ∑ π,
        (partitionChain (Fin n)).semigroup (cumIntensity ν t) ⊥ π * sfsBlockCount n i π := by
  rw [variableSizeMarkedLaw_sfs_mean_clockLaplace hν hiν hi hin θ]
  simp_rw [semigroup_sfs_eq_lineage_sum n i hi hin]
  congr 1
  rw [integral_finsetSum _ (fun k hk =>
    ((integral_lineageLaw_cumIntensity hν hiν n (mem_Icc.mp hk).1).1).const_mul _)]
  apply sum_congr rfl
  intro k hk
  rw [integral_const_mul, (integral_lineageLaw_cumIntensity hν hiν n (mem_Icc.mp hk).1).2]

/-- Source: kingman1982, Thm 3; polanski_kimmel2003, p. 428, eq. (1). -/
theorem integrableOn_kingmanSemigroupSfs_cumIntensity {ν : ℝ → ℝ}
    (hν : IsSizeFunction ν)
    (hiν : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0))
    {n i : ℕ} (hi : 1 ≤ i) (hin : i < n) :
    IntegrableOn (fun t => ∑ π, (partitionChain (Fin n)).semigroup (cumIntensity ν t) ⊥ π *
      sfsBlockCount n i π) (Set.Ioi 0) := by
  simp_rw [semigroup_sfs_eq_lineage_sum n i hi hin]
  exact integrable_finsetSum _ (fun k hk =>
    ((integral_lineageLaw_cumIntensity hν hiν n (mem_Icc.mp hk).1).1).const_mul _)

end Rhone.Statistics
