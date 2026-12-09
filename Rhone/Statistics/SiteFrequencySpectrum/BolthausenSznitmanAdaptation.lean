/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Rhone.Coalescent.LambdaRates
public import Rhone.Statistics.EValues.Basic
public import Rhone.Statistics.EValues.BallEnclosure
public import Rhone.Statistics.EValues.CompositeNullBetting

/-!
# Bolthausen–Sznitman rapid-adaptation coalescent, U-shaped SFS, and betting separation

Source: neher_hallatschek2013, eq. (7); bolthausen_sznitman1998, Prop. 1.3, eq. (1.33). -/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace Rhone.Statistics.BolthausenSznitmanAdaptation

open Rhone.Coalescent
open Rhone.Statistics

section BolthausenSznitmanRates

noncomputable def bsMergerRate (n k : ℕ) : ℝ :=
  ((k - 2).factorial * (n - k).factorial : ℝ) / ((n - 1).factorial : ℝ)

theorem bsMergerRate_eq_lambdaRate_lebesgue {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    bsMergerRate n k =
      Rhone.Coalescent.lambdaRate (MeasureTheory.volume.restrict (Set.Icc 0 1)) n k :=
  (Rhone.Coalescent.lambdaRate_lebesgue hk hkn).symm

noncomputable def bsTotalRate (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 n, (n.choose k : ℝ) * bsMergerRate n k

theorem bsTotalRate_eq {n : ℕ} (hn : 1 ≤ n) : bsTotalRate n = (n : ℝ) - 1 := by
  unfold bsTotalRate
  have hcongr :
      ∑ k ∈ Finset.Icc 2 n, (n.choose k : ℝ) * bsMergerRate n k =
      ∑ k ∈ Finset.Icc 2 n,
        (n.choose k : ℝ) *
          Rhone.Coalescent.lambdaRate (MeasureTheory.volume.restrict (Set.Icc 0 1)) n k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    rw [bsMergerRate_eq_lambdaRate_lebesgue h1 h2]
  rw [hcongr]
  exact Rhone.Coalescent.sum_choose_mul_lambdaRate_lebesgue n hn

noncomputable def bsJumpProb (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * bsMergerRate n k / bsTotalRate n

theorem bsJumpProb_eq_closed {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    bsJumpProb n k = (n : ℝ) / (((n : ℝ) - 1) * (k : ℝ) * ((k : ℝ) - 1)) := by
  unfold bsJumpProb
  rw [bsMergerRate_eq_lambdaRate_lebesgue hk hkn,
    Rhone.Coalescent.choose_mul_lambdaRate_lebesgue hk hkn,
    bsTotalRate_eq (by omega), div_div]
  ring

theorem bsJumpProb_sum_eq_one {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 2 n, bsJumpProb n k = 1 := by
  unfold bsJumpProb
  rw [← Finset.sum_div]
  change bsTotalRate n / bsTotalRate n = 1
  rw [bsTotalRate_eq (by omega)]
  have hne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact div_self hne

theorem bs_fourLeaf_jumpProbs :
    bsJumpProb 4 2 = 2 / 3 ∧ bsJumpProb 4 3 = 2 / 9 ∧ bsJumpProb 4 4 = 1 / 9 := by
  rw [bsJumpProb_eq_closed (by omega) (by omega),
    bsJumpProb_eq_closed (by omega) (by omega),
    bsJumpProb_eq_closed (by omega) (by omega)]
  norm_num

theorem bs_fourLeaf_star_merger_prob_pos :
    0 < bsJumpProb 4 3 ∧ 0 < bsJumpProb 4 4 ∧ bsJumpProb 4 3 + bsJumpProb 4 4 = 1 / 3 := by
  obtain ⟨_, h3, h4⟩ := bs_fourLeaf_jumpProbs
  rw [h3, h4]
  norm_num

end BolthausenSznitmanRates

section FiniteSampleSFS

private lemma bsMergerRate_small :
    bsMergerRate 3 2 = 1 / 2 ∧
    bsMergerRate 4 2 = 1 / 3 ∧
    bsMergerRate 4 3 = 1 / 6 ∧
    bsMergerRate 5 2 = 1 / 4 ∧
    bsMergerRate 5 3 = 1 / 12 ∧
    bsMergerRate 5 4 = 1 / 12 := by
  unfold bsMergerRate
  norm_num [Nat.factorial]

private lemma bsTotalRate_small :
    bsTotalRate 2 = 1 ∧
    bsTotalRate 3 = 2 ∧
    bsTotalRate 4 = 3 ∧
    bsTotalRate 5 = 4 := by
  rw [bsTotalRate_eq (by omega), bsTotalRate_eq (by omega),
    bsTotalRate_eq (by omega), bsTotalRate_eq (by omega)]
  norm_num

def IsBsExpBranch3 (L : Fin 2 → Fin 2 → ℝ) : Prop :=
  bsTotalRate 3 * L 0 0 = 3 + 3 * bsMergerRate 3 2 * L 0 1 ∧
  bsTotalRate 2 * L 0 1 = 1 ∧
  bsTotalRate 3 * L 1 0 = 3 * bsMergerRate 3 2 * L 1 1 ∧
  bsTotalRate 2 * L 1 1 = 1

noncomputable def bsExpBranch3 : Fin 2 → Fin 2 → ℝ :=
  ![![9 / 4, 1], ![3 / 4, 1]]

theorem bsExpBranch3_solves : IsBsExpBranch3 bsExpBranch3 := by
  obtain ⟨hr32, _, _, _, _, _⟩ := bsMergerRate_small
  obtain ⟨ht2, ht3, _, _⟩ := bsTotalRate_small
  unfold IsBsExpBranch3 bsExpBranch3
  rw [ht2, ht3, hr32]
  norm_num

theorem bsExpBranch3_unique {L : Fin 2 → Fin 2 → ℝ} (hL : IsBsExpBranch3 L) :
    L 0 0 = 9 / 4 ∧ L 1 0 = 3 / 4 := by
  obtain ⟨hr32, _, _, _, _, _⟩ := bsMergerRate_small
  obtain ⟨ht2, ht3, _, _⟩ := bsTotalRate_small
  rcases hL with ⟨h00, h01, h10, h11⟩
  simp only [ht2, ht3, hr32] at h00 h01 h10 h11
  constructor <;> linarith

theorem bsExpBranch3_total : bsExpBranch3 0 0 + bsExpBranch3 1 0 = 3 := by
  unfold bsExpBranch3
  norm_num

noncomputable def bsNormSfs3 : Fin 2 → ℝ := ![3 / 4, 1 / 4]

noncomputable def kingmanNormSfs3 : Fin 2 → ℝ := ![2 / 3, 1 / 3]

theorem bsNormSfs3_eq_ratio :
    bsExpBranch3 0 0 / 3 = bsNormSfs3 0 ∧ bsExpBranch3 1 0 / 3 = bsNormSfs3 1 := by
  unfold bsExpBranch3 bsNormSfs3
  norm_num

theorem bs_sfs_n3_singleton_gt_kingman :
    kingmanNormSfs3 0 < bsNormSfs3 0 ∧ bsNormSfs3 1 < kingmanNormSfs3 1 := by
  unfold kingmanNormSfs3 bsNormSfs3
  norm_num

def IsBsExpBranch4 (L : Fin 3 → Fin 4 → ℝ) : Prop :=
  ∀ i : Fin 3,
    bsTotalRate 4 * L i 0 =
      (![4, 0, 0] : Fin 3 → ℝ) i +
        6 * bsMergerRate 4 2 * L i 1 + 4 * bsMergerRate 4 3 * L i 2 ∧
    bsTotalRate 3 * L i 1 =
      (![2, 1, 0] : Fin 3 → ℝ) i +
        2 * bsMergerRate 3 2 * L i 2 + 1 * bsMergerRate 3 2 * L i 3 ∧
    bsTotalRate 2 * L i 2 = (![1, 0, 1] : Fin 3 → ℝ) i ∧
    bsTotalRate 2 * L i 3 = (![0, 2, 0] : Fin 3 → ℝ) i

noncomputable def bsExpBranch4 : Fin 3 → Fin 4 → ℝ :=
  ![![23 / 9, 3 / 2, 1, 0],
    ![2 / 3, 1, 0, 2],
    ![5 / 9, 1 / 2, 1, 0]]

theorem bsExpBranch4_solves : IsBsExpBranch4 bsExpBranch4 := by
  obtain ⟨hr32, hr42, hr43, _, _, _⟩ := bsMergerRate_small
  obtain ⟨ht2, ht3, ht4, _⟩ := bsTotalRate_small
  intro i
  fin_cases i <;>
    simp only [bsExpBranch4, ht2, ht3, ht4, hr32, hr42, hr43, Fin.isValue] <;>
    norm_num

theorem bsExpBranch4_unique {L : Fin 3 → Fin 4 → ℝ} (hL : IsBsExpBranch4 L) :
    L 0 0 = 23 / 9 ∧ L 1 0 = 2 / 3 ∧ L 2 0 = 5 / 9 := by
  obtain ⟨hr32, hr42, hr43, _, _, _⟩ := bsMergerRate_small
  obtain ⟨ht2, ht3, ht4, _⟩ := bsTotalRate_small
  have h0 := hL 0
  have h1 := hL 1
  have h2 := hL 2
  simp only [ht2, ht3, ht4, hr32, hr42, hr43,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  refine ⟨by linarith, by linarith, by linarith⟩

theorem bsExpBranch4_total_and_mrca :
    bsExpBranch4 0 0 + bsExpBranch4 1 0 + bsExpBranch4 2 0 = 34 / 9 ∧
    1 * bsExpBranch4 0 0 + 2 * bsExpBranch4 1 0 + 3 * bsExpBranch4 2 0 = 4 * (25 / 18) := by
  unfold bsExpBranch4
  norm_num

noncomputable def bsNormSfs4 : Fin 3 → ℝ := ![23 / 34, 3 / 17, 5 / 34]

noncomputable def kingmanNormSfs4 : Fin 3 → ℝ := ![6 / 11, 3 / 11, 2 / 11]

theorem bsNormSfs4_eq_ratio :
    bsExpBranch4 0 0 / (34 / 9) = bsNormSfs4 0 ∧
    bsExpBranch4 1 0 / (34 / 9) = bsNormSfs4 1 ∧
    bsExpBranch4 2 0 / (34 / 9) = bsNormSfs4 2 := by
  unfold bsExpBranch4 bsNormSfs4
  norm_num

theorem bs_sfs_n4_strictly_differs_from_kingman :
    kingmanNormSfs4 0 < bsNormSfs4 0 ∧
    bsNormSfs4 1 < kingmanNormSfs4 1 ∧
    kingmanNormSfs4 2 / kingmanNormSfs4 1 < bsNormSfs4 2 / bsNormSfs4 1 := by
  unfold kingmanNormSfs4 bsNormSfs4
  norm_num

def IsBsExpBranch5 (L : Fin 4 → Fin 6 → ℝ) : Prop :=
  ∀ i : Fin 4,
    bsTotalRate 5 * L i 0 =
      (![5, 0, 0, 0] : Fin 4 → ℝ) i +
        10 * bsMergerRate 5 2 * L i 1 +
        10 * bsMergerRate 5 3 * L i 2 +
        5 * bsMergerRate 5 4 * L i 4 ∧
    bsTotalRate 4 * L i 1 =
      (![3, 1, 0, 0] : Fin 4 → ℝ) i +
        3 * bsMergerRate 4 2 * L i 2 +
        3 * bsMergerRate 4 2 * L i 3 +
        3 * bsMergerRate 4 3 * L i 4 +
        1 * bsMergerRate 4 3 * L i 5 ∧
    bsTotalRate 3 * L i 2 =
      (![2, 0, 1, 0] : Fin 4 → ℝ) i +
        2 * bsMergerRate 3 2 * L i 4 +
        1 * bsMergerRate 3 2 * L i 5 ∧
    bsTotalRate 3 * L i 3 =
      (![1, 2, 0, 0] : Fin 4 → ℝ) i +
        1 * bsMergerRate 3 2 * L i 4 +
        2 * bsMergerRate 3 2 * L i 5 ∧
    bsTotalRate 2 * L i 4 = (![1, 0, 0, 1] : Fin 4 → ℝ) i ∧
    bsTotalRate 2 * L i 5 = (![0, 1, 1, 0] : Fin 4 → ℝ) i

noncomputable def bsExpBranch5 : Fin 4 → Fin 6 → ℝ :=
  ![![275 / 96, 23 / 12, 3 / 2, 3 / 4, 1, 0],
    ![95 / 144, 35 / 36, 1 / 4, 3 / 2, 0, 1],
    ![65 / 144, 17 / 36, 3 / 4, 1 / 2, 0, 1],
    ![15 / 32, 5 / 12, 1 / 2, 1 / 4, 1, 0]]

theorem bsExpBranch5_solves : IsBsExpBranch5 bsExpBranch5 := by
  obtain ⟨hr32, hr42, hr43, hr52, hr53, hr54⟩ := bsMergerRate_small
  obtain ⟨ht2, ht3, ht4, ht5⟩ := bsTotalRate_small
  intro i
  fin_cases i <;>
    simp only [bsExpBranch5, ht2, ht3, ht4, ht5, hr32, hr42, hr43, hr52, hr53, hr54,
      Fin.isValue] <;>
    norm_num

theorem bsExpBranch5_unique {L : Fin 4 → Fin 6 → ℝ} (hL : IsBsExpBranch5 L) :
    L 0 0 = 275 / 96 ∧ L 1 0 = 95 / 144 ∧ L 2 0 = 65 / 144 ∧ L 3 0 = 15 / 32 := by
  obtain ⟨hr32, hr42, hr43, hr52, hr53, hr54⟩ := bsMergerRate_small
  obtain ⟨ht2, ht3, ht4, ht5⟩ := bsTotalRate_small
  have h0 := hL 0
  have h1 := hL 1
  have h2 := hL 2
  have h3 := hL 3
  simp only [ht2, ht3, ht4, ht5, hr32, hr42, hr43, hr52, hr53, hr54,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem bsExpBranch5_total :
    bsExpBranch5 0 0 + bsExpBranch5 1 0 + bsExpBranch5 2 0 + bsExpBranch5 3 0 = 40 / 9 := by
  unfold bsExpBranch5
  norm_num

noncomputable def bsNormSfs5 : Fin 4 → ℝ := ![165 / 256, 19 / 128, 13 / 128, 27 / 256]

noncomputable def kingmanNormSfs5 : Fin 4 → ℝ := ![12 / 25, 6 / 25, 4 / 25, 3 / 25]

theorem bsNormSfs5_eq_ratio :
    bsExpBranch5 0 0 / (40 / 9) = bsNormSfs5 0 ∧
    bsExpBranch5 1 0 / (40 / 9) = bsNormSfs5 1 ∧
    bsExpBranch5 2 0 / (40 / 9) = bsNormSfs5 2 ∧
    bsExpBranch5 3 0 / (40 / 9) = bsNormSfs5 3 := by
  unfold bsExpBranch5 bsNormSfs5
  norm_num

theorem bs_sfs_n5_strict_u_shape :
    bsNormSfs5 2 < bsNormSfs5 3 ∧ kingmanNormSfs5 3 < kingmanNormSfs5 2 := by
  unfold bsNormSfs5 kingmanNormSfs5
  norm_num

end FiniteSampleSFS

section AsymptoticNeherHallatschek

noncomputable def bsExpectedSfsRatio (i : ℕ) : ℝ :=
  1 / ((i : ℝ) * ((i : ℝ) + 1))

noncomputable def kingmanExpectedSfsRatio (i : ℕ) : ℝ :=
  1 / (i : ℝ)

theorem sum_bsExpectedSfsRatio (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, bsExpectedSfsRatio i = (m : ℝ) / ((m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    unfold bsExpectedSfsRatio
    push_cast
    have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp [h1, h2]
    ring

theorem bs_sfs_strictly_differs_from_kingman {i : ℕ} (hi : 1 ≤ i) :
    bsExpectedSfsRatio (i + 1) / bsExpectedSfsRatio i <
      kingmanExpectedSfsRatio (i + 1) / kingmanExpectedSfsRatio i := by
  unfold bsExpectedSfsRatio kingmanExpectedSfsRatio
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
  have hi1_pos : (0 : ℝ) < (i : ℝ) + 1 := by linarith
  have hi2_pos : (0 : ℝ) < (i : ℝ) + 2 := by linarith
  have h1 :
      (1 / (((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) + 1))) /
        (1 / ((i : ℝ) * ((i : ℝ) + 1))) = (i : ℝ) / ((i : ℝ) + 2) := by
    push_cast
    field_simp [hi_pos.ne', hi1_pos.ne', hi2_pos.ne']
    ring
  have h2 : (1 / ((i + 1 : ℕ) : ℝ)) / (1 / (i : ℝ)) = (i : ℝ) / ((i : ℝ) + 1) := by
    push_cast
    field_simp [hi_pos.ne', hi1_pos.ne']
  rw [h1, h2]
  exact div_lt_div_of_pos_left hi_pos hi1_pos (by linarith)

noncomputable def harmonicReal (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 m, kingmanExpectedSfsRatio i

private lemma harmonicReal_pos {m : ℕ} (hm : 1 ≤ m) : 0 < harmonicReal m := by
  unfold harmonicReal
  have hmem : (1 : ℕ) ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm⟩
  have hle : kingmanExpectedSfsRatio 1 ≤ ∑ i ∈ Finset.Icc 1 m, kingmanExpectedSfsRatio i :=
    Finset.single_le_sum (fun i _ => by unfold kingmanExpectedSfsRatio; positivity) hmem
  have h1 : kingmanExpectedSfsRatio 1 = 1 := by unfold kingmanExpectedSfsRatio; norm_num
  linarith

theorem bs_lowFreq_singleton_share_gt_kingman {m : ℕ} (hm : 2 ≤ m) :
    1 / harmonicReal m <
      bsExpectedSfsRatio 1 / (∑ i ∈ Finset.Icc 1 m, bsExpectedSfsRatio i) := by
  rw [sum_bsExpectedSfsRatio]
  have hH_pos : 0 < harmonicReal m := harmonicReal_pos (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hbs1 : bsExpectedSfsRatio 1 = 1 / 2 := by unfold bsExpectedSfsRatio; norm_num
  rw [hbs1]
  have hrhs : (1 / 2 : ℝ) / ((m : ℝ) / ((m : ℝ) + 1)) = ((m : ℝ) + 1) / (2 * (m : ℝ)) := by
    field_simp [hm_pos.ne', hm1_pos.ne']
  rw [hrhs]
  have hbound : 2 * (m : ℝ) / ((m : ℝ) + 1) < harmonicReal m := by
    by_cases hm2 : m = 2
    · subst hm2
      have hH2 : harmonicReal 2 = 3 / 2 := by
        unfold harmonicReal kingmanExpectedSfsRatio
        norm_num [Finset.sum_Icc_succ_top]
      rw [hH2]
      norm_num
    · by_cases hm3 : m = 3
      · subst hm3
        have hH3 : harmonicReal 3 = 11 / 6 := by
          unfold harmonicReal kingmanExpectedSfsRatio
          norm_num [Finset.sum_Icc_succ_top]
        rw [hH3]
        norm_num
      · have hm4 : 4 ≤ m := by omega
        have hsub : Finset.Icc 1 4 ⊆ Finset.Icc 1 m := Finset.Icc_subset_Icc_right hm4
        have hH4_le : harmonicReal 4 ≤ harmonicReal m := by
          unfold harmonicReal
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => by
            unfold kingmanExpectedSfsRatio
            positivity
        have hH4 : harmonicReal 4 = 25 / 12 := by
          unfold harmonicReal kingmanExpectedSfsRatio
          norm_num [Finset.sum_Icc_succ_top]
        have hlt2 : 2 * (m : ℝ) / ((m : ℝ) + 1) < 2 := by
          rw [div_lt_iff₀ hm1_pos]
          linarith
        linarith
  rw [div_lt_div_iff₀ hH_pos (by linarith)]
  have hmul := (div_lt_iff₀ hm1_pos).mp hbound
  linarith

noncomputable def bsNormExpectedSfs (m i : ℕ) : ℝ :=
  bsExpectedSfsRatio i / (∑ j ∈ Finset.Icc 1 m, bsExpectedSfsRatio j)

noncomputable def kingmanNormExpectedSfs (m i : ℕ) : ℝ :=
  kingmanExpectedSfsRatio i / harmonicReal m

theorem bsNormExpectedSfs_strictly_differs_from_kingman {m : ℕ} (hm : 2 ≤ m) :
    kingmanNormExpectedSfs m 1 < bsNormExpectedSfs m 1 ∧
      ∀ {i : ℕ}, 1 ≤ i →
        bsNormExpectedSfs m (i + 1) / bsNormExpectedSfs m i <
          kingmanNormExpectedSfs m (i + 1) / kingmanNormExpectedSfs m i := by
  constructor
  · unfold kingmanNormExpectedSfs bsNormExpectedSfs
    have hk1 : kingmanExpectedSfsRatio 1 = 1 := by unfold kingmanExpectedSfsRatio; norm_num
    rw [hk1]
    exact bs_lowFreq_singleton_share_gt_kingman hm
  · intro i hi
    unfold bsNormExpectedSfs kingmanNormExpectedSfs
    have hsum_pos : 0 < ∑ j ∈ Finset.Icc 1 m, bsExpectedSfsRatio j := by
      rw [sum_bsExpectedSfsRatio]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      exact div_pos hm_pos (by linarith)
    have hH_pos : 0 < harmonicReal m := harmonicReal_pos (by omega)
    rw [div_div_div_cancel_right₀ hsum_pos.ne', div_div_div_cancel_right₀ hH_pos.ne']
    exact bs_sfs_strictly_differs_from_kingman hi

noncomputable def nhPowerLawSfsEnvelope (x : ℝ) : ℝ :=
  1 / (x ^ 2 * (1 - x))

private lemma hasDerivAt_nhDenom (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ 2 * (1 - t)) (x * (2 - 3 * x)) x := by
  have hd1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa [pow_one] using hasDerivAt_pow 2 x
  have hd2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
  convert hd1.mul hd2 using 1
  ring

theorem bs_sfs_excess_singletons_and_highFreq :
    StrictAntiOn nhPowerLawSfsEnvelope (Set.Ioc 0 (2 / 3)) ∧
    StrictMonoOn nhPowerLawSfsEnvelope (Set.Ico (2 / 3) 1) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1,
      4 ≤ nhPowerLawSfsEnvelope x / (1 / x) ∧
      1 ≤ nhPowerLawSfsEnvelope x / nhPowerLawSfsEnvelope (2 / 3)) ∧
    nhPowerLawSfsEnvelope (1 / 2) / (1 / (1 / 2)) = 4 ∧
    Filter.Tendsto (fun x => nhPowerLawSfsEnvelope x / (1 / x))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
    Filter.Tendsto (fun x => nhPowerLawSfsEnvelope x / (1 / x))
      (nhdsWithin 1 (Set.Iio 1)) Filter.atTop ∧
    Filter.Tendsto (fun x => nhPowerLawSfsEnvelope x / nhPowerLawSfsEnvelope (2 / 3))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
    Filter.Tendsto (fun x => nhPowerLawSfsEnvelope x / nhPowerLawSfsEnvelope (2 / 3))
      (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
  let g : ℝ → ℝ := fun t => t ^ 2 * (1 - t)
  let h : ℝ → ℝ := fun t => t * (1 - t)
  have hmin_val : nhPowerLawSfsEnvelope (2 / 3) = 27 / 4 := by
    unfold nhPowerLawSfsEnvelope
    norm_num
  have hmin_pos : 0 < nhPowerLawSfsEnvelope (2 / 3) := by
    rw [hmin_val]
    norm_num
  have hg_mono : StrictMonoOn g (Set.Ioc 0 (2 / 3)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 (2 / 3))
    · exact fun t _ => (hasDerivAt_nhDenom t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      rw [(hasDerivAt_nhDenom t).deriv]
      have h1 : 0 < t := ht.1
      have h2 : 0 < 2 - 3 * t := by linarith [ht.2]
      exact mul_pos h1 h2
  have hg_anti : StrictAntiOn g (Set.Ico (2 / 3) 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ico (2 / 3) 1)
    · exact fun t _ => (hasDerivAt_nhDenom t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      rw [(hasDerivAt_nhDenom t).deriv]
      have h1 : 0 < t := by linarith [ht.1]
      have h2 : 2 - 3 * t < 0 := by linarith [ht.1]
      exact mul_neg_of_pos_of_neg h1 h2
  have hmem0 : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)
  have hmem1 : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
    Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)
  have hratio_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (h x)⁻¹ = nhPowerLawSfsEnvelope x / (1 / x) := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    unfold nhPowerLawSfsEnvelope
    dsimp [h]
    field_simp [hx0, hx1]
  have hh_cont : Continuous h := by
    dsimp [h]
    fun_prop
  have hh_tendsto_0 :
      Filter.Tendsto h (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hh0 : h 0 = 0 := by simp [h]
      have h0 : Filter.Tendsto h (nhds 0) (nhds 0) := by
        simpa [hh0] using (hh_cont.continuousAt (x := 0)).tendsto
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [hmem0] with x hx
      exact mul_pos hx.1 (by linarith [hx.2])
  have hh_tendsto_1 :
      Filter.Tendsto h (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hh1 : h 1 = 0 := by simp [h]
      have h1 : Filter.Tendsto h (nhds 1) (nhds 0) := by
        simpa [hh1] using (hh_cont.continuousAt (x := 1)).tendsto
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [hmem1] with x hx
      exact mul_pos hx.1 (by linarith [hx.2])
  have hg_tendsto_0 :
      Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt g 0 := (hasDerivAt_nhDenom 0).continuousAt
      have hg0 : g 0 = 0 := by simp [g]
      have h0 : Filter.Tendsto g (nhds 0) (nhds 0) := by
        simpa [hg0] using hcont.tendsto
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [hmem0] with x hx
      exact mul_pos (sq_pos_of_pos hx.1) (by linarith [hx.2])
  have hg_tendsto_1 :
      Filter.Tendsto g (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt g 1 := (hasDerivAt_nhDenom 1).continuousAt
      have hg1 : g 1 = 0 := by simp [g]
      have h1 : Filter.Tendsto g (nhds 1) (nhds 0) := by
        simpa [hg1] using hcont.tendsto
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [hmem1] with x hx
      exact mul_pos (sq_pos_of_pos hx.1) (by linarith [hx.2])
  have hfun : nhPowerLawSfsEnvelope = fun x => (g x)⁻¹ := by
    funext x
    simp only [nhPowerLawSfsEnvelope, g, one_div]
  have hinv0 :
      Filter.Tendsto nhPowerLawSfsEnvelope (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    rw [hfun]
    exact tendsto_inv_nhdsGT_zero.comp hg_tendsto_0
  have hinv1 :
      Filter.Tendsto nhPowerLawSfsEnvelope (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
    rw [hfun]
    exact tendsto_inv_nhdsGT_zero.comp hg_tendsto_1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    unfold nhPowerLawSfsEnvelope
    have hgx : 0 < g x := mul_pos (sq_pos_of_pos hx.1) (by linarith [hx.2])
    exact one_div_lt_one_div_of_lt hgx (hg_mono hx hy hxy)
  · intro x hx y hy hxy
    unfold nhPowerLawSfsEnvelope
    have hgy : 0 < g y := mul_pos (sq_pos_of_pos (by linarith [hy.1])) (by linarith [hy.2])
    exact one_div_lt_one_div_of_lt hgy (hg_anti hx hy hxy)
  · intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have hgx : 0 < x ^ 2 * (1 - x) := mul_pos (sq_pos_of_pos hx0) hx1
    have hhx : 0 < x * (1 - x) := mul_pos hx0 hx1
    constructor
    · rw [← hratio_eq x hx, inv_eq_one_div]
      dsimp [h]
      rw [le_div_iff₀ hhx]
      have hsq : 0 ≤ (2 * x - 1) ^ 2 := sq_nonneg _
      nlinarith
    · rw [hmin_val, one_le_div (by norm_num : (0 : ℝ) < 27 / 4)]
      unfold nhPowerLawSfsEnvelope
      rw [le_div_iff₀ hgx]
      have hpoly : 0 ≤ (3 * x - 2) ^ 2 * (3 * x + 1) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      nlinarith
  · unfold nhPowerLawSfsEnvelope
    norm_num
  · refine (tendsto_inv_nhdsGT_zero.comp hh_tendsto_0).congr' ?_
    filter_upwards [hmem0] with x hx
    exact hratio_eq x hx
  · refine (tendsto_inv_nhdsGT_zero.comp hh_tendsto_1).congr' ?_
    filter_upwards [hmem1] with x hx
    exact hratio_eq x hx
  · exact hinv0.atTop_div_const hmin_pos
  · exact hinv1.atTop_div_const hmin_pos

end AsymptoticNeherHallatschek

section AnytimeBettingSeparation

noncomputable def kingmanSfs4Law : DependenceBudget.Law (Fin 3) where
  mass := kingmanNormSfs4
  nonneg x := by
    fin_cases x <;> simp [kingmanNormSfs4] <;> norm_num
  total := by
    simp [Fin.sum_univ_three, kingmanNormSfs4]
    norm_num

noncomputable def bsSfs4Law : DependenceBudget.Law (Fin 3) where
  mass := bsNormSfs4
  nonneg x := by
    fin_cases x <;> simp [bsNormSfs4] <;> norm_num
  total := by
    simp [Fin.sum_univ_three, bsNormSfs4]
    norm_num

noncomputable def sfs4ContrastScore : Fin 3 → ℝ :=
  ![5 / 11, -(6 / 11), -(6 / 11)]

theorem abs_sfs4ContrastScore_le_one (x : Fin 3) : |sfs4ContrastScore x| ≤ 1 := by
  fin_cases x <;> simp [sfs4ContrastScore] <;> norm_num

theorem rejection_sfs4ContrastScore_eq (Q : DependenceBudget.Law (Fin 3)) :
    DependenceBudget.rejection Q sfs4ContrastScore = Q.mass 0 - 6 / 11 := by
  unfold DependenceBudget.rejection
  have htot : Q.mass 0 + Q.mass 1 + Q.mass 2 = 1 := by
    simpa [Fin.sum_univ_three] using Q.total
  simp only [Fin.sum_univ_three, sfs4ContrastScore,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith

theorem rejection_kingmanSfs4_eq_zero :
    DependenceBudget.rejection kingmanSfs4Law sfs4ContrastScore = 0 := by
  rw [rejection_sfs4ContrastScore_eq]
  simp [kingmanSfs4Law, kingmanNormSfs4]

theorem rejection_bsSfs4_eq :
    DependenceBudget.rejection bsSfs4Law sfs4ContrastScore = 49 / 374 := by
  rw [rejection_sfs4ContrastScore_eq]
  simp [bsSfs4Law, bsNormSfs4]
  norm_num

noncomputable def bsAdaptationBettingProcess (lam : ℝ) : ℕ → (ℕ → Fin 3) → ℝ :=
  Rhone.Statistics.EValues.bettingProcess sfs4ContrastScore lam

noncomputable def bsAdaptationTestSupermartingale (Q : DependenceBudget.Law (Fin 3))
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hnull : Q.mass 0 ≤ 6 / 11) :
    Rhone.Statistics.EValues.TestSupermartingale (Rhone.Statistics.EValues.coordFiltration (Fin 3))
      (Rhone.Statistics.EValues.iidStreamMeasure Q) :=
  Rhone.Statistics.EValues.bettingProcess_testSupermartingale Q sfs4ContrastScore lam
    (fun x => by
      have hlam : |lam| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1
      have hz : |sfs4ContrastScore x| ≤ 1 := abs_sfs4ContrastScore_le_one x
      have hprod : |lam * sfs4ContrastScore x| ≤ 1 := by
        rw [abs_mul]
        calc
          |lam| * |sfs4ContrastScore x| ≤ 1 * 1 :=
            mul_le_mul hlam hz (abs_nonneg _) zero_le_one
          _ = 1 := mul_one 1
      linarith [(abs_le.mp hprod).1])
    (by
      rw [rejection_sfs4ContrastScore_eq]
      exact mul_nonpos_of_nonneg_of_nonpos h0 (by linarith))

noncomputable def bsAdaptationFiniteEValue (Q : DependenceBudget.Law (Fin 3))
    (lam : ℝ) (L : ℕ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hnull : Q.mass 0 ≤ 6 / 11) :
    Rhone.Statistics.EValues.FiniteEValue (DependentPairedTest.iid Q L) :=
  Rhone.Statistics.EValues.bettingProcess_finiteEValue Q sfs4ContrastScore lam L
    (fun x => by
      have hlam : |lam| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1
      have hz : |sfs4ContrastScore x| ≤ 1 := abs_sfs4ContrastScore_le_one x
      have hprod : |lam * sfs4ContrastScore x| ≤ 1 := by
        rw [abs_mul]
        calc
          |lam| * |sfs4ContrastScore x| ≤ 1 * 1 :=
            mul_le_mul hlam hz (abs_nonneg _) zero_le_one
          _ = 1 := mul_one 1
      linarith [(abs_le.mp hprod).1])
    (by
      rw [rejection_sfs4ContrastScore_eq]
      exact mul_nonpos_of_nonneg_of_nonpos h0 (by linarith))

theorem bsAdaptation_composite_null_anytime_ville (Q : DependenceBudget.Law (Fin 3))
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hnull : Q.mass 0 ≤ 6 / 11)
    {α : ℝ} (hα : 0 < α) :
    (Rhone.Statistics.EValues.iidStreamMeasure Q).real
      {ω | ∃ t : ℕ, 1 / α ≤ bsAdaptationBettingProcess lam t ω} ≤ α :=
  Rhone.Statistics.EValues.supermartingale_anytime_ville
    (bsAdaptationTestSupermartingale Q lam h0 h1 hnull) hα

theorem bsAdaptation_kingman_anytime_ville (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {α : ℝ} (hα : 0 < α) :
    (Rhone.Statistics.EValues.iidStreamMeasure kingmanSfs4Law).real
      {ω | ∃ t : ℕ, 1 / α ≤ bsAdaptationBettingProcess lam t ω} ≤ α :=
  bsAdaptation_composite_null_anytime_ville kingmanSfs4Law lam h0 h1
    (by simp [kingmanSfs4Law, kingmanNormSfs4]) hα

theorem bsAdaptation_kelly_pos_log_growth :
    0 < (49 / 374 : ℝ) ^ 2 / 4 ∧
    (49 / 374 : ℝ) ^ 2 / 4 ≤
      DependenceBudget.rejection bsSfs4Law
        (fun x => Real.log (1 + (49 / 748 : ℝ) * sfs4ContrastScore x)) ∧
    ∀ L : ℕ, (L : ℝ) * ((49 / 374 : ℝ) ^ 2 / 4) ≤
      DependenceBudget.rejection (DependentPairedTest.iid bsSfs4Law L)
        (fun ω =>
          Real.log (Rhone.Statistics.EValues.bettingFiniteVal sfs4ContrastScore (49 / 748 : ℝ) L ω)) := by
  have hμ : DependenceBudget.rejection bsSfs4Law sfs4ContrastScore = 49 / 374 :=
    rejection_bsSfs4_eq
  have hne : DependenceBudget.rejection bsSfs4Law sfs4ContrastScore ≠ 0 := by
    rw [hμ]
    norm_num
  have hkelly := Rhone.Statistics.EValues.bettingProcess_kelly_log_growth bsSfs4Law
    abs_sfs4ContrastScore_le_one hne
  dsimp only at hkelly
  rw [hμ] at hkelly
  have hdiv : (49 / 374 : ℝ) / 2 = 49 / 748 := by norm_num
  rw [hdiv] at hkelly
  exact ⟨hkelly.2.1, hkelly.2.2.1, hkelly.2.2.2⟩

def sfs4ContrastScoreRat : Fin 3 → ℚ
  | ⟨0, _⟩ => 5 / 11
  | ⟨1, _⟩ => -(6 / 11)
  | ⟨2, _⟩ => -(6 / 11)

theorem sfs4ContrastScoreRat_cast (x : Fin 3) :
    (sfs4ContrastScoreRat x : ℝ) = sfs4ContrastScore x := by
  fin_cases x <;> simp [sfs4ContrastScoreRat, sfs4ContrastScore]

def evalBsAdaptationBettingRat (lam : ℚ) (obs : List (Fin 3)) : Rhone.Statistics.EValues.RatInterval :=
  Rhone.Statistics.EValues.evalBettingWealthRat
    (obs.map fun x => (lam, Rhone.Statistics.EValues.RatInterval.point (sfs4ContrastScoreRat x)))

theorem evalBsAdaptationBettingRat_ofFn_mem {L : ℕ} (lam : ℚ) (obs : Fin L → Fin 3) :
    (evalBsAdaptationBettingRat lam (List.ofFn obs)).containsReal
      (Rhone.Statistics.EValues.bettingFiniteVal sfs4ContrastScore (lam : ℝ) L obs) := by
  unfold evalBsAdaptationBettingRat Rhone.Statistics.EValues.bettingFiniteVal
  rw [List.map_ofFn]
  have hmem := Rhone.Statistics.EValues.evalBettingWealthRat_ofFn_mem
    (fun t : Fin L => (lam, Rhone.Statistics.EValues.RatInterval.point (sfs4ContrastScoreRat (obs t))))
    (fun t : Fin L => sfs4ContrastScore (obs t))
    (fun t : Fin L => by
      rw [← sfs4ContrastScoreRat_cast (obs t)]
      exact Rhone.Statistics.EValues.RatInterval.point_mem (sfs4ContrastScoreRat (obs t)))
  exact hmem

theorem bsAdaptation_computable_confidence_set_sound {L : ℕ}
    (P : DependenceBudget.Law (Fin L → Fin 3)) (Q : DependenceBudget.Law (Fin 3))
    {lam α δ : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hα : 0 ≤ α)
    (hnull : Q.mass 0 ≤ 6 / 11)
    (hTV : DependenceBudget.totalVariation P (DependentPairedTest.iid Q L) ≤ (δ : ℝ)) :
    1 - (α : ℝ) ≤ DependentPairedTest.probability P (fun obs =>
      Rhone.Statistics.EValues.decideConfidenceSetMembershipRatChecked α δ
        (evalBsAdaptationBettingRat lam (List.ofFn obs)) = true) ∧
    DependentPairedTest.probability P (fun obs =>
      Rhone.Statistics.EValues.decideConfidenceSetRejectionRatChecked α δ
        (evalBsAdaptationBettingRat lam (List.ofFn obs)) = true) ≤ (α : ℝ) := by
  have hlam0R : (0 : ℝ) ≤ (lam : ℝ) := Rat.cast_nonneg.mpr hlam0
  have hlam1R : (lam : ℝ) ≤ 1 := by simpa using Rat.cast_le (K := ℝ).mpr hlam1
  let eVal := bsAdaptationFiniteEValue Q (lam : ℝ) L hlam0R hlam1R hnull
  let E : Unit → (Fin L → Fin 3) → ℝ := fun _ => eVal.val
  let B_int : Unit → (Fin L → Fin 3) → Rhone.Statistics.EValues.RatInterval :=
    fun _ obs => evalBsAdaptationBettingRat lam (List.ofFn obs)
  have hB_mem : ∀ obs : Fin L → Fin 3, (B_int () obs).containsReal (E () obs) :=
    fun obs => evalBsAdaptationBettingRat_ofFn_mem lam obs
  exact Rhone.Statistics.EValues.computable_ball_confidence_set_checked_sound E B_int P
    (DependentPairedTest.iid Q L) (θ := ()) hB_mem eVal.nonneg eVal.expect_le_one hα hTV

theorem witness_bs_adaptation_rejects_kingman :
    Rhone.Statistics.EValues.decideConfidenceSetRejectionRatChecked (1 / 20) (1 / 100)
      (evalBsAdaptationBettingRat 1
        [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩,
         ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩,
         ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩,
         ⟨0, by decide⟩]) = true := by
  decide +kernel

end AnytimeBettingSeparation

end Rhone.Statistics.BolthausenSznitmanAdaptation
