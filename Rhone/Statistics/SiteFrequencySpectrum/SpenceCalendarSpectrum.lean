/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SiteFrequencySpectrum.CalendarPartitionBinMrca
public import Rhone.Statistics.SiteFrequencySpectrum.SpenceSpectrumMatrix
public import Rhone.Coalescent.Lambda.StarSemigroup
public import Rhone.Coalescent.Xi.Process
public import Rhone.Coalescent.Lambda.InfiniteLambdaCoarsening
public import Rhone.MarkovChain.JumpProcesses.FirstJumpClockBridge

/-! # Calendar Ξ and Λ spectra and Spence's first-merger means -/

@[expose] public section

namespace Rhone.Statistics.CalendarPartitionSpectrum

open Coalescent Coalescent.ExchangeablePartition
open MarkovChain Matrix Finset MeasureTheory ProbabilityTheory PartitionPairExposure
open scoped NNReal ENNReal

private theorem blockCount_singletons (n : ℕ) : xiBlockCount (⊥ : Parts n) = Fin.last n :=
  Fin.ext (by simp)

private theorem card_parts_pos_of_pos {n : ℕ} (hn : 0 < n) (π : Parts n) :
    0 < π.parts.card := by
  let i : Fin n := ⟨0, hn⟩
  exact card_pos.mpr ⟨π.part i, π.part_mem.mpr (mem_univ i)⟩

private theorem partition_eq_singletons_of_card {n : ℕ} (π : Parts n) (h : π.parts.card = n) :
    π = ⊥ := by
  classical
  have hsum : (∑ B ∈ π.parts, B.card) = n := by simpa using π.sum_card_parts
  have hge (B : Finset (Fin n)) (hB : B ∈ π.parts) : 1 ≤ B.card :=
    card_pos.mpr (π.nonempty_of_mem_parts hB)
  have hunit (B : Finset (Fin n)) (hB : B ∈ π.parts) : B.card = 1 := by
    by_contra hne
    have hlt : (∑ _ ∈ π.parts, 1) < ∑ C ∈ π.parts, C.card :=
      sum_lt_sum hge ⟨B, hB, lt_of_le_of_ne (hge B hB) (Ne.symm hne)⟩
    simp [hsum, h] at hlt
  apply le_antisymm _ bot_le
  intro B hB
  obtain ⟨i, rfl⟩ := card_eq_one.mp (hunit B hB)
  exact ⟨{i}, Finpartition.mem_bot_iff.mpr ⟨i, mem_univ _, rfl⟩, le_rfl⟩

private theorem blockSemigroup_zero_of_lt (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {n : ℕ} (t : ℝ) {i j : Fin (n + 1)} (hij : i < j) :
    (xiBlockChain Ξ n).semigroup t i j = 0 := by
  apply finiteChain_semigroup_eq_zero_of_not_le (S := OrderDual (Fin (n + 1))) (xiBlockChain Ξ n)
  · intro a b hab
    exact xiBlockChain_Q_eq_zero_of_lt Ξ (lt_of_not_ge hab)
  · exact not_le_of_gt hij

/-- The count generator is lower triangular, so its diagonal semigroup
entry remains the exponential of the actual exit rate. -/
theorem xiBlock_semigroup_diagonal (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {n : ℕ} (j : Fin (n + 1)) (t : ℝ) :
    (xiBlockChain Ξ n).semigroup t j j = Real.exp (t * (xiBlockChain Ξ n).Q j j) := by
  let R := xiBlockChain Ξ n
  let q := R.Q j j
  let f (t : ℝ) := R.semigroup t j j
  have hderiv (s : ℝ) : HasDerivAt f (f s * q) s := by
    have h := R.hasDerivAt_semigroup s j j
    have hdiag : (R.semigroup s * R.Q) j j = f s * q := by
      rw [Matrix.mul_apply, sum_eq_single j]
      · intro k _ hkj
        rcases lt_or_gt_of_ne hkj with hlt | hlt
        · rw [xiBlockChain_Q_eq_zero_of_lt Ξ hlt, mul_zero]
        · rw [blockSemigroup_zero_of_lt Ξ s hlt, zero_mul]
      · exact fun h => (h (mem_univ _)).elim
    rwa [hdiag] at h
  let g (s : ℝ) := f s * Real.exp (-(s * q))
  have hzero (s : ℝ) : HasDerivAt g 0 s := by
    have hinner : HasDerivAt (fun x : ℝ => -(x * q)) (-q) s := by
      convert (hasDerivAt_id s).const_mul (-q) using 1
      · funext x
        simp [id]
        ring
      · simp
    convert (hderiv s).mul ((Real.hasDerivAt_exp (-(s * q))).comp s hinner) using 1
    · rfl
    · simp only [Function.comp_apply]
      ring
  have heq := is_const_of_deriv_eq_zero (fun s => (hzero s).differentiableAt)
    (fun s => (hzero s).deriv) t 0
  have h1 : g t = 1 := by simpa [g, f, R.semigroup_zero] using heq
  change f t * Real.exp (-(t * q)) = 1 at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, div_eq_iff (Real.exp_pos _).ne'] at h1
  simpa [f, q, R] using h1

/-- At a positive-size fresh sample, remaining at the singleton partition
has exactly the exponential survival of the physical first merger. -/
theorem xiFreshSample_survival (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (k : ℕ) (t : ℝ) :
    ((xiPartitionFamily Ξ).chains k).semigroup t ⊥ ⊥ =
      Real.exp (-(t * ((xiPartitionFamily Ξ).chains k).rate ⊥)) := by
  classical
  have hL := (xiPartitionChain_lumps_xiBlockChain (Ξ := Ξ) k).sum_semigroup_fibre
    t (⊥ : Parts k) (Fin.last k)
  rw [blockCount_singletons, xiBlock_semigroup_diagonal] at hL
  have hfibre : (univ.filter (fun π : Parts k => xiBlockCount π = Fin.last k)) = {⊥} := by
    ext π
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h
      exact partition_eq_singletons_of_card π (by simpa using congrArg Fin.val h)
    · rintro rfl
      exact blockCount_singletons k
  rw [hfibre, sum_singleton] at hL
  have hrate := xiBlockChain_rate_eq_sample_rate Ξ (Fin.last k)
  change -(xiBlockChain Ξ k).Q (Fin.last k) (Fin.last k) =
    -((xiPartitionFamily Ξ).chains k).Q ⊥ ⊥ at hrate
  change (xiPartitionChain (α := Fin k) Ξ).semigroup t ⊥ ⊥ =
    Real.exp (-(t * -((xiPartitionFamily Ξ).chains k).Q ⊥ ⊥))
  rw [hL, neg_inj.mp hrate, mul_neg, neg_neg]

/-- The first-merger mean uses a fresh sample at the start of the common
calendar clock. Its survival is the physical singleton-state probability. -/
noncomputable def calendarFirstMergerMean (F : PartitionRateFamily)
    (clock : ℝ → ℝ≥0) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi 0, ENNReal.ofReal ((F.chains k).semigroup (clock t : ℝ) ⊥ ⊥)

/-- The singleton-state survival is the actual first exponential hold of the
fresh labelled chain evaluated at the operational clock. -/
theorem calendarFirstMergerMean_xi_hold (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (clock : ℝ → ℝ≥0) (k : ℕ) :
    calendarFirstMergerMean (xiPartitionFamily Ξ) clock k =
      ∫⁻ t in Set.Ioi 0, (expMeasure 1)
        {e | ((clock t : ℝ) : WithTop ℝ) <
          exponentialHold (((xiPartitionFamily Ξ).chains k).rate ⊥) e} := by
  let R := (xiPartitionFamily Ξ).chains k
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  unfold calendarFirstMergerMean
  apply lintegral_congr
  intro t
  rw [xiFreshSample_survival]
  have h := expMeasure_real_exponentialHold_survival (R.rate_nonneg ⊥) (clock t).coe_nonneg
  rw [mul_comm (clock t : ℝ), ← h, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem calendarFirstMergerMean_xi_exit (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (clock : ℝ → ℝ≥0) {n : ℕ} (j : Fin (n + 1)) :
    calendarFirstMergerMean (xiPartitionFamily Ξ) clock (j : ℕ) =
      ∫⁻ t in Set.Ioi 0, ENNReal.ofReal
        (Real.exp ((clock t : ℝ) * (xiBlockChain Ξ n).Q j j)) := by
  unfold calendarFirstMergerMean
  apply lintegral_congr
  intro t
  rw [xiFreshSample_survival]
  have h := xiBlockChain_rate_eq_sample_rate Ξ j
  change -(xiBlockChain Ξ n).Q j j = ((xiPartitionFamily Ξ).chains (j : ℕ)).rate ⊥ at h
  rw [← h, mul_neg, neg_neg]


/-- The source reward excludes both bookkeeping count zero and the absorbed
one-block state. The physical chain of a positive-size sample never has
zero blocks. -/
def spenceLiveCount {n : ℕ} (j : Fin (n + 1)) : ℝ := if 2 ≤ j.val then 1 else 0

private theorem liveReward_eq_count {n : ℕ} (π : Parts n) :
    calendarLiveReward π = ENNReal.ofReal (spenceLiveCount (xiBlockCount π)) := by
  unfold calendarLiveReward spenceLiveCount
  rw [coe_xiBlockCount]
  by_cases hπ : π = ⊤
  · subst π
    have hc : (⊤ : Parts n).parts.card ≤ 1 :=
      (card_le_card (Finpartition.parts_top_subset _)).trans (by simp)
    have hn : ¬2 ≤ (⊤ : Parts n).parts.card := by omega
    simp [hn]
  · have hc : 2 ≤ π.parts.card := by
      by_contra h
      exact hπ (finpartition_eq_top_of_card_parts_le_one π (by omega))
    simp [hπ, hc]

/-- The expected labelled live-state reward is exactly the count-chain
survival against the one-block absorbing boundary. -/
theorem calendarXi_liveReward_eq_blockSemigroup (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (n : ℕ) (t : ℝ≥0) :
    calendarPartitionRewardAt (xiPartitionFamily Ξ) (calendarLiveReward (n := n)) (t : ℝ) =
      ENNReal.ofReal (((xiBlockChain Ξ n).semigroup (t : ℝ) *ᵥ spenceLiveCount) (Fin.last n)) := by
  classical
  let R := (xiPartitionFamily Ξ).chains n
  have hlump := congrFun
    ((xiPartitionChain_lumps_xiBlockChain (Ξ := Ξ) n).semigroup_mulVec_comp (t : ℝ)
      spenceLiveCount) (⊥ : Parts n)
  rw [Function.comp_apply, blockCount_singletons] at hlump
  rw [← hlump, Matrix.mulVec_apply_eq_sum, calendarPartitionRewardAt]
  have hn (j : Fin (n + 1)) : 0 ≤ spenceLiveCount j := by
    unfold spenceLiveCount
    split <;> positivity
  simp_rw [liveReward_eq_count, ← ENNReal.ofReal_mul (hn _)]
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · congr 1
    exact sum_congr rfl fun π _ => mul_comm _ _
  · intro π _
    exact mul_nonneg (hn _) (R.semigroup_nonneg t.coe_nonneg _ _)

private theorem measurable_blockLive (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (n : ℕ) (clock : ℝ → ℝ≥0) (hc : Measurable clock) :
    Measurable (fun t => ((xiBlockChain Ξ n).semigroup (clock t : ℝ) *ᵥ spenceLiveCount)
      (Fin.last n)) := by
  simp_rw [Matrix.mulVec_apply_eq_sum]
  apply Finset.measurable_sum
  intro j _
  have hP : Continuous (fun u => (xiBlockChain Ξ n).semigroup u (Fin.last n) j) :=
    continuous_iff_continuousAt.mpr fun u =>
      ((xiBlockChain Ξ n).hasDerivAt_semigroup u (Fin.last n) j).continuousAt
  exact (hP.measurable.comp (NNReal.continuous_coe.measurable.comp hc)).mul_const _

/-- Calendar MRCA means, expressed as real integrals of positive block-count
survival. -/
theorem calendarXi_mrcaMean_eq_blockIntegral (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (n : ℕ) (clock : ℝ → ℝ≥0) (hc : Measurable clock) :
    (calendarMrcaMean (xiPartitionFamily Ξ) clock n).toReal =
      ∫ t in Set.Ioi 0,
        ((xiBlockChain Ξ n).semigroup (clock t : ℝ) *ᵥ spenceLiveCount) (Fin.last n) := by
  let f (t : ℝ) := ((xiBlockChain Ξ n).semigroup (clock t : ℝ) *ᵥ spenceLiveCount) (Fin.last n)
  have hm : Measurable f := measurable_blockLive Ξ n clock hc
  have hnn (t : ℝ) : 0 ≤ f t := by
    unfold f
    rw [Matrix.mulVec_apply_eq_sum]
    exact sum_nonneg fun j _ => mul_nonneg
      ((xiBlockChain Ξ n).semigroup_nonneg (clock t).coe_nonneg _ _)
      (by unfold spenceLiveCount; split <;> positivity)
  change _ = ∫ t in Set.Ioi 0, f t
  unfold calendarMrcaMean
  simp_rw [calendarXi_liveReward_eq_blockSemigroup]
  change (∫⁻ t in Set.Ioi 0, ENNReal.ofReal (f t)).toReal = _
  rw [← integral_toReal hm.ennreal_ofReal.aemeasurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hnn _)]


open Rhone.Statistics.SpenceSpectrumMatrix

private theorem xiBlockRate_eq_of_coords (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {n m : ℕ} (i j : Fin (n + 1)) (i' j' : Fin (m + 1))
    (hi : i.val = i'.val) (hj : j.val = j'.val) :
    (xiBlockChain Ξ n).Q i j = (xiBlockChain Ξ m).Q i' j' := by
  classical
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by simp [xiBlockQ, blockQ, Fin.ext_iff, hi, hj]

/-- A fresh smaller sample embeds into the larger count chain without
changing any of its block-count transitions. -/
theorem xiBlock_lumps_castLE (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] {k n : ℕ}
    (hkn : k ≤ n) :
    (xiBlockChain Ξ k).Lumps (Fin.castLE (Nat.succ_le_succ hkn)) (xiBlockChain Ξ n) := by
  classical
  intro i j
  by_cases hj : j.val ≤ k
  · let j' : Fin (k + 1) := ⟨j.val, Nat.lt_succ_of_le hj⟩
    have hf : (univ.filter fun x : Fin (k + 1) => Fin.castLE (Nat.succ_le_succ hkn) x = j) =
        {j'} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, Fin.val_castLE]
      rfl
    rw [hf, sum_singleton]
    exact xiBlockRate_eq_of_coords Ξ _ _ _ _ rfl rfl
  · have hf : (univ.filter fun x : Fin (k + 1) => Fin.castLE (Nat.succ_le_succ hkn) x = j) =
        ∅ := by
      ext x
      constructor
      · intro hx
        have hv := congrArg Fin.val (mem_filter.mp hx).2
        have hk := x.isLt
        change x.val = j.val at hv
        exact (hj (by omega)).elim
      · exact fun hx => (Finset.notMem_empty x hx).elim
    rw [hf, sum_empty]
    exact (xiBlockChain_Q_eq_zero_of_lt Ξ (by
      change i.val < j.val
      have hi := i.isLt
      omega)).symm

private theorem xiBlockQ_zero_count (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {n : ℕ} (i : Fin (n + 1)) :
    (xiBlockChain Ξ n).Q i (0 : Fin (n + 1)) = 0 := by
  classical
  by_cases hi : i = 0
  · subst i
    have h := xiBlockChain_rate_of_le_one (Ξ := Ξ) n 0 (by simp)
    change -(xiBlockChain Ξ n).Q 0 0 = 0 at h
    exact neg_eq_zero.mp h
  · have hi' : 0 < i.val := Nat.pos_of_ne_zero fun h => hi (Fin.ext h)
    have he (z : ℕ → ℕ) : 0 < xiColourCount i.val z := by
      unfold xiColourCount
      exact card_pos.mpr ((univ_nonempty_iff.mpr ⟨⟨0, hi'⟩⟩).image _)
    have hset : {z : ℕ → ℕ | xiColourCount i.val z = 0} = ∅ := by
      ext z
      simpa using (he z).ne'
    change (∫ p, xiBlockQ p i 0 ∂Ξ) = 0
    have ht (p : RankedMass) : xiBlockQ p i 0 = 0 := by
      by_cases hp : paintboxCollisionMass p = 0
      · by_cases hi1 : i.val = 1
        · simp [xiBlockQ, hp, blockQ, coalRate_eq_zero (show i.val ≤ 1 by omega)]
        · simp [xiBlockQ, hp, blockQ, Ne.symm hi1, Ne.symm hi]
      · simp [xiBlockQ, hp, hset, Ne.symm hi]
    simp_rw [ht, integral_zero]

private theorem absorbing_diag_zero (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {n : ℕ} {i : Fin (n + 1)} (hi : i.val ≤ 1) :
    (xiBlockChain Ξ n).Q i i = 0 := by
  have h := xiBlockChain_rate_of_le_one (Ξ := Ξ) n i hi
  exact neg_eq_zero.mp h

private theorem live_diag_ne_zero (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (hne : Ξ ≠ 0)
    {n : ℕ} {i : Fin (n + 1)} (hi : 2 ≤ i.val) :
    (xiBlockChain Ξ n).Q i i ≠ 0 := by
  have h := xiBlockChain_rate_pos hne (n := n) (k := i) (by
    simp only [mem_coalesced]
    omega)
  change 0 < -(xiBlockChain Ξ n).Q i i at h
  exact (neg_pos.mp h).ne

/-- The first source column of (U) is the positive-count indicator in
the count chain, which additionally has a zero bookkeeping state. -/
theorem xiSpence_rootColumn (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (hne : Ξ ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) :
    eigenvectors (xiBlockChain Ξ n).Q i ⟨1, by omega⟩ = if i = 0 then 0 else 1 := by
  classical
  let Q := (xiBlockChain Ξ n).Q
  let root : Fin (n + 1) := ⟨1, by omega⟩
  let u : Fin (n + 1) → ℝ := fun k => eigenvectors Q k root
  let v : Fin (n + 1) → ℝ := fun k => if k = 0 then 0 else 1
  have hQ : Q.IsLowerTriangular := fun _ _ h => xiBlockChain_Q_eq_zero_of_lt Ξ h
  have ht : ∀ i j k, j ≤ k → k < i → Q i i = Q j j → Q i k = 0 := by
    intro a b c hbc hca hab
    exact xiBlockChain_Q_eq_zero_of_rate_eq Ξ hbc hca (congrArg Neg.neg hab)
  have hU := mul_eigenvectors_eq Q hQ ht
  have hu : Q *ᵥ u = 0 := by
    funext k
    have he := congrArg (fun W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ => W k root) hU
    have hroot0 : Q root root = 0 := absorbing_diag_zero Ξ (show root.val ≤ 1 by simp [root])
    rw [Matrix.mul_apply, Matrix.mul_diagonal, hroot0, mul_zero] at he
    exact he
  have hv : Q *ᵥ v = 0 := by
    funext k
    rw [Matrix.mulVec_apply_eq_sum]
    have hterm (l : Fin (n + 1)) : Q k l * v l = Q k l := by
      by_cases hl : l = 0
      · subst l
        simp [Q, xiBlockQ_zero_count]
      · simp [v, hl]
    simp_rw [hterm]
    exact (xiBlockChain Ξ n).row_sum k
  change u i = v i
  have hall : ∀ l : ℕ, ∀ k : Fin (n + 1), k.val = l → u k = v k := by
    intro l
    induction l using Nat.strong_induction_on with
    | h l ih =>
      intro k hk
      by_cases hz : k = 0
      · subst k
        simp [u, v, root, eigenvectors_of_lt Q (show (0 : Fin (n + 1)) < root by
          change 0 < 1; omega)]
      · by_cases hroot : k = root
        · subst k
          have hnot : root ≠ 0 := fun h => by
            have he := congrArg Fin.val h
            simp [root] at he
          simp [u, v, hnot]
        · have hk2 : 2 ≤ k.val := by
            have h0 : k.val ≠ 0 := fun hh => hz (Fin.ext hh)
            have h1 : k.val ≠ 1 := fun hh => hroot (Fin.ext hh)
            omega
          have hsum : (∑ j, Q k j * (u j - v j)) = 0 := by
            have hU0 := congrFun hu k
            have hV0 := congrFun hv k
            simp only [Matrix.mulVec_apply_eq_sum, Pi.zero_apply] at hU0 hV0
            simp_rw [mul_sub, sum_sub_distrib, hU0, hV0, sub_zero]
          rw [sum_eq_single k] at hsum
          · exact sub_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left (live_diag_ne_zero Ξ hne hk2))
          · intro j _ hj
            rcases lt_or_gt_of_ne hj with hlt | hlt
            · rw [ih j.val (by omega) j rfl, sub_self, mul_zero]
            · rw [hQ hlt, zero_mul]
          · exact fun hh => (hh (mem_univ _)).elim
  exact hall i.val i rfl


private theorem boundary_eigenvector_row (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] {n : ℕ}
    {i j : Fin (n + 1)} (hi : i.val ≤ 1) (hij : i ≠ j) :
    eigenvectors (xiBlockChain Ξ n).Q i j = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact eigenvectors_of_lt _ hlt
  · exact eigenvectors_of_tie _ hlt
      ((absorbing_diag_zero Ξ hi).trans (absorbing_diag_zero Ξ (by omega)).symm)

private theorem boundary_inverse_mulVec (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] {n : ℕ}
    (v : Fin (n + 1) → ℝ) {j : Fin (n + 1)} (hj : j.val ≤ 1) :
    ((eigenvectors (xiBlockChain Ξ n).Q)⁻¹ *ᵥ v) j = v j := by
  let U := eigenvectors (xiBlockChain Ξ n).Q
  have hU : IsUnit U.det := by
    rw [show U.det = 1 from eigenvectors_det _]
    exact isUnit_one
  have he : U *ᵥ (U⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
  have he' := congrFun he j
  rw [Matrix.mulVec_apply_eq_sum, sum_eq_single j] at he'
  · simpa [U] using he'
  · intro k _ hkj
    rw [show U j k = 0 from boundary_eigenvector_row Ξ hj hkj.symm, zero_mul]
  · exact fun h => (h (mem_univ _)).elim

/-- The source coefficient `-(UD)ᵢⱼ` in count indices. Zero and one are
padded with zero so no infinite absorbing-state integral enters the product. -/
noncomputable def spenceFirstMergerMatrix (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {n : ℕ} (hn : 1 ≤ n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  let U := eigenvectors (xiBlockChain Ξ n).Q
  let root : Fin (n + 1) := ⟨1, by omega⟩
  fun i j => if 2 ≤ i.val ∧ 2 ≤ j.val then -(U i j * U⁻¹ j root) else 0

theorem xiLiveExposure_eq_source_L (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (hne : Ξ ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) {i : Fin (n + 1)} (hi : 2 ≤ i.val) (j : Fin (n + 1)) :
    exposureWeights (xiBlockChain Ξ n).Q spenceLiveCount i j =
      spenceFirstMergerMatrix Ξ hn i j := by
  let Q := (xiBlockChain Ξ n).Q
  let U := eigenvectors Q
  let root : Fin (n + 1) := ⟨1, by omega⟩
  by_cases hj : 2 ≤ j.val
  · have hU : IsUnit U.det := by
      rw [show U.det = 1 from eigenvectors_det _]
      exact isUnit_one
    have hdec : (spenceLiveCount : Fin (n + 1) → ℝ) =
        U *ᵥ Pi.single root (1 : ℝ) - Pi.single root 1 := by
      funext k
      rw [Pi.sub_apply, Matrix.mulVec_single_one]
      change spenceLiveCount k = U k root - (Pi.single root 1 : Fin (n + 1) → ℝ) k
      rw [show U k root = if k = 0 then 0 else 1 from xiSpence_rootColumn Ξ hne hn k]
      by_cases hz : k = 0
      · subst k
        have hnot : (0 : Fin (n + 1)) ≠ root := by
          intro h
          have e := congrArg Fin.val h
          simp [root] at e
        simp [spenceLiveCount, Pi.single_eq_of_ne hnot]
      · by_cases hroot : k = root
        · subst k
          simp [spenceLiveCount, root, hz]
        · have hk : 2 ≤ k.val := by
            have h0 : k.val ≠ 0 := fun h => hz (Fin.ext h)
            have h1 : k.val ≠ 1 := fun h => hroot (Fin.ext h)
            omega
          simp [spenceLiveCount, hk, hz, Pi.single_eq_of_ne hroot]
    have hcoord := congrFun (congrArg (fun v => U⁻¹ *ᵥ v) hdec) j
    rw [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU,
      Matrix.one_mulVec, Matrix.mulVec_single_one] at hcoord
    have hjr : j ≠ root := by
      intro h
      subst j
      simp [root] at hj
    rw [Pi.single_eq_of_ne hjr, zero_sub] at hcoord
    change U i j * (U⁻¹ *ᵥ spenceLiveCount) j =
      if 2 ≤ i.val ∧ 2 ≤ j.val then -(U i j * U⁻¹ j root) else 0
    rw [hcoord, ite_eq_left ⟨hi, hj⟩]
    simp [Matrix.col, mul_neg]
  · have hzero := boundary_inverse_mulVec Ξ (spenceLiveCount : Fin (n + 1) → ℝ)
      (j := j) (by omega)
    rw [spenceLiveCount, ite_eq_right hj] at hzero
    simp [exposureWeights, spenceFirstMergerMatrix, hj, hzero]

private theorem xiFirstMergerExp_measurable (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {n : ℕ} (j : Fin (n + 1)) (clock : ℝ → ℝ≥0) (hc : Measurable clock) :
    Measurable (fun t => Real.exp ((clock t : ℝ) * (xiBlockChain Ξ n).Q j j)) :=
  Real.continuous_exp.measurable.comp ((NNReal.continuous_coe.measurable.comp hc).mul_const _)

private theorem xiFirstMergerExp_integrable (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {n : ℕ} (j : Fin (n + 1)) (clock : ℝ → ℝ≥0) (hc : Measurable clock)
    (hfin : calendarFirstMergerMean (xiPartitionFamily Ξ) clock j.val < ⊤) :
    Integrable (fun t => Real.exp ((clock t : ℝ) * (xiBlockChain Ξ n).Q j j))
      (volume.restrict (Set.Ioi 0)) := by
  rw [calendarFirstMergerMean_xi_exit Ξ clock j] at hfin
  have hm := xiFirstMergerExp_measurable Ξ j clock hc
  have h := integrable_toReal_of_lintegral_ne_top hm.ennreal_ofReal.aemeasurable hfin.ne
  simp_rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h
  exact h

private theorem xiFirstMergerMean_toReal (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {n : ℕ} (j : Fin (n + 1)) (clock : ℝ → ℝ≥0) (hc : Measurable clock) :
    (calendarFirstMergerMean (xiPartitionFamily Ξ) clock j.val).toReal =
      ∫ t in Set.Ioi 0, Real.exp ((clock t : ℝ) * (xiBlockChain Ξ n).Q j j) := by
  rw [calendarFirstMergerMean_xi_exit Ξ clock j]
  rw [← integral_toReal (xiFirstMergerExp_measurable Ξ j clock hc).ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)]

/-- Spence Lemma 2.6 on the actual calendar partition law, with the
same ambient count generator for every fresh subsample. -/
theorem xiCalendarMrca_eq_source_L (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (hne : Ξ ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) (hi : 2 ≤ i.val)
    (clock : ℝ → ℝ≥0) (hc : Measurable clock)
    (hfin : ∀ j : Fin (n + 1), 2 ≤ j.val →
      calendarFirstMergerMean (xiPartitionFamily Ξ) clock j.val < ⊤) :
    (calendarMrcaMean (xiPartitionFamily Ξ) clock i.val).toReal =
      ∑ j : Fin (n + 1), spenceFirstMergerMatrix Ξ hn i j *
        (calendarFirstMergerMean (xiPartitionFamily Ξ) clock j.val).toReal := by
  have hkn : i.val ≤ n := by omega
  let cast := Fin.castLE (Nat.succ_le_succ hkn)
  have hlump (t : ℝ) :
      ((xiBlockChain Ξ i.val).semigroup t *ᵥ spenceLiveCount) (Fin.last i.val) =
        ((xiBlockChain Ξ n).semigroup t *ᵥ spenceLiveCount) i := by
    have h := congrFun ((xiBlock_lumps_castLE Ξ hkn).semigroup_mulVec_comp t spenceLiveCount)
      (Fin.last i.val)
    have hval : cast (Fin.last i.val) = i := Fin.ext rfl
    change _ = (_ : Fin (n + 1) → ℝ) (cast (Fin.last i.val)) at h
    rw [hval] at h
    exact h
  rw [calendarXi_mrcaMean_eq_blockIntegral Ξ i.val clock hc]
  simp_rw [hlump]
  rw [integral_xiBlockChain_semigroup_mulVec]
  · simp_rw [xiLiveExposure_eq_source_L Ξ hne hn hi, ← xiFirstMergerMean_toReal Ξ _ clock hc]
  · intro j hj
    rw [xiLiveExposure_eq_source_L Ξ hne hn hi] at hj
    have hj2 : 2 ≤ j.val := by
      by_contra hj2
      exact hj (by simp [spenceFirstMergerMatrix, hj2])
    exact xiFirstMergerExp_integrable Ξ j clock hc (hfin j hj2)



private theorem xi_nonzero_of_finite_firstPair (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (clock : ℝ → ℝ≥0) (hf : calendarFirstMergerMean (xiPartitionFamily Ξ) clock 2 < ⊤) :
    Ξ ≠ 0 := by
  intro h
  subst Ξ
  have hQ : (xiBlockChain (0 : Measure RankedMass) 2).Q (Fin.last 2) (Fin.last 2) = 0 := by
    simp [xiBlockChain_Q, xiBlockRate]
  change calendarFirstMergerMean (xiPartitionFamily (0 : Measure RankedMass)) clock
    (Fin.last 2).val < ⊤ at hf
  rw [calendarFirstMergerMean_xi_exit _ clock (Fin.last 2), hQ] at hf
  simp [Real.volume_Ioi] at hf

noncomputable def spenceFirstMergerProduct (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] {n : ℕ}
    (hn : 2 ≤ n) (clock : ℝ → ℝ≥0) (k : ℕ) : ℝ :=
  if hk : k ≤ n then
    ∑ j : Fin (n + 1), spenceFirstMergerMatrix Ξ (show 1 ≤ n by omega) ⟨k, by omega⟩ j *
      (calendarFirstMergerMean (xiPartitionFamily Ξ) clock j.val).toReal
  else 0

/-- Spence, Kamm and Song, arXiv v2, Theorem 2.1 and Lemmas 2.3–2.6.
The proper-bin mean of physical calendar marks is the source `BC` row
applied to the `−UD` transformation of the fresh first-merger means.
The coefficient uses the printed recurrence at distinct rates and the
proved zero extension at ties. -/
theorem xiCalendarMarkedSpectrum_eq_spence_firstMerger_clock
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] {n i : ℕ}
    (hn : 2 ≤ n) (clock : ℝ → ℝ≥0) (hc : Measurable clock) (θ : ℝ≥0) (hi : 0 < i) (hin : i < n)
    (hfin : ∀ k ∈ Icc 2 n,
      calendarFirstMergerMean (xiPartitionFamily Ξ) clock k < ⊤) :
    (∫ z : MarkedPartitionPairwise.Observation n,
        BolthausenSznitmanSpectrum.spectrumCount i z.2
        ∂calendarMarkedLaw ((xiPartitionFamily Ξ).chains n) clock
          hc θ) =
      (θ : ℝ) / 2 * ∑ k ∈ Icc 2 n,
        spenceMrcaCoefficient n i k * spenceFirstMergerProduct Ξ hn clock k := by
  have hpair : calendarFirstMergerMean (xiPartitionFamily Ξ) clock 2 < ⊤ :=
    hfin 2 (mem_Icc.mpr ⟨le_rfl, hn⟩)
  have hΞ := xi_nonzero_of_finite_firstPair Ξ clock hpair
  let R := (xiPartitionFamily Ξ).chains n
  have hLive : (∫⁻ p, R.timeChangedCost clock calendarLiveReward p ∂R.jumpHoldLaw ⊥) < ⊤ :=
    (calendarLiveTime_le_two_tip (xiPartitionFamily Ξ) n clock hc).trans_lt
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hpair)
  rw [calendar_marked_spectrum_mean R clock hc θ i hLive]
  change (θ : ℝ) / 2 * (calendarBinMean (xiPartitionFamily Ξ) clock n i).toReal = _
  rw [calendarBinMean_eq_spence_matrix (xiPartitionFamily Ξ) clock hc hpair hi hin]
  congr 1
  apply sum_congr rfl
  intro k hk
  congr 1
  have hk2 := (mem_Icc.mp hk).1
  have hkn := (mem_Icc.mp hk).2
  let idx : Fin (n + 1) := ⟨k, by omega⟩
  rw [spenceFirstMergerProduct, dite_eq_left hkn]
  exact xiCalendarMrca_eq_source_L Ξ hΞ (by omega) idx hk2 clock
    hc fun j hj =>
      hfin j.val (mem_Icc.mpr ⟨hj, show j.val ≤ n by omega⟩)

/-- The source deterministic-rate multiplier clock is an instance of the
measurable common-clock factorization. -/
theorem xiCalendarMarkedSpectrum_eq_spence_firstMerger
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] {n i : ℕ} {ν : ℝ → ℝ}
    (hn : 2 ≤ n) (hν : IsSizeFunction ν) (θ : ℝ≥0) (hi : 0 < i) (hin : i < n)
    (hfin : ∀ k ∈ Icc 2 n,
      calendarFirstMergerMean (xiPartitionFamily Ξ) (blockCalendarClock ν) k < ⊤) :
    (∫ z : MarkedPartitionPairwise.Observation n,
        BolthausenSznitmanSpectrum.spectrumCount i z.2
        ∂calendarMarkedLaw ((xiPartitionFamily Ξ).chains n) (blockCalendarClock ν)
          hν.blockCalendarClock_measurable θ) =
      (θ : ℝ) / 2 * ∑ k ∈ Icc 2 n,
        spenceMrcaCoefficient n i k * spenceFirstMergerProduct Ξ hn (blockCalendarClock ν) k :=
  xiCalendarMarkedSpectrum_eq_spence_firstMerger_clock Ξ hn (blockCalendarClock ν)
    hν.blockCalendarClock_measurable θ hi hin hfin

/-- The physical finite Λ partition law is the single-family Ξ specialization.
The calendar clock, fresh first-merger means and marks are unchanged. -/
theorem lambdaCalendarMarkedSpectrum_eq_spence_firstMerger_clock
    (Λ : Measure ℝ) (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) {n i : ℕ}
    (hn : 2 ≤ n) (clock : ℝ → ℝ≥0) (hc : Measurable clock) (θ : ℝ≥0) (hi : 0 < i) (hin : i < n)
    (hfin : ∀ k ∈ Icc 2 n,
      calendarFirstMergerMean (PartitionRateFamily.ofLambda Λ hΛ) clock k < ⊤) :
    let : IsFiniteMeasure (lambdaRankedMeasure Λ) := isFiniteMeasure_lambdaRankedMeasure Λ hΛ
    (∫ z : MarkedPartitionPairwise.Observation n,
        BolthausenSznitmanSpectrum.spectrumCount i z.2
        ∂calendarMarkedLaw ((PartitionRateFamily.ofLambda Λ hΛ).chains n) clock
          hc θ) =
      (θ : ℝ) / 2 * ∑ k ∈ Icc 2 n,
        spenceMrcaCoefficient n i k *
          spenceFirstMergerProduct (lambdaRankedMeasure Λ) hn clock k := by
  let : IsFiniteMeasure (lambdaRankedMeasure Λ) := isFiniteMeasure_lambdaRankedMeasure Λ hΛ
  have hfamily := xiPartitionFamily_lambdaRankedMeasure_eq_ofLambda Λ hΛ
  rw [← hfamily] at hfin ⊢
  exact xiCalendarMarkedSpectrum_eq_spence_firstMerger_clock
    (lambdaRankedMeasure Λ) hn clock hc θ hi hin hfin

/-- The source deterministic Λ size clock is the corresponding measurable-clock instance. -/
theorem lambdaCalendarMarkedSpectrum_eq_spence_firstMerger
    (Λ : Measure ℝ) (hΛ : Λ (Set.Icc 0 1) ≠ ⊤) {n i : ℕ} {ν : ℝ → ℝ}
    (hn : 2 ≤ n) (hν : IsSizeFunction ν) (θ : ℝ≥0) (hi : 0 < i) (hin : i < n)
    (hfin : ∀ k ∈ Icc 2 n,
      calendarFirstMergerMean (PartitionRateFamily.ofLambda Λ hΛ) (blockCalendarClock ν) k < ⊤) :
    let : IsFiniteMeasure (lambdaRankedMeasure Λ) := isFiniteMeasure_lambdaRankedMeasure Λ hΛ
    (∫ z : MarkedPartitionPairwise.Observation n,
        BolthausenSznitmanSpectrum.spectrumCount i z.2
        ∂calendarMarkedLaw ((PartitionRateFamily.ofLambda Λ hΛ).chains n) (blockCalendarClock ν)
          hν.blockCalendarClock_measurable θ) =
      (θ : ℝ) / 2 * ∑ k ∈ Icc 2 n,
        spenceMrcaCoefficient n i k *
          spenceFirstMergerProduct (lambdaRankedMeasure Λ) hn (blockCalendarClock ν) k :=
  lambdaCalendarMarkedSpectrum_eq_spence_firstMerger_clock Λ hΛ hn (blockCalendarClock ν)
    hν.blockCalendarClock_measurable θ hi hin hfin

end Rhone.Statistics.CalendarPartitionSpectrum
