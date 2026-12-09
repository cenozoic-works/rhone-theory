/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.KingmanChain
public import Rhone.Coalescent.KingmanPathMoments
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Uniform occupation-time tails for Kingman's finite coalescent -/

@[expose] public section

namespace Rhone.Coalescent

open Finset MeasureTheory MarkovChain
open scoped ENNReal

noncomputable def kingmanTimeAbove (n b : ℕ)
    (p : (ℕ → Fin (n + 1)) × (ℕ → ℝ)) : ℝ≥0∞ :=
  (blockChain n).costBefore (coalesced n) (fun k => if b < (k : ℕ) then 1 else 0) p

theorem measurable_kingmanTimeAbove (n b : ℕ) : Measurable (kingmanTimeAbove n b) := by
  unfold kingmanTimeAbove RateChain.costBefore RateChain.holdTime
  apply Measurable.tsum
  intro k
  have hf : Measurable (fun p : (ℕ → Fin (n + 1)) × (ℕ → ℝ) => p.1 k) :=
    (measurable_pi_apply k).comp measurable_fst
  have hg : Measurable (fun p : (ℕ → Fin (n + 1)) × (ℕ → ℝ) => p.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  have hc : Measurable (fun j : Fin (n + 1) => if b < (j : ℕ) then (1 : ℝ) else 0) :=
    Measurable.of_discrete
  have hr : Measurable (blockChain n).rate := Measurable.of_discrete
  exact Measurable.ite (hf (MeasurableSet.of_discrete)) measurable_const
    (((hc.comp hf).mul (hg.div (hr.comp hf))).ennreal_ofReal)

theorem lintegral_kingmanTimeAbove (n b : ℕ) (hb : 1 ≤ b) (k : Fin (n + 1)) :
    ∫⁻ p, kingmanTimeAbove n b p ∂(blockChain n).jumpHoldLaw k =
      ENNReal.ofReal (∑ j ∈ Icc (b + 1) (k : ℕ), (holdingTime j : ℝ)) := by
  simp only [kingmanTimeAbove]
  rw [RateChain.lintegral_costBefore (blockChain_isAbsorbingSet n)
    (blockChain_reaches n) (by intro y; split_ifs <;> norm_num),
    blockChain_expectedCost n (fun j => if b < j then 1 else 0)]
  congr 1
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [mem_filter, mem_Icc]
  omega

theorem sum_holdingTime_tail (b k : ℕ) (hb : 1 ≤ b) (hbk : b ≤ k) :
    (∑ j ∈ Icc (b + 1) k, (holdingTime j : ℝ)) = 2 * ((1 : ℝ) / b - 1 / k) := by
  have hsub : Icc 2 b ⊆ Icc 2 k := fun j hj =>
    mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans hbk⟩
  have hsdiff : Icc 2 k \ Icc 2 b = Icc (b + 1) k := by
    ext j
    simp only [mem_sdiff, mem_Icc]
    omega
  have hsum := Finset.sum_sdiff_eq_sub (f := fun j => (holdingTime j : ℝ)) hsub
  rw [hsdiff] at hsum
  have hn : (∑ j ∈ Icc 2 k, (holdingTime j : ℝ)) = (expTMRCA k : ℝ) := by
    simp [expTMRCA]
  have hm : (∑ j ∈ Icc 2 b, (holdingTime j : ℝ)) = (expTMRCA b : ℝ) := by
    simp [expTMRCA]
  rw [hsum, hn, hm, expTMRCA_eq (hb.trans hbk), expTMRCA_eq hb]
  push_cast
  ring

theorem lintegral_kingmanTimeAbove_le (n b : ℕ) (hb : 1 ≤ b) (k : Fin (n + 1)) :
    ∫⁻ p, kingmanTimeAbove n b p ∂(blockChain n).jumpHoldLaw k ≤
      ENNReal.ofReal (2 / (b : ℝ)) := by
  rw [lintegral_kingmanTimeAbove n b hb k]
  apply ENNReal.ofReal_le_ofReal
  by_cases hbk : b ≤ (k : ℕ)
  · rw [sum_holdingTime_tail b k hb hbk]
    have : 0 ≤ (1 : ℝ) / (k : ℕ) := by positivity
    simp only [div_eq_mul_inv] at *
    nlinarith
  · rw [Icc_eq_empty (by omega), sum_empty]
    positivity

theorem kingmanTimeAbove_tail_bound (n b : ℕ) (hb : 1 ≤ b) (k : Fin (n + 1))
    (t : ℝ) (ht : 0 < t) :
    (blockChain n).jumpHoldLaw k {p | ENNReal.ofReal t ≤ kingmanTimeAbove n b p} ≤
      ENNReal.ofReal (2 / (b : ℝ)) / ENNReal.ofReal t := by
  exact (meas_ge_le_lintegral_div (measurable_kingmanTimeAbove n b).aemeasurable
    (by positivity) ENNReal.ofReal_ne_top).trans
    (ENNReal.div_le_div_right (lintegral_kingmanTimeAbove_le n b hb k) _)

noncomputable def kingmanJumpIndex (n : ℕ) (t : ℝ)
    (p : (ℕ → Fin (n + 1)) × (ℕ → ℝ)) : ℕ :=
  (range (n + 1)).sup' nonempty_range_add_one
    (fun j => if (blockChain n).jumpTime p j ≤ t then j else 0)

noncomputable def kingmanBlockPath (n : ℕ) (t : ℝ)
    (p : (ℕ → Fin (n + 1)) × (ℕ → ℝ)) : Fin (n + 1) :=
  p.1 (kingmanJumpIndex n t p)

theorem measurable_kingmanJumpIndex (n : ℕ) (t : ℝ) :
    Measurable (kingmanJumpIndex n t) := by
  classical
  apply Finset.measurable_range_sup''
  intro j _
  apply Measurable.ite ?_ measurable_const measurable_const
  apply measurableSet_le ?_ measurable_const
  unfold RateChain.jumpTime
  apply Finset.measurable_sum
  intro k _
  unfold RateChain.holdTime
  have hf : Measurable (fun p : (ℕ → Fin (n + 1)) × (ℕ → ℝ) => p.1 k) :=
    (measurable_pi_apply k).comp measurable_fst
  exact ((measurable_pi_apply k).comp measurable_snd).div
    ((Measurable.of_discrete (f := (blockChain n).rate)).comp hf)

theorem measurable_kingmanBlockPath (n : ℕ) (t : ℝ) :
    Measurable (kingmanBlockPath n t) := by
  apply measurable_to_countable'
  intro a
  have heq : (kingmanBlockPath n t) ⁻¹' {a} = ⋃ j : ℕ,
      {p | kingmanJumpIndex n t p = j} ∩ {p | p.1 j = a} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_ofPred_eq, kingmanBlockPath]
    exact ⟨fun h => ⟨kingmanJumpIndex n t p, rfl, h⟩,
      fun ⟨j, hj, ha⟩ => by rw [hj]; exact ha⟩
  rw [heq]
  apply MeasurableSet.iUnion
  intro j
  have hf : Measurable (fun p : (ℕ → Fin (n + 1)) × (ℕ → ℝ) => p.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  exact ((measurable_kingmanJumpIndex n t) (measurableSet_singleton j)).inter
    (measurableSet_eq_fun hf measurable_const)

theorem kingmanJumpIndex_mono (n : ℕ)
    (p : (ℕ → Fin (n + 1)) × (ℕ → ℝ)) : Monotone (fun t => kingmanJumpIndex n t p) := by
  classical
  intro s t hst
  apply (Finset.sup'_le_iff _ _).mpr
  intro j hj
  by_cases hs : (blockChain n).jumpTime p j ≤ s
  · rw [ite_eq_left hs]
    have ht := hs.trans hst
    calc
      j = (if (blockChain n).jumpTime p j ≤ t then j else 0) := (ite_eq_left ht).symm
      _ ≤ _ := Finset.le_sup'
        (fun i => if (blockChain n).jumpTime p i ≤ t then i else 0) hj
  · rw [ite_eq_right hs]
    exact Nat.zero_le _

theorem kingmanBlockPath_antitone (n : ℕ)
    (p : (ℕ → Fin (n + 1)) × (ℕ → ℝ))
    (hp : ∀ k : ℕ, (p.1 k : ℕ) = max (n - k) (min n 1)) :
    Antitone (fun t => (kingmanBlockPath n t p : ℕ)) := by
  intro s t hst
  simp only [kingmanBlockPath, hp]
  have hindex : kingmanJumpIndex n s p ≤ kingmanJumpIndex n t p :=
    kingmanJumpIndex_mono n p hst
  omega

theorem kingmanBlockPath_le_timeAbove (n b : ℕ) (hb : 1 ≤ b) (t : ℝ)
    (p : (ℕ → Fin (n + 1)) × (ℕ → ℝ))
    (hp : ∀ k : ℕ, (p.1 k : ℕ) = max (n - k) (min n 1))
    (h : b < (kingmanBlockPath n t p : ℕ)) :
    ENNReal.ofReal t ≤ kingmanTimeAbove n b p := by
  classical
  let j := kingmanJumpIndex n t p
  have hjcount : b < max (n - j) (min n 1) := by
    simpa only [kingmanBlockPath, hp] using h
  have hj : j < n := by omega
  have hjnext : t < (blockChain n).jumpTime p (j + 1) := by
    by_contra hn
    have hn' : (blockChain n).jumpTime p (j + 1) ≤ t := not_lt.mp hn
    have hle : j + 1 ≤ j := by
      calc
        j + 1 = (if (blockChain n).jumpTime p (j + 1) ≤ t then j + 1 else 0) :=
          (ite_eq_left hn').symm
        _ ≤ j := Finset.le_sup'
          (fun i => if (blockChain n).jumpTime p i ≤ t then i else 0)
          (mem_range.mpr (show j + 1 < n + 1 by omega))
    omega
  have hs : ∀ m : ℕ, ENNReal.ofReal ((blockChain n).jumpTime p m) ≤
      ∑ l ∈ range m, ENNReal.ofReal ((blockChain n).holdTime p l) := by
    intro m
    induction m with
    | zero => simp [RateChain.jumpTime]
    | succ m ih =>
      simp only [RateChain.jumpTime, sum_range_succ] at ih ⊢
      exact ENNReal.ofReal_add_le.trans (add_le_add ih le_rfl)
  apply (ENNReal.ofReal_le_ofReal hjnext.le).trans
  apply (hs (j + 1)).trans
  have heq : (∑ l ∈ range (j + 1), ENNReal.ofReal ((blockChain n).holdTime p l)) =
      ∑ l ∈ range (j + 1), (if p.1 l ∈ coalesced n then (0 : ℝ≥0∞) else
        ENNReal.ofReal ((if b < (p.1 l : ℕ) then 1 else 0) * (blockChain n).holdTime p l)) := by
    apply sum_congr rfl
    intro l hl
    have hbl : b < (p.1 l : ℕ) := by
      rw [hp]
      have := mem_range.mp hl
      omega
    have hnot : p.1 l ∉ coalesced n := by rw [mem_coalesced]; omega
    simp only [hnot, ite_false, hbl, ite_true, one_mul]
  rw [heq]
  exact ENNReal.sum_le_tsum _

theorem kingmanBlockPath_tail_bound (n b : ℕ) (hb : 1 ≤ b) (t : ℝ) (ht : 0 < t) :
    (blockChain n).jumpHoldLaw (Fin.last n) {p | b < (kingmanBlockPath n t p : ℕ)} ≤
      ENNReal.ofReal (2 / (b : ℝ)) / ENNReal.ofReal t := by
  have hp : ∀ᵐ p ∂(blockChain n).jumpHoldLaw (Fin.last n),
      ∀ k : ℕ, (p.1 k : ℕ) = max (n - k) (min n 1) := by
    rw [RateChain.jumpHoldLaw]
    exact Measure.quasiMeasurePreserving_fst.ae (blockChain_path_countdown n)
  apply (measure_mono_ae ?_).trans (kingmanTimeAbove_tail_bound n b hb (Fin.last n) t ht)
  filter_upwards [hp] with p hpp hmem
  exact kingmanBlockPath_le_timeAbove n b hb t p hpp hmem

theorem kingmanBlockPath_uniform_tightness (t ε : ℝ) (ht : 0 < t) (hε : 0 < ε) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ n : ℕ,
      (blockChain n).jumpHoldLaw (Fin.last n) {p | b < (kingmanBlockPath n t p : ℕ)} ≤
        ENNReal.ofReal ε := by
  obtain ⟨b, hb⟩ := exists_nat_gt (max 1 (2 / (ε * t)))
  have hbp : 0 < (b : ℝ) := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hb)
  have hbNat : 1 ≤ b := by exact_mod_cast hbp
  refine ⟨b, hbNat, fun n => (kingmanBlockPath_tail_bound n b hbNat t ht).trans ?_⟩
  rw [← ENNReal.ofReal_div_of_pos ht]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ ht).mpr
  apply (div_le_iff₀ hbp).mpr
  have hbound : 2 < (b : ℝ) * (ε * t) :=
    (div_lt_iff₀ (mul_pos hε ht)).mp ((le_max_right _ _).trans_lt hb)
  nlinarith

end Rhone.Coalescent
