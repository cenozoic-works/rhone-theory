/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Lambda.CDIKingmanTail
public import Rhone.Coalescent.Lambda.CDIPrefixTightness
public import Rhone.Coalescent.ExchangeablePartition.FinitePartitionLimit
public import Rhone.MarkovChain.Semigroup
public import Rhone.MarkovChain.Trajectory

/-! # Semigroup tail bounds for Kingman's block-counting chain -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory MarkovChain Finset Set
open scoped ENNReal ExchangeablePartition

theorem rateChain_tail_bound_of_generator {S : Type*} [Fintype S] [DecidableEq S]
    (R : RateChain S) (g u : S → ℝ) (hu : ∀ y, 0 ≤ u y)
    (hQu : ∀ y, ∑ z, R.Q y z * u z = -g y)
    (hQg : ∀ y, ∑ z, R.Q y z * g z ≤ 0) (x : S) (t : ℝ) (ht : 0 ≤ t) :
    t * (∑ y, R.semigroup t x y * g y) ≤ u x := by
  let F : ℝ → ℝ := fun s => ∑ y, R.semigroup s x y * u y
  let H : ℝ → ℝ := fun s => ∑ y, R.semigroup s x y * g y
  let D : ℝ → ℝ := fun s =>
    s * ∑ y, R.semigroup s x y * (∑ z, R.Q y z * g z)
  have hd (f : S → ℝ) (s : ℝ) :
      HasDerivAt (fun s => ∑ y, R.semigroup s x y * f y)
        (∑ y, R.semigroup s x y * (∑ z, R.Q y z * f z)) s := by
    have h := HasDerivAt.fun_sum (u := univ)
      (fun y _ => (R.hasDerivAt_semigroup s x y).mul_const (f y))
    convert h using 1
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro z _
    ring
  have hF (s : ℝ) : HasDerivAt F (-H s) s := by
    have h := hd u s
    simp_rw [hQu, mul_neg] at h
    simpa only [F, H, Finset.sum_neg_distrib] using h
  have hD (s : ℝ) : HasDerivAt (fun s => F s + s * H s) (D s) s := by
    have h := (hF s).add ((hasDerivAt_id s).mul (hd g s))
    convert h using 1
    · rfl
    · dsimp only [H, D, id_eq]
      ring
  have hD0 (s : ℝ) (hs : 0 ≤ s) : D s ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos hs
    exact sum_nonpos fun y _ =>
      mul_nonpos_of_nonneg_of_nonpos (R.semigroup_nonneg hs x y) (hQg y)
  have hanti : AntitoneOn (fun s => F s + s * H s) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr (fun s => (hD s).continuousAt)).continuousOn
    · exact (show Differentiable ℝ (fun s => F s + s * H s) from
        fun s => (hD s).differentiableAt).differentiableOn
    · intro s hs
      rw [(hD s).deriv]
      exact hD0 s (interior_subset hs)
  have hbound := hanti (show (0 : ℝ) ∈ Set.Ici 0 by simp) ht ht
  have hzero : F 0 = u x := by simp [F, R.semigroup_zero, Matrix.one_apply]
  have hnonneg : 0 ≤ F t :=
    sum_nonneg fun y _ => mul_nonneg (R.semigroup_nonneg ht x y) (hu y)
  simp only [zero_mul, add_zero, hzero] at hbound
  change t * H t ≤ u x
  linarith

noncomputable def kingmanTailTest (n b : ℕ) (k : Fin (n + 1)) : ℝ :=
  if b < (k : ℕ) then 1 else 0

theorem kingmanTailTest_generator_nonpos (n b : ℕ) (k : Fin (n + 1)) :
    ∑ j, (blockChain n).Q k j * kingmanTailTest n b j ≤ 0 := by
  by_cases hk : 1 ≤ (k : ℕ)
  · rw [blockChain_Q, sum_blockQ_mul n k hk]
    apply mul_nonpos_of_nonneg_of_nonpos
    · exact_mod_cast coalRate_nonneg k
    · unfold kingmanTailTest
      split_ifs <;> norm_num at *
      omega
  · have hcoal : coalRate (k : ℕ) = 0 := coalRate_eq_zero (by omega)
    simp [blockChain_Q, blockQ, hcoal]

theorem kingmanTailPotential_generator (n b : ℕ) (hb : 1 ≤ b) (k : Fin (n + 1)) :
    ∑ j, (blockChain n).Q k j *
      (blockChain n).expectedCost (coalesced n) (kingmanTailTest n b) j =
      -kingmanTailTest n b k := by
  by_cases hk : k ∈ coalesced n
  · have hk1 := mem_coalesced.mp hk
    have hcoal : coalRate (k : ℕ) = 0 := coalRate_eq_zero hk1
    simp [blockChain_Q, blockQ, hcoal, kingmanTailTest, show ¬b < (k : ℕ) by omega]
  · exact RateChain.expectedCost_generator (blockChain_isAbsorbingSet n)
      (blockChain_reaches n) (kingmanTailTest n b) hk (blockChain_rate_pos hk).ne'

theorem kingmanTailPotential_le (n b : ℕ) (hb : 1 ≤ b) (k : Fin (n + 1)) :
    (blockChain n).expectedCost (coalesced n) (kingmanTailTest n b) k ≤ 2 / (b : ℝ) := by
  have h := lintegral_kingmanTimeAbove_le n b hb k
  simp only [kingmanTimeAbove] at h
  rw [RateChain.lintegral_costBefore (blockChain_isAbsorbingSet n)
    (blockChain_reaches n) (by intro j; split_ifs <;> norm_num)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

theorem kingman_semigroup_tail_sum_le (n b : ℕ) (hb : 1 ≤ b)
    (k : Fin (n + 1)) (t : ℝ) (ht : 0 < t) :
    ∑ j, (blockChain n).semigroup t k j * kingmanTailTest n b j ≤
      2 / (b : ℝ) / t := by
  apply (le_div_iff₀ ht).mpr
  rw [mul_comm]
  exact (rateChain_tail_bound_of_generator (blockChain n) (kingmanTailTest n b)
    ((blockChain n).expectedCost (coalesced n) (kingmanTailTest n b))
    (RateChain.expectedCost_nonneg _ _ (by intro j; unfold kingmanTailTest; positivity))
    (kingmanTailPotential_generator n b hb) (kingmanTailTest_generator_nonpos n b)
    k t ht.le).trans (kingmanTailPotential_le n b hb k)

theorem kingman_semigroup_kernel_tail_le (n b : ℕ) (hb : 1 ≤ b)
    (k : Fin (n + 1)) (t : ℝ) (ht : 0 < t) :
    ((blockChain n).semigroupChain t ht.le).kernel k {j | b < (j : ℕ)} ≤
      ENNReal.ofReal (2 / (b : ℝ) / t) := by
  have he : {j : Fin (n + 1) | b < (j : ℕ)} =
      ↑(univ.filter (fun j : Fin (n + 1) => b < (j : ℕ))) := by
    ext j
    simp
  rw [he, ← sum_measure_singleton]
  simp_rw [FinChain.kernel_apply_singleton]
  change (∑ j ∈ univ.filter (fun j : Fin (n + 1) => b < (j : ℕ)),
    ENNReal.ofReal ((blockChain n).semigroup t k j)) ≤ _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
    (blockChain n).semigroup_nonneg ht.le k j)]
  apply ENNReal.ofReal_le_ofReal
  have hsum : (∑ j ∈ univ.filter (fun j : Fin (n + 1) => b < (j : ℕ)),
      (blockChain n).semigroup t k j) =
      ∑ j, (blockChain n).semigroup t k j * kingmanTailTest n b j := by
    rw [Finset.sum_filter]
    apply sum_congr rfl
    intro j _
    unfold kingmanTailTest
    split_ifs <;> simp
  rw [hsum]
  exact kingman_semigroup_tail_sum_le n b hb k t ht

theorem kingman_semigroup_kernel_uniform_tightness (t ε : ℝ) (ht : 0 < t) (hε : 0 < ε) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (n : ℕ) (k : Fin (n + 1)),
      ((blockChain n).semigroupChain t ht.le).kernel k {j | b < (j : ℕ)} ≤
        ENNReal.ofReal ε := by
  obtain ⟨b, hb⟩ := exists_nat_gt (max 1 (2 / (ε * t)))
  have hbp : 0 < (b : ℝ) := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hb)
  have hbNat : 1 ≤ b := by exact_mod_cast hbp
  refine ⟨b, hbNat, fun n k => (kingman_semigroup_kernel_tail_le n b hbNat k t ht).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ ht).mpr
  apply (div_le_iff₀ hbp).mpr
  have hbound : 2 < (b : ℝ) * (ε * t) :=
    (div_lt_iff₀ (mul_pos hε ht)).mp ((le_max_right _ _).trans_lt hb)
  nlinarith

theorem card_quotient_eq_parts_card {n : ℕ} (ξ : Setoid (Fin n)) :
    Nat.card (Quotient ξ) = (finitePartitionOfSetoid ξ).parts.card := by
  classical
  let P := finitePartitionOfSetoid ξ
  have hr : Set.range P.part = (↑P.parts : Set (Finset (Fin n))) := by
    ext A
    constructor
    · rintro ⟨a, rfl⟩
      exact P.part_mem.mpr (mem_univ a)
    · intro hA
      obtain ⟨a, _, ha⟩ := P.part_surjOn hA
      exact ⟨a, ha⟩
  have hk : Setoid.ker P.part = ξ := finpartitionSetoid_finitePartitionOfSetoid ξ
  have hc := Nat.card_congr (Setoid.quotientKerEquivRange P.part)
  rw [hk, hr] at hc
  simpa [P] using hc

theorem prefixBlockCount_eq_parts_card (n : ℕ) (R : ExchangeablePartition.EInf) :
    prefixBlockCount n R =
      (finitePartitionOfSetoid (ExchangeablePartition.restrictInf n R)).parts.card :=
  card_quotient_eq_parts_card _

theorem finite_quotient_ae_of_kingman_kernel_marginals
    (μ : Measure ExchangeablePartition.EInf) [IsFiniteMeasure μ] (t : ℝ) (ht : 0 < t)
    (hmarg : ∀ n : ℕ, μ.map (prefixBlockCount n) =
      (((blockChain n).semigroupChain t ht.le).kernel (Fin.last n)).map Fin.val) :
    ∀ᵐ R ∂μ, Finite (Quotient R) := by
  apply (finite_quotient_ae_iff_uniform_tightness μ).mpr
  intro ε hε
  let δ : ℝ≥0∞ := min ε 1
  have hδ0 : 0 < δ := lt_min hε zero_lt_one
  have hδtop : δ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hδpos : 0 < δ.toReal := ENNReal.toReal_pos hδ0.ne' hδtop
  obtain ⟨b, _, hb⟩ := kingman_semigroup_kernel_uniform_tightness t δ.toReal ht hδpos
  refine ⟨b, fun n => ?_⟩
  have h := congrArg (fun ν : Measure ℕ => ν {j | b < j}) (hmarg n)
  rw [Measure.map_apply (measurable_prefixBlockCount n) (MeasurableSet.of_discrete),
    Measure.map_apply (Measurable.of_discrete (f := Fin.val)) (MeasurableSet.of_discrete)] at h
  change μ {R | b < prefixBlockCount n R} =
    ((blockChain n).semigroupChain t ht.le).kernel (Fin.last n) {j | b < (j : ℕ)} at h
  rw [h]
  apply (hb n (Fin.last n)).trans
  rw [ENNReal.ofReal_toReal hδtop]
  exact min_le_left _ _

end Rhone.Coalescent
