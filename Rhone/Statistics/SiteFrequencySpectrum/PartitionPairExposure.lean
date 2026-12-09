/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ExchangeablePartition.PartitionRateFamilyLambda
public import Rhone.Coalescent.Xi.InfiniteCoalescent
public import Rhone.Coalescent.CanningsAncestral
public import Rhone.Coalescent.Lambda.StarSemigroup
public import Rhone.MarkovChain.JumpHold

/-! # The pair-separation exposure of consistent coalescing partition chains -/

@[expose] public section
namespace Rhone.Statistics.PartitionPairExposure

open Coalescent Rhone.MarkovChain Finset MeasureTheory
open scoped ENNReal ExchangeablePartition
attribute [local instance] observationFiniteStateMeasurableSpace
  observationFiniteStateDiscreteMeasurableSpace

abbrev Parts (n : ℕ) := Finpartition (univ : Finset (Fin n))

def pairEmbedding {n : ℕ} (a b : Fin n) (hab : a ≠ b) : Fin 2 ↪ Fin n where
  toFun := ![a,b]
  inj' := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hab]

theorem restricted_bot_iff {n : ℕ} (e : Fin 2 ↪ Fin n) (π : Parts n) :
    restrictAlong e π = (⊥ : Parts 2) ↔ e 1 ∉ π.part (e 0) := by
  constructor
  · intro h hmem
    have hm : (1 : Fin 2) ∈ (restrictAlong e π).part 0 := by
      rwa [part_restrictAlong, mem_pullBlock]
    rw [h, part_bot] at hm
    simp at hm
  · intro h
    have hn : π.part (e 0) ≠ π.part (e 1) := by
      intro he
      apply h
      rw [he]
      exact π.mem_part (mem_univ _)
    apply finpartition_eq_of_mem_part_iff
    intro i j
    rw [part_restrictAlong, mem_pullBlock, part_bot, mem_singleton]
    rw [π.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)]
    fin_cases i <;> fin_cases j <;> simp [hn, Ne.symm hn]

private theorem top_part {n : ℕ} (a : Fin n) : (⊤ : Parts n).part a = univ :=
  mem_singleton.mp (Finpartition.parts_top_subset _ ((⊤ : Parts n).part_mem.mpr (mem_univ a)))

private theorem restrict_top {n : ℕ} (e : Fin 2 ↪ Fin n) :
    restrictAlong e (⊤ : Parts n) = (⊤ : Parts 2) := by
  apply finpartition_eq_of_mem_part_iff
  intro a b
  rw [part_restrictAlong, top_part, top_part, mem_pullBlock]
  simp

private theorem two_bot_ne_top : (⊥ : Parts 2) ≠ ⊤ := by
  intro h
  have he : (1 : Fin 2) ∈ (⊤ : Parts 2).part (0 : Fin 2) := by
    rw [top_part]
    simp
  rw [← h, part_bot] at he
  simp at he

private theorem two_bot_or_top (π : Parts 2) : π = ⊥ ∨ π = ⊤ := by
  let e : Fin 2 ↪ Fin 2 := Function.Embedding.refl _
  by_cases h : (1 : Fin 2) ∈ π.part (0 : Fin 2)
  · right
    have hp : π.part (0 : Fin 2) = univ := by
      ext j
      fin_cases j <;> simp [h, π.mem_part (mem_univ (0 : Fin 2))]
    apply le_antisymm le_top
    intro B hB
    have hBu := mem_singleton.mp ((Finpartition.parts_top_subset _) hB)
    subst B
    exact ⟨π.part 0, π.part_mem.mpr (mem_univ _), hp.ge⟩
  · left
    have he := (restricted_bot_iff e π).mpr h
    change restrictAlong id π = ⊥ at he
    rwa [restrictAlong_id] at he

private theorem some_separated {n : ℕ} {π : Parts n} (hπ : π ≠ ⊤) :
    ∃ e : Fin 2 ↪ Fin n, restrictAlong e π = (⊥ : Parts 2) := by
  by_contra! h
  apply hπ
  have hmem : ∀ a b : Fin n, b ∈ π.part a := by
    intro a b
    by_contra hnot
    have hab : a ≠ b := fun he => hnot (he ▸ π.mem_part (mem_univ a))
    exact h (pairEmbedding a b hab) ((restricted_bot_iff _ π).mpr hnot)
  apply finpartition_eq_of_mem_part_iff
  intro a b
  rw [top_part]
  simp [hmem]

variable (F : PartitionRateFamily)

private theorem positive_step {n : ℕ} (r : ℝ) (hr : 0 < r)
    (hpair : (F.chains 2).Q ⊥ ⊤ = r) (π : Parts n) (hπ : π ≠ ⊤) :
    ∃ σ : Parts n, π ≠ σ ∧ 0 < (F.chains n).Q π σ := by
  obtain ⟨e, he⟩ := some_separated hπ
  have hf := F.sampling e π (⊤ : Parts 2)
  rw [he, hpair] at hf
  have hex : ∃ σ ∈ univ.filter (fun y : Parts n => restrictAlong e y = (⊤ : Parts 2)),
      0 < (F.chains n).Q π σ := by
    by_contra! h
    have hh := Finset.sum_nonpos h
    linarith
  obtain ⟨σ, hs, hpos⟩ := hex
  have hneq : π ≠ σ := by
    rintro rfl
    rw [Finset.mem_filter, he] at hs
    exact two_bot_ne_top hs.2
  exact ⟨σ,hneq,hpos⟩

private theorem rate_ne_zero {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hpair : (F.chains 2).Q ⊥ ⊤ = r) (π : Parts n) (hπ : π ≠ ⊤) :
    (F.chains n).rate π ≠ 0 := by
  obtain ⟨σ,hneq,hpos⟩ := positive_step F r hr hpair π hπ
  rw [RateChain.rate_eq_sum]
  exact ne_of_gt (hpos.trans_le (single_le_sum
    (fun y hy => (F.chains n).off_diag_nonneg _ _ (ne_of_mem_erase hy).symm)
    (mem_erase.mpr ⟨hneq.symm, mem_univ _⟩)))

private theorem reaches_top (hF : F.Coarsens) {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hpair : (F.chains 2).Q ⊥ ⊤ = r) :
    (F.chains n).jumpChain.Reaches ({⊤} : Finset (Parts n)) := by
  let _ : IsTrans (Parts n) (fun x y => y < x) := ⟨fun _ _ _ h₁ h₂ => h₂.trans h₁⟩
  let _ : Std.Irrefl (fun x y : Parts n => y < x) := ⟨lt_irrefl⟩
  have wf : WellFounded (fun x y : Parts n => y < x) :=
    Finite.wellFounded_of_trans_of_irrefl _
  intro π
  induction π using wf.induction with
  | h π ih =>
    by_cases hπ : π = ⊤
    · subst π
      exact ⟨0,⊤,mem_singleton_self _,by simp [FinChain.stepN_zero]⟩
    · obtain ⟨σ,hneq,hpos⟩ := positive_step F r hr hpair π hπ
      have hlt : π < σ := lt_of_le_of_ne (by
        by_contra hh
        rw [hF n π σ hh] at hpos
        exact (lt_irrefl 0) hpos) hneq
      obtain ⟨k,a,ha,hk⟩ := ih σ hlt
      have hstep : 0 < (F.chains n).jumpChain.P π σ := by
        rw [(F.chains n).jumpChain_P_of_ne (rate_ne_zero F hr hpair π hπ) hneq]
        exact div_pos hpos (lt_of_le_of_ne ((F.chains n).rate_nonneg π)
          (rate_ne_zero F hr hpair π hπ).symm)
      refine ⟨k+1,a,ha,?_⟩
      rw [FinChain.stepN_succ, Matrix.mul_apply]
      exact (mul_pos hstep hk).trans_le (Finset.single_le_sum
        (fun y _ => mul_nonneg ((F.chains n).jumpChain.nonneg π y)
          ((F.chains n).jumpChain.stepN_nonneg k y a)) (mem_univ σ))

private theorem absorbs_top (hF : F.Coarsens) (n : ℕ) :
    (F.chains n).jumpChain.IsAbsorbingSet ({⊤} : Finset (Parts n)) := by
  apply RateChain.jumpChain_isAbsorbingSet
  intro π hπ
  rw [mem_singleton.mp hπ, RateChain.rate_eq_sum]
  apply sum_eq_zero
  intro y hy
  exact hF n ⊤ y fun hy' => (ne_of_mem_erase hy) (top_le_iff.mp hy')

noncomputable def sepCost {n : ℕ} (e : Fin 2 ↪ Fin n) (π : Parts n) : ℝ :=
  if restrictAlong e π = (⊥ : Parts 2) then 1 else 0

theorem expected_integrated_separation (hF : F.Coarsens) {r : ℝ} (hr : 0 < r)
    (hpair : (F.chains 2).Q ⊥ ⊤ = r) {n : ℕ} (e : Fin 2 ↪ Fin n) :
    (F.chains n).expectedCost {⊤} (sepCost e) ⊥ = 1 / r := by
  let g : Parts 2 → ℝ := fun π => if π = ⊥ then 1 else 0
  have hdiag : (F.chains 2).Q (⊥ : Parts 2) ⊥ = -r := by
    have hrow := (F.chains 2).row_sum (⊥ : Parts 2)
    have huniv : (univ : Finset (Parts 2)) = {⊥,⊤} := by
      ext x
      simpa using two_bot_or_top x
    rw [huniv, sum_insert (by simpa using two_bot_ne_top), sum_singleton, hpair] at hrow
    linarith
  have htop : (F.chains 2).Q (⊤ : Parts 2) ⊥ = 0 :=
    hF 2 _ _ fun hh => two_bot_ne_top (top_le_iff.mp hh)
  have heng (x : Parts n) :
      ∑ y, (F.chains n).Q x y * (sepCost e y / r) = -sepCost e x := by
    have heq : (∑ y, (F.chains n).Q x y * (sepCost e y / r)) =
        (∑ y, (F.chains n).Q x y * g (restrictAlong e y)) / r := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro y _
      change (F.chains n).Q x y * (sepCost e y / r) =
        (F.chains n).Q x y * sepCost e y / r
      rw [mul_div_assoc]
    rw [heq, (F.sampling e).sum_Q_mul_comp]
    simp only [g, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
    rcases two_bot_or_top (restrictAlong e x) with h | h
    · simp [h, hdiag, sepCost, hr.ne']
    · simp [h, htop, sepCost, Ne.symm two_bot_ne_top]
  have hz : ∀ x ∈ ({⊤} : Finset (Parts n)), sepCost e x / r = 0 := by
    intro x hx
    rw [mem_singleton.mp hx, sepCost, restrict_top]
    simp [Ne.symm two_bot_ne_top]
  have hu := RateChain.eq_expectedCost_of_generator (absorbs_top F hF n)
    (reaches_top F hF hr hpair) (fun x hx =>
      rate_ne_zero F hr hpair x (fun hx' => hx (mem_singleton.mpr hx'))) hz
    (fun x _ => heng x)
  rw [← congrFun hu ⊥, sepCost, restrictAlong_bot e.injective, ite_eq_left rfl]

theorem lintegral_integrated_separation (hF : F.Coarsens) {r : ℝ} (hr : 0 < r)
    (hpair : (F.chains 2).Q ⊥ ⊤ = r) {n : ℕ} (e : Fin 2 ↪ Fin n) :
    (∫⁻ p, (F.chains n).costBefore {⊤} (sepCost e) p ∂(F.chains n).jumpHoldLaw ⊥) =
      ENNReal.ofReal (1 / r) := by
  rw [RateChain.lintegral_costBefore (absorbs_top F hF n) (reaches_top F hF hr hpair)
    (fun x => by unfold sepCost; split_ifs <;> norm_num),
    expected_integrated_separation F hF hr hpair]

theorem measurable_exposure (n : ℕ) (c : Parts n → ℝ) :
    Measurable (fun p => (F.chains n).costBefore {⊤} c p) := by
  unfold RateChain.costBefore
  apply Measurable.tsum
  intro k
  have hs : Measurable (fun p : (ℕ → Parts n) × (ℕ → ℝ) => p.1 k) :=
    (measurable_pi_apply k).comp measurable_fst
  have ht : Measurable (fun p : (ℕ → Parts n) × (ℕ → ℝ) => p.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  refine Measurable.ite (hs MeasurableSet.of_discrete) measurable_const ?_
  have hc : Measurable c := Measurable.of_discrete
  have hr : Measurable (F.chains n).rate := Measurable.of_discrete
  exact ((hc.comp hs).mul (ht.div (hr.comp hs))).ennreal_ofReal

theorem lintegral_exposure_ne_top (hF : F.Coarsens) {r : ℝ} (hr : 0 < r)
    (hpair : (F.chains 2).Q ⊥ ⊤ = r) {n : ℕ} {c : Parts n → ℝ} (hc : ∀ π, 0 ≤ c π) :
    (∫⁻ p, (F.chains n).costBefore {⊤} c p ∂(F.chains n).jumpHoldLaw ⊥) ≠ ⊤ := by
  rw [RateChain.lintegral_costBefore (absorbs_top F hF n) (reaches_top F hF hr hpair) hc]
  exact ENNReal.ofReal_ne_top

end Rhone.Statistics.PartitionPairExposure
