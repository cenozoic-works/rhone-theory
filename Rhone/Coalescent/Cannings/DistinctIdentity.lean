/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.RankedCentralMoment
public import Rhone.Coalescent.MohleSagitov.RankedSimplexDistinctPower

/-! # The distinct-index functional against the ranked offspring measure -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open MeasureTheory Finset Filter Topology
open Rhone.Coalescent Rhone.MarkovChain

variable {N : ℕ} {Ω : Type*} [Fintype Ω] {r : ℕ}

open Classical in
def offspringDistinct (M : CanningsModel N Ω) (ω : Ω) (k : Fin r → ℕ) : ℝ :=
  ∑ c : Fin r → Fin N, if Function.Injective c then ∏ j, offspringProportion M ω (c j) ^ k j
    else 0

theorem rankedSimplexDistinctPower_rankedOffspring (M : CanningsModel N Ω) (hN : 0 < N) (ω : Ω)
    (k : Fin r → ℕ) (hk : ∀ j, 1 ≤ k j) :
    rankedSimplexDistinctPower k (rankedOffspring M hN ω) = offspringDistinct M ω k := by
  classical
  let g : (Fin r → Fin N) → (Fin r → ℕ) := fun c j => (c j).val
  have hg : Function.Injective g := fun a b h => funext fun j => Fin.ext (congrFun h j)
  have hval : ∀ a : Fin N, (rankedOffspring M hN ω).val a.val =
      offspringProportion M ω (offspringSortPerm M ω a) := fun a => by
    simp [rankedOffspring, rankedSeq, offspringProportion]
  have hsupp : (Function.support fun i : Fin r → ℕ =>
      if Function.Injective i then ∏ j, (rankedOffspring M hN ω).val (i j) ^ k j else 0) ⊆
        Set.range g := by
    intro i hi
    by_contra hnot
    apply hi
    have : ∃ j, N ≤ i j := by
      by_contra h
      push Not at h
      exact hnot ⟨fun j => ⟨i j, h j⟩, rfl⟩
    obtain ⟨j, hj⟩ := this
    have h0 : (rankedOffspring M hN ω).val (i j) = 0 := by
      change rankedSeq M ω (i j) = 0
      simp [rankedSeq, not_lt.mpr hj]
    beta_reduce
    split_ifs
    · exact Finset.prod_eq_zero (Finset.mem_univ j) (by
        rw [h0]; exact zero_pow (by have := hk j; omega))
    · rfl
  unfold rankedSimplexDistinctPower
  rw [← hg.tsum_eq hsupp, tsum_fintype]
  unfold offspringDistinct
  let e : (Fin r → Fin N) ≃ (Fin r → Fin N) :=
    Equiv.arrowCongr (Equiv.refl (Fin r)) (offspringSortPerm M ω)
  conv_rhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hi1 : Function.Injective (g c) ↔ Function.Injective c :=
    Fin.val_injective.of_comp_iff c
  have hi2 : Function.Injective (e c) ↔ Function.Injective c :=
    (offspringSortPerm M ω).injective.of_comp_iff c
  by_cases h : Function.Injective c
  · simp only [hi1.mpr h, hi2.mpr h, ↓reduceIte]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [show g c j = (c j).val from rfl, hval]
    rfl
  · simp only [mt hi1.mp h, mt hi2.mp h, ↓reduceIte]

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4. -/
theorem integral_distinctCentral_rankedOffspringMeasure (M : CanningsModel N Ω) (hN : 0 < N)
    {c : ℝ} (hc : 0 ≤ c) (k : Fin r → ℕ) (hk : ∀ j, 2 ≤ k j) (hr : 1 ≤ r) :
    ∫ x, rankedSimplexDistinctCentral k x ∂rankedOffspringMeasure M hN c =
      ∑ ω, (M.w ω / c) * (1 - 1 / ((N : ℝ) * ∑ i, offspringProportion M ω i ^ 2)) *
        offspringDistinct M ω k := by
  rw [integral_rankedOffspringMeasure M hN hc _ (continuous_rankedSimplexDistinctCentral k hk hr)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hs := sum_sq_offspringProportion_ne_zero M hN ω
  have h2 : rankedSimplexPowerSum 2 (rankedOffspring M hN ω) =
      ∑ i, offspringProportion M ω i ^ 2 :=
    rankedSimplexPowerSum_rankedOffspring M hN ω 2 (by omega)
  have hne : rankedSimplexPowerSum 2 (rankedOffspring M hN ω) ≠ 0 := by
    rw [h2]; exact hs
  have hP := rankedSimplexDistinctPower_rankedOffspring M hN ω k (fun j => by have := hk j; omega)
  unfold rankedSimplexDistinctCentral
  simp only [hne, ↓reduceIte]
  rw [hP, h2, pairWeight, pairCount_eq M hN ω]
  by_cases hc0 : c = 0
  · simp [hc0]
  · field_simp

end Rhone.Coalescent.MohleSagitov.XiExpansion
