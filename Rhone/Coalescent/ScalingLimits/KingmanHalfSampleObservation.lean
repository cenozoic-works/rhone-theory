/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ScalingLimits.KingmanHalfSampleClocks
public import Rhone.Coalescent.KingmanRateScaling
public import Rhone.MarkovChain.JumpProcesses.JumpHoldUncapped

/-! # Early block-count observations of the rate-scaled Kingman chain -/

@[expose] public section

namespace Rhone.Coalescent

open Finset MeasureTheory MarkovChain

private theorem holdArrival_half_eq_clock (b : ℕ) (hb : 0 < b) (c : ℝ) (hc : 0 < c)
    (p : (ℕ → Fin (2 * b + 1)) × (ℕ → ℝ))
    (hp : ∀ k, (p.1 k : ℕ) = max (2 * b - k) (min (2 * b) 1)) :
    (blockChainAtRate (2 * b) c hc).holdArrival p b =
      (↑(kingmanHalfClock b p.2 / ((b : ℝ) * c)) : WithTop ℝ) := by
  let R := blockChainAtRate (2 * b) c hc
  have he (j : ℕ) (hj : j < b) :
      exponentialHold (R.rate (p.1 j)) (p.2 j) =
        (↑((holdingTime (2 * b - j) : ℝ) * p.2 j / c) : WithTop ℝ) := by
    have hcount : (p.1 j : ℕ) = 2 * b - j := by
      rw [hp]
      omega
    have hk : 2 ≤ 2 * b - j := by omega
    have hq : 0 < (coalRate (2 * b - j) : ℝ) := by exact_mod_cast coalRate_pos hk
    have hR : R.rate (p.1 j) = c * (coalRate (2 * b - j) : ℝ) := by
      simp only [R, blockChainAtRate, RateChain.scaled_rate, blockChain_rate, hcount]
    rw [hR, exponentialHold, ite_eq_right (mul_pos hc hq).ne']
    congr 1
    rw [holdingTime, Rat.cast_div, Rat.cast_one]
    field_simp
  have harr (k : ℕ) (hk : k ≤ b) : R.holdArrival p k =
      (↑(∑ j ∈ range k, (holdingTime (2 * b - j) : ℝ) * p.2 j / c) : WithTop ℝ) := by
    induction k with
    | zero => simp [RateChain.holdArrival, clockArrival]
    | succ k ih =>
      change R.holdArrival p k + exponentialHold (R.rate (p.1 k)) (p.2 k) = _
      rw [ih (by omega), he k (by omega), sum_range_succ, WithTop.coe_add]
  rw [harr b le_rfl]
  congr 1
  rw [kingmanHalfClock, Finset.sum_div]
  apply sum_congr rfl
  intro j _
  have hb' : (b : ℝ) ≠ 0 := by positivity
  field_simp

theorem blockChainAtRate_kernel_half_event_eq (b : ℕ) (hb : 0 < b) (c : ℝ) (hc : 0 < c)
    (t : ℝ) (ht : 0 ≤ t) :
    (((blockChainAtRate (2 * b) c hc).semigroupChain t ht).kernel (Fin.last (2 * b))).real
      {y | (y : ℕ) ≤ b} = clockLaw.real {e | kingmanHalfClock b e ≤ (b : ℝ) * c * t} := by
  let R := blockChainAtRate (2 * b) c hc
  let x := Fin.last (2 * b)
  let P := R.jumpHoldLaw x
  let C : Finset (Fin (2 * b + 1)) := univ.filter (fun y : Fin (2 * b + 1) => y.val ≤ b)
  let E (y : C) := {p | R.holdObservation p t y ∧ ∀ k, 0 < p.2 k}
  let F := {e | kingmanHalfClock b e ≤ (b : ℝ) * c * t}
  have hF : MeasurableSet F := by
    apply measurableSet_le _ measurable_const
    exact Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)
  have hp : ∀ᵐ p ∂P, ∀ k, (p.1 k : ℕ) = max (2 * b - k) (min (2 * b) 1) := by
    change ∀ᵐ p ∂R.jumpHoldLaw x, _
    change ∀ᵐ p ∂((blockChain (2 * b)).scaled c hc).jumpHoldLaw x, _
    rw [RateChain.scaled_jumpHoldLaw, RateChain.jumpHoldLaw]
    exact Measure.quasiMeasurePreserving_fst.ae (blockChain_path_countdown (2 * b))
  have he : ∀ᵐ p ∂P, ∀ k, 0 < p.2 k :=
    Measure.quasiMeasurePreserving_snd.ae ae_clockLaw_pos
  have hEq : (⋃ y : C, E y) =ᵐ[P] (Prod.snd ⁻¹' F) := by
    filter_upwards [hp, he, R.ae_jumpHoldLaw_exists_past_horizon x t] with p hcount hpos hobs
    classical
    let j := Nat.find hobs
    have hj₂ : (t : WithTop ℝ) < R.holdArrival p (j + 1) := Nat.find_spec hobs
    have hj₁ : R.holdArrival p j ≤ (t : WithTop ℝ) := by
      cases hj : j with
      | zero => exact WithTop.coe_le_coe.mpr ht
      | succ i =>
        exact le_of_not_gt (Nat.find_min hobs (show i < j by omega))
    have hObs : R.holdObservation p t (p.1 j) := ⟨j, hj₁, hj₂, rfl⟩
    have hj : p.1 j ∈ C ↔ b ≤ j := by
      simp only [C, mem_filter, mem_univ, true_and, hcount]
      omega
    have ht' : b ≤ j ↔ R.holdArrival p b ≤ (t : WithTop ℝ) := by
      constructor
      · intro h
        exact ((R.monotone_holdArrival p hpos) h).trans hj₁
      · intro h
        by_contra! hn
        exact (not_lt_of_ge (((R.monotone_holdArrival p hpos) hn).trans h)) hj₂
    apply propext
    rw [Set.mem_iUnion]
    change (∃ y : C, R.holdObservation p t y ∧ ∀ k, 0 < p.2 k) ↔
      kingmanHalfClock b p.2 ≤ (b : ℝ) * c * t
    rw [← mul_comm t, ← div_le_iff₀ (mul_pos (by positivity) hc), ← WithTop.coe_le_coe,
      ← holdArrival_half_eq_clock b hb c hc p hcount, ← ht', ← hj]
    exact ⟨fun ⟨y, hy, _⟩ => R.holdObservation_unique p hpos hy hObs ▸ y.property,
      fun hy => ⟨⟨p.1 j, hy⟩, hObs, hpos⟩⟩
  have hPos : MeasurableSet {p : (ℕ → Fin (2 * b + 1)) × (ℕ → ℝ) | ∀ k, 0 < p.2 k} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_lt measurable_const
      ((measurable_pi_apply k).comp measurable_snd)
  have hM (y : C) : MeasurableSet (E y) := (R.measurableSet_holdObservation t y).inter hPos
  have hD : Pairwise (Function.onFun Disjoint E) := by
    intro y z hyz
    apply Set.disjoint_left.2
    intro p hp hz
    exact hyz (Subtype.ext (R.holdObservation_unique p hp.2 hp.1 hz.1))
  have hs (y : C) : P.real (E y) = R.semigroup t x y := by
    have hEq : E y =ᵐ[P] {p | R.holdObservation p t y} := by
      filter_upwards [he] with p hp
      simp [E, hp]
    have h := R.jumpHoldLaw_real_holdObservation_cylinder (m := 0) (fun _ => t) ht
      (fun _ _ _ => le_rfl) (fun _ => (y : Fin (2 * b + 1))) x
    simp only [measureReal_def, measure_congr hEq]
    simpa [P, measureReal_def] using h
  calc
    _ = ∑ y : C, R.semigroup t x y := by
      have hC : (C : Set (Fin (2 * b + 1))) = {y : Fin (2 * b + 1) | y.val ≤ b} := by
        ext y
        simp [C]
      rw [← hC, ← sum_measureReal_singleton, ← sum_attach C]
      apply sum_congr rfl
      intro y _
      rw [measureReal_def, FinChain.kernel_apply_singleton]
      change (ENNReal.ofReal (R.semigroup t x y)).toReal = _
      exact ENNReal.toReal_ofReal (R.semigroup_nonneg ht _ _)
    _ = P.real (⋃ y : C, E y) := by rw [measureReal_iUnion_fintype hD hM]; simp_rw [hs]
    _ = clockLaw.real F := by
      rw [measureReal_def, measure_congr hEq]
      change ((((R.jumpChain.pathLaw x).prod clockLaw) (Prod.snd ⁻¹' F))).toReal = _
      rw [← Measure.map_apply measurable_snd hF, Measure.map_snd_prod]
      simp [measureReal_def]

end Rhone.Coalescent
