/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.SpatialLambdaFlemingViot.Poisson
public import Rhone.MarkovChain.JumpHoldLaplace
public import Rhone.Coalescent.Xi.PoissonPaintboxGenealogy

/-! # The finite-site spatial Λ-Fleming–Viot pair mutation resolvent -/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

namespace Rhone.Probability.SLFV

open Rhone.MarkovChain

abbrev PairState (Site : Type*) := Option (Site × Site)

def pairSample {Site : Type*} : PairState Site → List Site
  | none => []
  | some (x, y) => [x, y]

def samplePair {Site : Type*} : List Site → PairState Site
  | [x, y] => some (x, y)
  | _ => none

private theorem samplePair_eq_none_of_length_le_one {Site : Type*} (l : List Site)
    (hl : l.length ≤ 1) : samplePair l = none := by
  match l with
  | [] | [_] => rfl
  | _ :: _ :: _ => simp at hl

private theorem ancestralSample_length_le {Site : Type*} (sample : List Site) (z : Site)
    (marked : Finset (Fin sample.length)) :
    (ancestralSample sample z marked).length ≤ sample.length := by
  have hcard : (univ \ marked : Finset (Fin sample.length)).card =
      sample.length - marked.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  unfold ancestralSample
  rw [List.length_append, List.length_map, length_toList, hcard]
  by_cases h : marked = ∅
  · simp [h]
  · have hm := card_pos.2 (nonempty_iff_ne_empty.mpr h)
    have hle : marked.card ≤ sample.length := by simpa using card_le_univ marked
    simp only [h, ite_false, List.length_singleton]
    omega

variable {Site EventClass : Type*} [Fintype Site] [DecidableEq Site] [Fintype EventClass]

namespace EventSystem

noncomputable def pairStep (S : EventSystem Site EventClass) : FiniteEventStep (PairState Site) where
  Outcome x := S.backwardStep.Outcome (pairSample x)
  outcomeFintype _ := inferInstance
  next x i := samplePair (S.backwardStep.next (pairSample x) i)
  mass x i := S.backwardStep.mass (pairSample x) i
  mass_nonneg x i := S.backwardStep.mass_nonneg (pairSample x) i
  mass_sum x := S.backwardStep.mass_sum (pairSample x)

private theorem backwardStep_length_le (S : EventSystem Site EventClass) (sample : List Site)
    (i : S.backwardStep.Outcome sample) :
    (S.backwardStep.next sample i).length ≤ sample.length :=
  ancestralSample_length_le sample i.2.1 i.2.2

private theorem backwardStep_apply_pair_short (S : EventSystem Site EventClass) (F : PairState Site → ℝ)
    {sample : List Site} (hs : sample.length ≤ 1) :
    S.backwardStep.apply (fun l ↦ F (samplePair l)) sample = F none := by
  unfold FiniteEventStep.apply
  have he (i : S.backwardStep.Outcome sample) :
      samplePair (S.backwardStep.next sample i) = none :=
    samplePair_eq_none_of_length_le_one _ ((S.backwardStep_length_le sample i).trans hs)
  simp only [he]
  rw [← sum_mul, S.backwardStep.mass_sum, one_mul]

private theorem pairStep_apply_none (S : EventSystem Site EventClass) (F : PairState Site → ℝ) :
    S.pairStep.apply F none = F none :=
  S.backwardStep_apply_pair_short F (sample := []) (by simp)

theorem backwardStep_apply_pair (S : EventSystem Site EventClass) (F : PairState Site → ℝ)
    (sample : List Site) (hs : sample.length ≤ 2) :
    S.backwardStep.apply (fun l ↦ F (samplePair l)) sample = S.pairStep.apply F (samplePair sample) := by
  match sample with
  | [] | [x] =>
      rw [S.backwardStep_apply_pair_short F (by simp)]
      exact (S.pairStep_apply_none F).symm
  | [x, y] => rfl
  | x :: y :: z :: xs => simp at hs

theorem backwardAt_pair (S : EventSystem Site EventClass) (t : ℝ≥0) (F : PairState Site → ℝ)
    (sample : List Site) (hs : sample.length ≤ 2) :
    S.backwardAt t (fun l ↦ F (samplePair l)) sample =
      S.pairStep.poisson (S.rate * t) F (samplePair sample) := by
  have hit (n : ℕ) (l : List Site) (hl : l.length ≤ 2) :
      (S.backwardStep.apply^[n]) (fun l ↦ F (samplePair l)) l =
        (S.pairStep.apply^[n]) F (samplePair l) := by
    induction n generalizing l with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      rw [← S.backwardStep_apply_pair _ l hl]
      unfold FiniteEventStep.apply
      apply sum_congr rfl
      intro i _
      change S.backwardStep.mass l i *
          (S.backwardStep.apply^[n]) (fun l ↦ F (samplePair l)) (S.backwardStep.next l i) =
        S.backwardStep.mass l i *
          (S.pairStep.apply^[n]) F (samplePair (S.backwardStep.next l i))
      rw [ih _ ((S.backwardStep_length_le l i).trans hl)]
  unfold backwardAt FiniteEventStep.poisson
  exact integral_congr_ae (Filter.Eventually.of_forall fun n ↦ hit n sample hs)

noncomputable def pairChain (S : EventSystem Site EventClass) : FinChain (PairState Site) where
  P x y := S.pairStep.apply (fun z ↦ if z = y then 1 else 0) x
  nonneg x y := S.pairStep.apply_nonneg _ (fun _ ↦ by split_ifs <;> positivity) x
  row_sum x := by
    unfold FiniteEventStep.apply
    rw [sum_comm]
    simp only [← mul_sum]
    simp [S.pairStep.mass_sum x]

theorem pairChain_apply (S : EventSystem Site EventClass) (x : PairState Site)
    (F : PairState Site → ℝ) :
    (∑ y, S.pairChain.P x y * F y) = S.pairStep.apply F x := by
  change ∑ y, (∑ i, S.pairStep.mass x i *
      (if S.pairStep.next x i = y then 1 else 0)) * F y = _
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [mul_assoc, ← mul_sum]
  congr 1
  simp [ite_mul]

theorem pairStep_iterate (S : EventSystem Site EventClass) (F : PairState Site → ℝ)
    (n : ℕ) (x : PairState Site) :
    (S.pairStep.apply^[n]) F x = ∑ y, S.pairChain.stepN n x y * F y := by
  induction n generalizing x with
  | zero => simp [FinChain.stepN_zero, Matrix.one_apply, ite_mul]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← S.pairChain_apply]
    simp_rw [ih, FinChain.stepN_succ, Matrix.mul_apply, mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro z _
    ring

theorem pairChain_absorbing (S : EventSystem Site EventClass) (y : PairState Site) :
    S.pairChain.P none y = if y = none then 1 else 0 := by
  change S.pairStep.apply (fun z ↦ if z = y then 1 else 0) none = _
  rw [S.pairStep_apply_none]
  simp only [eq_comm]

noncomputable def pairGenerator (S : EventSystem Site EventClass) : RateChain (PairState Site) where
  Q := (S.rate : ℝ) • (S.pairChain.P - 1)
  off_diag_nonneg x y hxy := by
    simpa [Matrix.one_apply_ne hxy] using
      mul_nonneg (NNReal.coe_nonneg S.rate) (S.pairChain.nonneg x y)
  row_sum x := by
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, ← mul_sum, sum_sub_distrib,
      S.pairChain.row_sum, Matrix.one_apply, sum_ite_eq, mem_univ, ite_true, sub_self, mul_zero]

theorem pairGenerator_uniformization (S : EventSystem Site EventClass)
    (h : 0 < S.rate) (t : ℝ≥0) (x y : PairState Site) :
    S.pairGenerator.semigroup t x y =
      ∑' k : ℕ, (poissonMeasure (S.rate * t)).real {k} * S.pairChain.stepN k x y := by
  apply RateChain.semigroup_eq_poisson_stepN _ _ _ h
  have hr : (S.rate : ℝ) ≠ 0 := (NNReal.coe_pos.mpr h).ne'
  change S.pairChain.P = 1 + (S.rate : ℝ)⁻¹ • ((S.rate : ℝ) • (S.pairChain.P - 1))
  rw [smul_smul, inv_mul_cancel₀ hr, one_smul, add_sub_cancel]

theorem pairGenerator_eq_backwardAt (S : EventSystem Site EventClass)
    (h : 0 < S.rate) (t : ℝ≥0) (sample : List Site) (hs : sample.length ≤ 2)
    (y : PairState Site) :
    S.pairGenerator.semigroup t (samplePair sample) y =
      S.backwardAt t (fun l ↦ if samplePair l = y then 1 else 0) sample := by
  let F : PairState Site → ℝ := fun y' ↦ if y' = y then 1 else 0
  have hF : ∀ z, ‖F z‖ ≤ 1 := by
    intro z
    simp only [F]
    split_ifs <;> simp
  have hstep (n : ℕ) :
      (S.pairStep.apply^[n]) F (samplePair sample) = S.pairChain.stepN n (samplePair sample) y := by
    rw [S.pairStep_iterate]
    simp [F, mul_ite]
  change _ = S.backwardAt t (fun l ↦ F (samplePair l)) sample
  rw [S.backwardAt_pair t F sample hs, S.pairStep.poisson_eq_tsum _ F 1 hF,
    S.pairGenerator_uniformization h]
  simp_rw [hstep, poissonMeasure_real_singleton]

private theorem pairGenerator_apply (S : EventSystem Site EventClass) (x : PairState Site)
    (F : PairState Site → ℝ) :
    (∑ y, S.pairGenerator.Q x y * F y) = (S.rate : ℝ) * (S.pairStep.apply F x - F x) := by
  simp only [pairGenerator, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, mul_assoc,
    ← mul_sum, sub_mul, sum_sub_distrib, pairChain_apply]
  congr 2
  simp [Matrix.one_apply, ite_mul]

private theorem pairGenerator_rate_none (S : EventSystem Site EventClass) :
    S.pairGenerator.rate none = 0 := by
  simp [RateChain.rate, pairGenerator, pairChain_absorbing]

theorem pairJumpChain_absorbing (S : EventSystem Site EventClass) :
    S.pairGenerator.jumpChain.IsAbsorbing none :=
  RateChain.jumpChain_isAbsorbing S.pairGenerator_rate_none

noncomputable def pairMutationCost (μ : ℝ≥0) (x : PairState Site) : ℝ :=
  if x = none then 0 else 2 * (μ : ℝ)

local instance : MeasurableSpace (PairState Site) := ⊤
local instance : DiscreteMeasurableSpace (PairState Site) := ⟨fun _ ↦ trivial⟩

noncomputable def pairMutationLaplace (S : EventSystem Site EventClass) (μ : ℝ≥0)
    (x : PairState Site) : ℝ :=
  S.pairGenerator.laplace (pairMutationCost μ) x

omit [Fintype Site] [DecidableEq Site] in
private theorem pairMutationCost_nonneg (μ : ℝ≥0) (x : PairState Site) :
    0 ≤ pairMutationCost μ x := by
  unfold pairMutationCost
  split_ifs <;> positivity

noncomputable def pairLiveTimeUpTo (S : EventSystem Site EventClass)
    (path : (ℕ → PairState Site) × (ℕ → ℝ)) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, if path.1 k = none then 0 else max 0 (S.pairGenerator.holdTime path k)

theorem pairMutationDiscountUpTo_eq (S : EventSystem Site EventClass) (μ : ℝ≥0)
    (path : (ℕ → PairState Site) × (ℕ → ℝ)) (n : ℕ) :
    S.pairGenerator.discountUpTo (pairMutationCost μ) path n =
      ENNReal.ofReal (Real.exp (-(2 * (μ : ℝ) * pairLiveTimeUpTo S path n))) := by
  have hfactor (k : ℕ) :
      max 0 (pairMutationCost μ (path.1 k) * S.pairGenerator.holdTime path k) =
        2 * (μ : ℝ) * (if path.1 k = none then 0 else max 0 (S.pairGenerator.holdTime path k)) := by
    by_cases hk : path.1 k = none
    · simp [pairMutationCost, hk]
    · simp only [pairMutationCost, hk, ite_false]
      rcases le_or_gt 0 (S.pairGenerator.holdTime path k) with hh | hh
      · rw [max_eq_right hh, max_eq_right (mul_nonneg (by positivity) hh)]
      · rw [max_eq_left hh.le, max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) hh.le),
          mul_zero]
  induction n with
  | zero => simp [RateChain.discountUpTo, pairLiveTimeUpTo]
  | succ n ih =>
    rw [RateChain.discountUpTo, prod_range_succ, ← RateChain.discountUpTo, ih,
      RateChain.discount, hfactor, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    unfold pairLiveTimeUpTo
    rw [sum_range_succ]
    congr 2
    ring

theorem pairMutationLaplace_eq_path_discount (S : EventSystem Site EventClass)
    (μ : ℝ≥0) (x : PairState Site) :
    pairMutationLaplace S μ x =
      (∫⁻ path, ⨅ n : ℕ, ENNReal.ofReal (Real.exp (-(2 * (μ : ℝ) * pairLiveTimeUpTo S path n)))
        ∂S.pairGenerator.jumpHoldLaw x).toReal := by
  simp only [pairMutationLaplace, RateChain.laplace, RateChain.laplaceCost,
    pairMutationDiscountUpTo_eq]

theorem pairMutation_poisson_zero (μ t : ℝ≥0) :
    (Measure.pi (fun _ : Fin 2 ↦ poissonMeasure (μ * t))).real
      {w : Fin 2 → ℕ | ∑ i, w i = 0} = Real.exp (-(2 * (μ : ℝ) * (t : ℝ))) := by
  rw [Rhone.Probability.pi_poisson_real_sum_eq]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, Fin.sum_univ_two,
    NNReal.coe_mul]
  congr 1
  ring

theorem pairMutationDiscountUpTo_eq_poisson_zero (S : EventSystem Site EventClass) (μ : ℝ≥0)
    (path : (ℕ → PairState Site) × (ℕ → ℝ)) (n : ℕ) :
    S.pairGenerator.discountUpTo (pairMutationCost μ) path n =
      ENNReal.ofReal ((Measure.pi (fun _ : Fin 2 ↦
        poissonMeasure (μ * (pairLiveTimeUpTo S path n).toNNReal))).real
          {w : Fin 2 → ℕ | ∑ i, w i = 0}) := by
  have htime : 0 ≤ pairLiveTimeUpTo S path n := by
    unfold pairLiveTimeUpTo
    exact sum_nonneg fun k _ ↦ by split_ifs <;> positivity
  rw [S.pairMutationDiscountUpTo_eq μ path n, pairMutation_poisson_zero, Real.coe_toNNReal _ htime]

theorem pairMutationLaplace_mem (S : EventSystem Site EventClass) (μ : ℝ≥0) (x : PairState Site) :
    pairMutationLaplace S μ x ∈ Set.Icc 0 1 :=
  S.pairGenerator.laplace_mem _ x

theorem pairMutationLaplace_none (S : EventSystem Site EventClass) (μ : ℝ≥0) :
    pairMutationLaplace S μ (none : PairState Site) = 1 := by
  apply S.pairGenerator.laplace_eq_one_of_isClosedSet (pairMutationCost_nonneg μ)
    (Z := {none})
  · intro x hx y hy
    simp only [mem_singleton] at hx hy
    subst x
    simp [RateChain.jumpChain_P, RateChain.jumpMatrix, S.pairGenerator_rate_none, Ne.symm hy]
  · intro x hx
    simp only [mem_singleton.mp hx, pairMutationCost, ite_true]
  · simp

theorem pairMutationLaplace_resolvent (S : EventSystem Site EventClass) (μ : ℝ≥0)
    {x y : Site} (hx : S.pairGenerator.rate (some (x, y)) ≠ 0) :
    ((S.rate : ℝ) + 2 * (μ : ℝ)) * pairMutationLaplace S μ (some (x, y)) =
      (S.rate : ℝ) * S.pairStep.apply (pairMutationLaplace S μ) (some (x, y)) := by
  have h := S.pairGenerator.mul_laplace_eq_generator (pairMutationCost_nonneg μ) hx
  change pairMutationCost μ (some (x, y)) * pairMutationLaplace S μ (some (x, y)) =
    ∑ z, S.pairGenerator.Q (some (x, y)) z * pairMutationLaplace S μ z at h
  rw [S.pairGenerator_apply] at h
  simp only [pairMutationCost, Option.some_ne_none, ite_false] at h
  linear_combination h

theorem pairMutationLaplace_solves (S : EventSystem Site EventClass) (μ : ℝ≥0)
    (hExit : ∀ x y : Site, 0 < S.pairGenerator.rate (some (x, y))) :
    pairMutationLaplace S μ (none : PairState Site) = 1 ∧
      ∀ x y : Site,
        ((S.rate : ℝ) + 2 * (μ : ℝ)) * pairMutationLaplace S μ (some (x, y)) =
          (S.rate : ℝ) * S.pairStep.apply (pairMutationLaplace S μ) (some (x, y)) :=
  ⟨S.pairMutationLaplace_none μ, fun x y ↦ S.pairMutationLaplace_resolvent μ (hExit x y).ne'⟩

end EventSystem
end Rhone.Probability.SLFV
