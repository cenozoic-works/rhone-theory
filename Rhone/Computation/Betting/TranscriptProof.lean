/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Betting.Transcript
public import Rhone.Computation.Betting.ConfidenceProof
public import Mathlib.Data.Rat.BigOperators

/-! # Finite transcript products and an exact shared-denominator representation -/

@[expose] public section
open MeasureTheory Finset
namespace Rhone.Computation.BettingTranscript

def products (stakes samples : List ℚ) (mean direction : ℚ) : List ℚ :=
  stakes.map fun stake => (samples.map fun x => 1 + direction * stake * (x - mean)).prod

theorem products_nil (stakes : List ℚ) (mean direction : ℚ) :
    products stakes [] mean direction = List.replicate stakes.length 1 := by
  induction stakes with
  | nil => rfl
  | cons s ss ih =>
    simp only [products, List.map_cons, List.map_nil, List.prod_nil, List.length_cons,
      List.replicate_succ]
    exact congrArg (List.cons (1 : ℚ)) ih

theorem products_snoc (stakes samples : List ℚ) (mean direction x : ℚ) :
    updateComponents stakes (products stakes samples mean direction) mean x direction =
      products stakes (samples ++ [x]) mean direction := by
  induction stakes with
  | nil => rfl
  | cons s ss ih =>
    simp only [updateComponents, products, List.map_cons, List.zipWith_cons_cons,
      List.map_append, List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    simpa only [updateComponents, products, List.map_append, List.map_cons,
      List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one] using
      (congrArg (List.cons _) ih)

noncomputable def exactProbe (stakes samples : List ℚ) (mean : ℚ) : Probe :=
  {mean := mean, plus := products stakes samples mean 1,
    minus := products stakes samples mean (-1)}

theorem update_exactProbe (stakes samples : List ℚ) (mean x : ℚ) :
    updateProbe stakes x (exactProbe stakes samples mean) =
      exactProbe stakes (samples ++ [x]) mean := by
  simp only [updateProbe, exactProbe, products_snoc]

theorem all_prefix_products (p : Parameters) (samples : List ℚ) :
    (samples.foldl (update p) (initial p)).probes =
      [max 0 (p.target - p.margin), p.target, min 1 (p.target + p.margin)].map
        (exactProbe p.stakes samples) := by
  induction samples using List.reverseRecOn with
  | nil => simp [initial, exactProbe, products_nil]
  | append_singleton xs x ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, update]
    rw [ih, List.map_map]
    simp only [Function.comp_def, update_exactProbe]

theorem component_cast (samples : List ℚ) (stake mean direction : ℚ) :
    (((samples.map fun x => 1 + direction * stake * (x - mean)).prod : ℚ) : ℝ) =
      Betting.wealth (fun n (_ : Unit) => ((samples[n]?.getD 0 : ℚ) : ℝ))
        (direction * stake : ℚ) mean samples.length () := by
  rw [Rat.cast_list_prod, List.map_map, ← List.ofFn_getElem_eq_map samples]
  rw [List.prod_ofFn]
  unfold Betting.wealth
  rw [← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i _
  simp only [List.getElem?_eq_getElem i.isLt, Option.getD_some, Function.comp_apply,
    Betting.factor, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_one]

theorem fold_frames (p : Parameters) (samples : List ℚ) (s : State) :
    (samples.foldl (update p) s).frames = s.frames + samples.length := by
  induction samples generalizing s with
  | nil => simp
  | cons x xs ih =>
    simpa only [List.foldl_cons, List.length_cons, update, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using ih (update p s x)

theorem first_decision_sticky (p : Parameters) (s : State) (sample : ℚ)
    (previous : ℕ × Decision) (h : s.firstDecision = some previous) :
    (update p s sample).firstDecision = some previous := by
  simp only [update, h]

theorem rejection_sticky (p : Parameters) (s : State) (sample : ℚ)
    (h : s.anyRejection = true) : (update p s sample).anyRejection = true := by
  simp only [update, h, Bool.true_or]

theorem average_cast (xs : List ℚ) :
    ((average xs : ℚ) : ℝ) = (xs.map (fun (x : ℚ) => (x : ℝ))).sum / xs.length := by
  simp only [average, Rat.cast_div, Rat.cast_list_sum, Rat.cast_natCast]

theorem evaluate_exact {p : Parameters} {samples : List ℚ} {s : State}
    (h : evaluate p samples = some s) :
    validParameters p = true ∧ validObservations samples = true ∧
      s = samples.foldl (update p) (initial p) := by
  unfold evaluate at h
  split at h
  next hvalid =>
    have hb : validParameters p = true ∧ validObservations samples = true := by
      simpa only [Bool.and_eq_true] using hvalid
    obtain ⟨hp, hx⟩ := hb
    exact ⟨hp, hx, Option.some.inj h |>.symm⟩
  next => contradiction

theorem evaluate_frames {p : Parameters} {samples : List ℚ} {s : State}
    (h : evaluate p samples = some s) : s.frames = samples.length := by
  rw [(evaluate_exact h).2.2]
  simpa [initial] using fold_frames p samples (initial p)

theorem evaluate_products {p : Parameters} {samples : List ℚ} {s : State}
    (h : evaluate p samples = some s) :
    s.probes = [max 0 (p.target - p.margin), p.target, min 1 (p.target + p.margin)].map
      (exactProbe p.stakes samples) := by
  rw [(evaluate_exact h).2.2]
  exact all_prefix_products p samples

theorem parameters_sound {p : Parameters} (h : validParameters p = true) :
    0 < p.alpha ∧ p.alpha < 1 ∧ 0 ≤ p.target ∧ p.target ≤ 1 ∧
      0 < p.margin ∧ p.margin ≤ 1 ∧ p.stakes ≠ [] ∧ p.stakes.length ≤ 16 ∧
      (∀ stake ∈ p.stakes, 0 < stake ∧ stake ≤ 1) ∧ p.stakes.Pairwise (fun a b => a ≠ b) := by
  simpa only [validParameters, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, List.all_eq_true, and_assoc] using h

theorem observations_sound {xs : List ℚ} (h : validObservations xs = true) :
    xs ≠ [] ∧ xs.length ≤ 8192 ∧ ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1 := by
  simpa only [validObservations, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, decide_eq_true_eq, List.all_eq_true, and_assoc] using h

theorem decision_accepts (p : Parameters) (s : State) :
    decision p s = .accept ∨ decision p s = .contradictory ↔ accepts p s = true := by
  cases ha : accepts p s <;> cases hr : rejects p s <;> simp [decision, ha, hr]

theorem decision_rejects (p : Parameters) (s : State) :
    decision p s = .reject ∨ decision p s = .contradictory ↔ rejects p s = true := by
  cases ha : accepts p s <;> cases hr : rejects p s <;> simp [decision, ha, hr]

theorem acceptance_conditions {p : Parameters} {s : State} (h : accepts p s = true) :
    (p.target - p.margin ≤ 0 ∨ crossed p s (p.target - p.margin) 1 = true) ∧
      (1 ≤ p.target + p.margin ∨ crossed p s (p.target + p.margin) (-1) = true) := by
  simpa only [accepts, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using h

theorem rejection_conditions {p : Parameters} {s : State} (h : rejects p s = true) :
    (p.target + p.margin < 1 ∧ crossed p s (p.target + p.margin) 1 = true) ∨
      (0 < p.target - p.margin ∧ crossed p s (p.target - p.margin) (-1) = true) := by
  simpa only [rejects, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using h

theorem update_first_none (p : Parameters) (s : State) (sample : ℚ) :
    (update p s sample).firstDecision = none ↔
      s.firstDecision = none ∧ decision p (update p s sample) = .continue := by
  let next := {s with frames := s.frames + 1, probes := s.probes.map (updateProbe p.stakes sample)}
  have hdecision : decision p (update p s sample) = decision p next := rfl
  rw [hdecision]
  cases hf : s.firstDecision with
  | none =>
    simp only [update, hf]
    change (if decide (decision p next = .continue) then none
      else some (next.frames, decision p next)) = none ↔
      True ∧ decision p next = .continue
    cases decision p next <;> simp
  | some previous => simp [first_decision_sticky p s sample previous hf]

theorem shared_denominator_step (value oldDen numerator factorDen scale multiplier : ℚ)
    (hold : 0 < oldDen) (hfactor : 0 < factorDen) (hscale : 0 < scale)
    (hscaled : scale = factorDen * multiplier) :
    (value * (numerator * multiplier)) / (oldDen * scale) =
      (value / oldDen) * (numerator / factorDen) := by
  apply (div_eq_iff (ne_of_gt (mul_pos hold hscale))).mpr
  field_simp
  rw [hscaled]
  ring

theorem shared_denominator_average (numerators : List ℚ) (denominator : ℚ) :
    (numerators.map (fun n => n / denominator)).sum / numerators.length =
      numerators.sum / (denominator * numerators.length) := by
  have hsum : (numerators.map (fun n => n / denominator)).sum = numerators.sum / denominator := by
    induction numerators with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, add_div]
  rw [hsum]
  exact div_div _ _ _

theorem shared_denominator_crossing (total denominator count thresholdNum thresholdDen : ℚ)
    (hd : 0 < denominator) (hc : 0 < count) (ht : 0 < thresholdDen) :
    thresholdNum / thresholdDen ≤ total / (denominator * count) ↔
      thresholdNum * denominator * count ≤ total * thresholdDen := by
  rw [div_le_div_iff₀ ht (mul_pos hd hc)]
  ring_nf

end Rhone.Computation.BettingTranscript
