/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Ball.EValueCertifier
public import Rhone.Computation.Ball.Proof
public import Rhone.Computation.Ball.SqrtProof
public import Rhone.Computation.Ball.PowProof
public import Rhone.Statistics.EValues.BallEnclosure
public import Rhone.Statistics.EValues.EBenjaminiHochberg

/-! # Analytic soundness of the dyadic-ball e-value certifier -/

@[expose] public section

open scoped BigOperators
open Rhone.Statistics.DependenceBudget
open Rhone.Statistics.DependentPairedTest
open Rhone.Statistics.EValues
open Rhone.Statistics.EValues.EBenjaminiHochberg

namespace Rhone.Computation.Ball.EValueCertifier

section IntervalBridge

def dyadicToRatInterval (b : Ball.Dyadic) : RatInterval :=
  ⟨b.lower, b.upper, Ball.lower_le_upper b⟩

noncomputable def dyadicToRealInterval (b : Ball.Dyadic) : RealInterval :=
  (dyadicToRatInterval b).toReal

theorem dyadicToRatInterval_containsReal_iff (b : Ball.Dyadic) (v : ℝ) :
    (dyadicToRatInterval b).containsReal v ↔ (b.lower : ℝ) ≤ v ∧ v ≤ (b.upper : ℝ) :=
  Iff.rfl

theorem dyadicToRealInterval_contains_iff (b : Ball.Dyadic) (v : ℝ) :
    (dyadicToRealInterval b).contains v ↔ (b.lower : ℝ) ≤ v ∧ v ≤ (b.upper : ℝ) :=
  Iff.rfl

theorem decideConfidenceSetRejectionBall_eq_rat (α δ : Rat) (b : Ball.Dyadic) :
    decideConfidenceSetRejectionBall α δ b = decideConfidenceSetRejectionRat α δ (dyadicToRatInterval b) :=
  rfl

theorem decideConfidenceSetMembershipBall_eq_rat (α δ : Rat) (b : Ball.Dyadic) :
    decideConfidenceSetMembershipBall α δ b = decideConfidenceSetMembershipRat α δ (dyadicToRatInterval b) :=
  rfl

theorem decideConfidenceSetInnerWitnessBall_eq_rat (α δ : Rat) (b : Ball.Dyadic) :
    decideConfidenceSetInnerWitnessBall α δ b =
      decideConfidenceSetInnerWitnessRat α δ (dyadicToRatInterval b) :=
  rfl

theorem decideConfidenceSetRejectionBall_eq_true_iff (α δ : Rat) (b : Ball.Dyadic) :
    decideConfidenceSetRejectionBall α δ b = true ↔ δ < α ∧ 1 / (α - δ) ≤ b.lower := by
  rw [decideConfidenceSetRejectionBall_eq_rat]
  exact decideConfidenceSetRejectionRat_eq_true_iff α δ (dyadicToRatInterval b)

theorem decideConfidenceSetRejectionBall_eq_true_iff_real (α δ : Rat) (b : Ball.Dyadic) :
    decideConfidenceSetRejectionBall α δ b = true ↔
      (δ : ℝ) < (α : ℝ) ∧ 1 / ((α : ℝ) - (δ : ℝ)) ≤ (b.lower : ℝ) := by
  rw [decideConfidenceSetRejectionBall_eq_rat]
  exact decideConfidenceSetRejectionRat_eq_true_iff_real α δ (dyadicToRatInterval b)

theorem filterPossibilityGridBall_toList {Θ : Type} (grid : Array Θ) (B : Θ → Ball.Dyadic)
    (α δ : Rat) :
    (filterPossibilityGridBall grid B α δ).toList =
      filterPossibilityGridRat grid.toList (fun θ => dyadicToRatInterval (B θ)) α δ := by
  unfold filterPossibilityGridBall filterPossibilityGridRat
  simp [decideConfidenceSetMembershipBall_eq_rat]

end IntervalBridge

section BettingWealthSoundness

theorem evalBettingStepBall_contains_real {lam : Rat} {z : Ball.Dyadic} {v : ℝ} (e : Int)
    (hv : (z.lower : ℝ) ≤ v ∧ v ≤ (z.upper : ℝ)) :
    ((evalBettingStepBall lam z e).lower : ℝ) ≤ 1 + (lam : ℝ) * v ∧
      1 + (lam : ℝ) * v ≤ ((evalBettingStepBall lam z e).upper : ℝ) := by
  unfold evalBettingStepBall
  have hlam : ((Ball.roundBounds lam lam e).lower : ℝ) ≤ (lam : ℝ) ∧
      (lam : ℝ) ≤ ((Ball.roundBounds lam lam e).upper : ℝ) :=
    Ball.roundBounds_contains_real e ⟨le_rfl, le_rfl⟩
  exact Ball.add_contains_real e BallPow.oneBall_contains_one
    (Ball.mul_contains_real e hlam hv)

private theorem foldl_betting_contains_real {acc : Ball.Dyadic} {a : ℝ} (e : Int)
    (ha : (acc.lower : ℝ) ≤ a ∧ a ≤ (acc.upper : ℝ)) :
    ∀ {steps : List (Rat × Ball.Dyadic)} {zs : List ℝ},
      List.Forall₂ (fun p v => (p.2.lower : ℝ) ≤ v ∧ v ≤ (p.2.upper : ℝ)) steps zs →
      let res := steps.foldl (fun b p => Ball.mul b (evalBettingStepBall p.1 p.2 e) e) acc
      (res.lower : ℝ) ≤ a * (List.zipWith (fun p v => 1 + (p.1 : ℝ) * v) steps zs).prod ∧
        a * (List.zipWith (fun p v => 1 + (p.1 : ℝ) * v) steps zs).prod ≤ (res.upper : ℝ)
  | [], [], .nil => by simpa using ha
  | p :: rest, v :: vs, .cons hhead htail => by
    have hstep := evalBettingStepBall_contains_real (lam := p.1) e hhead
    have hacc' := Ball.mul_contains_real e ha hstep
    have ih := foldl_betting_contains_real e hacc' htail
    simpa [List.foldl_cons, List.zipWith_cons_cons, List.prod_cons, mul_assoc] using ih

theorem evalBettingWealthBall_contains_real {steps : Array (Rat × Ball.Dyadic)} {zs : List ℝ}
    (e : Int)
    (h : List.Forall₂ (fun p v => (p.2.lower : ℝ) ≤ v ∧ v ≤ (p.2.upper : ℝ)) steps.toList zs) :
    ((evalBettingWealthBall steps e).lower : ℝ) ≤
      (List.zipWith (fun p v => 1 + (p.1 : ℝ) * v) steps.toList zs).prod ∧
      (List.zipWith (fun p v => 1 + (p.1 : ℝ) * v) steps.toList zs).prod ≤
        ((evalBettingWealthBall steps e).upper : ℝ) := by
  unfold evalBettingWealthBall
  rw [← Array.foldl_toList]
  simpa using foldl_betting_contains_real e BallPow.oneBall_contains_one h

theorem evalBettingWealthBallSafe_contains_real {steps : Array (Rat × Ball.Dyadic)} {zs : List ℝ}
    {e : Int} {res : Ball.Dyadic}
    (hsafe : evalBettingWealthBallSafe steps e = some res)
    (h : List.Forall₂ (fun p v => (p.2.lower : ℝ) ≤ v ∧ v ≤ (p.2.upper : ℝ)) steps.toList zs) :
    (res.lower : ℝ) ≤ (List.zipWith (fun p v => 1 + (p.1 : ℝ) * v) steps.toList zs).prod ∧
      (List.zipWith (fun p v => 1 + (p.1 : ℝ) * v) steps.toList zs).prod ≤ (res.upper : ℝ) := by
  unfold evalBettingWealthBallSafe at hsafe
  split_ifs at hsafe with he
  have hres : evalBettingWealthBall steps e = res := Option.some.inj hsafe
  subst res
  exact evalBettingWealthBall_contains_real e h

private theorem foldl_score_betting_contains_real (lam : Rat) (e : Int) :
    ∀ (scores : List Rat) {acc : Ball.Dyadic} {a : ℝ},
      ((acc.lower : ℝ) ≤ a ∧ a ≤ (acc.upper : ℝ)) →
      let res := scores.foldl
        (fun b z => Ball.mul b (Ball.roundBounds (1 + lam * z) (1 + lam * z) e) e) acc
      (res.lower : ℝ) ≤ a * (scores.map fun (z : Rat) => 1 + (lam : ℝ) * (z : ℝ)).prod ∧
        a * (scores.map fun (z : Rat) => 1 + (lam : ℝ) * (z : ℝ)).prod ≤ (res.upper : ℝ)
  | [], _, _, ha => by simpa using ha
  | z :: rest, acc, a, ha => by
    have hcast : ((1 + lam * z : Rat) : ℝ) = 1 + (lam : ℝ) * (z : ℝ) := by
      push_cast
      rfl
    have hstep :
        ((Ball.roundBounds (1 + lam * z) (1 + lam * z) e).lower : ℝ) ≤
          1 + (lam : ℝ) * (z : ℝ) ∧
        1 + (lam : ℝ) * (z : ℝ) ≤
          ((Ball.roundBounds (1 + lam * z) (1 + lam * z) e).upper : ℝ) := by
      rw [← hcast]
      exact Ball.roundBounds_contains_real e ⟨le_rfl, le_rfl⟩
    have hacc' := Ball.mul_contains_real e ha hstep
    have ih := foldl_score_betting_contains_real lam e rest hacc'
    simpa [List.foldl_cons, List.map_cons, List.prod_cons, mul_assoc] using ih

theorem evalScoreBettingBall_contains_real (lam : Rat) (scores : Array Rat) (e : Int) :
    ((evalScoreBettingBall lam scores e).lower : ℝ) ≤
      (scores.toList.map fun (z : Rat) => 1 + (lam : ℝ) * (z : ℝ)).prod ∧
      (scores.toList.map fun (z : Rat) => 1 + (lam : ℝ) * (z : ℝ)).prod ≤
        ((evalScoreBettingBall lam scores e).upper : ℝ) := by
  unfold evalScoreBettingBall
  rw [← Array.foldl_toList]
  simpa using foldl_score_betting_contains_real lam e scores.toList BallPow.oneBall_contains_one

private theorem list_prod_ofFn_real {n : ℕ} (g : Fin n → ℝ) :
    (List.ofFn g).prod = ∏ i : Fin n, g i := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ih]

theorem evalScoreBettingBall_ofFn_contains_real {L : ℕ} (lam : Rat) (f : Fin L → Rat) (e : Int) :
    ((evalScoreBettingBall lam (Array.ofFn f) e).lower : ℝ) ≤
      ∏ t : Fin L, (1 + (lam : ℝ) * (f t : ℝ)) ∧
      ∏ t : Fin L, (1 + (lam : ℝ) * (f t : ℝ)) ≤
        ((evalScoreBettingBall lam (Array.ofFn f) e).upper : ℝ) := by
  have h := evalScoreBettingBall_contains_real lam (Array.ofFn f) e
  rw [Array.toList_ofFn, List.map_ofFn] at h
  simpa [Function.comp, list_prod_ofFn_real] using h

end BettingWealthSoundness

section ConfidenceSetSoundness

theorem ball_confidence_set_cert_sound {Θ X : Type*} [Fintype X]
    (E : Θ → X → ℝ) (B : Θ → X → Ball.Dyadic)
    (P Q : Law X) {θ : Θ}
    (hB : ∀ x, ((B θ x).lower : ℝ) ≤ E θ x ∧ E θ x ≤ ((B θ x).upper : ℝ))
    (he : ∀ x, 0 ≤ E θ x) (hQ : rejection Q (E θ) ≤ 1)
    {α δ : Rat} (hα : 0 ≤ α) (hTV : totalVariation P Q ≤ (δ : ℝ)) :
    1 - (α : ℝ) ≤ probability P (fun x => decideConfidenceSetMembershipBall α δ (B θ x) = true) ∧
    probability P (fun x => decideConfidenceSetRejectionBall α δ (B θ x) = true) ≤ (α : ℝ) := by
  simpa only [decideConfidenceSetMembershipBall_eq_rat, decideConfidenceSetRejectionBall_eq_rat] using
    computable_ball_confidence_set_sound E (fun θ' x' => dyadicToRatInterval (B θ' x')) P Q hB he hQ hα hTV

theorem ball_confidence_set_inner_witness_sound {Θ X : Type*}
    (M : Set Θ) (E : Θ → X → ℝ) (B : Θ → X → Ball.Dyadic)
    {θ : Θ} (hθ : θ ∈ M) {x : X}
    (hB : ((B θ x).lower : ℝ) ≤ E θ x ∧ E θ x ≤ ((B θ x).upper : ℝ))
    {α δ : Rat} (hwit : decideConfidenceSetInnerWitnessBall α δ (B θ x) = true) :
    θ ∈ (emitConfidenceSetCert M E (α : ℝ) (δ : ℝ) x).toSet :=
  computable_ball_inner_witness_sound M E
    (fun θ' x' => dyadicToRatInterval (B θ' x')) hθ hB hwit

theorem filterPossibilityGridBall_sound {Θ : Type} {X : Type*} [Fintype X]
    (grid : Array Θ) (E : Θ → X → ℝ) (B : Θ → X → Ball.Dyadic)
    (P Q : Law X) {θ : Θ} (hθ : θ ∈ grid.toList)
    (hB : ∀ x, ((B θ x).lower : ℝ) ≤ E θ x ∧ E θ x ≤ ((B θ x).upper : ℝ))
    (he : ∀ x, 0 ≤ E θ x) (hQ : rejection Q (E θ) ≤ 1)
    {α δ : Rat} (hα : 0 ≤ α) (hTV : totalVariation P Q ≤ (δ : ℝ)) :
    1 - (α : ℝ) ≤
      probability P
        (fun x => θ ∈ (filterPossibilityGridBall grid (fun θ' => B θ' x) α δ).toList) := by
  have h := filterPossibilityGridRat_sound grid.toList E
    (fun θ' x' => dyadicToRatInterval (B θ' x')) P Q hθ hB he hQ hα hTV
  simpa only [filterPossibilityGridBall_toList] using h

end ConfidenceSetSoundness

section EbhSoundness

private theorem list_filter_map_length {α β : Type*} (f : α → β) (p : β → Bool) (xs : List α) :
    ((xs.map f).filter p).length = (xs.filter fun x => p (f x)).length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.filter_cons]
    cases p (f x) <;> simp [ih]

theorem ebhCountLeBall_eq_ebhCountLeRat (α : Rat) (bs : Array Ball.Dyadic) (k : Nat) :
    ebhCountLeBall α bs k = ebhCountLeRat α (bs.toList.map (·.lower)) k := by
  unfold ebhCountLeBall ebhCountLeRat
  rw [← Array.length_toList, Array.toList_filter, List.length_map, Array.length_toList,
    list_filter_map_length]
  congr 1

theorem ebhCountBallAux_eq_ebhCountRatAux (α : Rat) (bs : Array Ball.Dyadic) :
    ∀ n : Nat, ebhCountBallAux α bs n = ebhCountRatAux α (bs.toList.map (·.lower)) n
  | 0 => rfl
  | k + 1 => by
    unfold ebhCountBallAux ebhCountRatAux
    rw [ebhCountLeBall_eq_ebhCountLeRat, ebhCountBallAux_eq_ebhCountRatAux α bs k]

theorem ebhCountBall_eq_ebhCountRat (α : Rat) (bs : Array Ball.Dyadic) :
    ebhCountBall α bs = ebhCountRat α (bs.toList.map (·.lower)) := by
  unfold ebhCountBall ebhCountRat
  rw [List.length_map, Array.length_toList]
  exact ebhCountBallAux_eq_ebhCountRatAux α bs bs.size

theorem ebhRejectBall_eq_ebhRejectRat (α : Rat) (bs : Array Ball.Dyadic) :
    (ebhRejectBall α bs).toList = ebhRejectRat α (bs.toList.map (·.lower)) := by
  unfold ebhRejectBall ebhRejectRat
  dsimp only
  rw [ebhCountBall_eq_ebhCountRat]
  split_ifs with h0
  · simp [List.map_const']
  · rw [Array.toList_map, List.map_map, List.length_map, Array.length_toList]
    refine List.map_congr_left fun b _ => ?_
    simp only [Function.comp_apply]

theorem ebhRejectBall_size (α : Rat) (bs : Array Ball.Dyadic) :
    (ebhRejectBall α bs).size = bs.size := by
  rw [← Array.length_toList, ebhRejectBall_eq_ebhRejectRat, ebhRejectRat_length,
    List.length_map, Array.length_toList]

def ebhRejectBallFinset {M : ℕ} (α : Rat) (B : Fin M → Ball.Dyadic) : Finset (Fin M) :=
  Finset.univ.filter fun i : Fin M =>
    (ebhRejectBall α (Array.ofFn B))[i.val]'(by
      rw [ebhRejectBall_size, Array.size_ofFn]; exact i.isLt) = true

private theorem ebhRejectBall_ofFn_toList_eq {M : ℕ} (α : Rat) (B : Fin M → Ball.Dyadic) :
    (ebhRejectBall α (Array.ofFn B)).toList =
      ebhRejectIntervalsRat α (List.ofFn fun i => dyadicToRatInterval (B i)) := by
  rw [ebhRejectBall_eq_ebhRejectRat, Array.toList_ofFn]
  unfold ebhRejectIntervalsRat
  rw [List.map_ofFn, List.map_ofFn]
  rfl

theorem ebhRejectBallFinset_eq_intervalsFinset {M : ℕ} (α : Rat) (B : Fin M → Ball.Dyadic) :
    ebhRejectBallFinset α B =
      ebhRejectIntervalsFinset α (fun i => dyadicToRatInterval (B i)) := by
  ext i
  simp only [ebhRejectBallFinset, ebhRejectIntervalsFinset, Finset.mem_filter,
    Finset.mem_univ, true_and]
  have hget :
      (ebhRejectBall α (Array.ofFn B))[i.val]'(by
        rw [ebhRejectBall_size, Array.size_ofFn]; exact i.isLt) =
      (ebhRejectIntervalsRat α (List.ofFn fun j => dyadicToRatInterval (B j)))[i.val]'(by
        rw [ebhRejectIntervalsRat_length, List.length_ofFn]; exact i.isLt) := by
    rw [← Array.getElem_toList]
    simp only [ebhRejectBall_ofFn_toList_eq]
  rw [hget]

theorem ebhRejectBall_sound {M : ℕ} {α : Rat} (hα : 0 < α)
    (B : Fin M → Ball.Dyadic) (e : Fin M → ℝ)
    (hB : ∀ i, ((B i).lower : ℝ) ≤ e i ∧ e i ≤ ((B i).upper : ℝ)) (i : Fin M)
    (hrej : (ebhRejectBall α (Array.ofFn B))[i.val]'(by
      rw [ebhRejectBall_size, Array.size_ofFn]; exact i.isLt) = true) :
    i ∈ ebhRejectSet M (α : ℝ) e := by
  have hi : i ∈ ebhRejectBallFinset α B := by
    simp only [ebhRejectBallFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hrej
  rw [ebhRejectBallFinset_eq_intervalsFinset] at hi
  simp only [ebhRejectIntervalsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact ebhRejectRat_sound hα (fun j => dyadicToRatInterval (B j)) e hB i hi

theorem ebhRejectBall_fdr_le_alpha {M : ℕ} {Ω : Type*} [Fintype Ω]
    (P : Law Ω) {α : Rat} (hM : 0 < M) (hα : 0 < α)
    (H₀ : Finset (Fin M)) (B : Fin M → Ω → Ball.Dyadic) (E : Fin M → Ω → ℝ)
    (hB : ∀ i ω, ((B i ω).lower : ℝ) ≤ E i ω ∧ E i ω ≤ ((B i ω).upper : ℝ))
    (hnonneg : ∀ i ∈ H₀, ∀ ω, 0 ≤ E i ω)
    (heval : ∀ i ∈ H₀, rejection P (E i) ≤ 1) :
    rejection P (fun ω => fdp H₀ (ebhRejectBallFinset α (fun i => B i ω))) ≤
      ((H₀.card : ℝ) / (M : ℝ)) * (α : ℝ) ∧
    rejection P (fun ω => fdp H₀ (ebhRejectBallFinset α (fun i => B i ω))) ≤ (α : ℝ) := by
  have hfun : (fun ω => fdp H₀ (ebhRejectBallFinset α (fun i => B i ω))) =
      fun ω => fdp H₀ (ebhRejectIntervalsFinset α (fun i => dyadicToRatInterval (B i ω))) := by
    funext ω
    rw [ebhRejectBallFinset_eq_intervalsFinset]
  rw [hfun]
  exact ebhRejectIntervalsRat_fdr_le_alpha P hM hα H₀
    (fun i ω => dyadicToRatInterval (B i ω)) E hB hnonneg heval

private theorem array_toList_map_eq_ofFn {α β : Type*} (xs : Array α) (f : α → β) :
    xs.toList.map f = List.ofFn fun i : Fin xs.size => f xs[i.val] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem ebhCountBall_le_card_ebhRejectSet {α : Rat} (hα : 0 < α)
    (balls : Array Ball.Dyadic) (e : Fin balls.size → ℝ)
    (hB : ∀ i : Fin balls.size,
      ((balls[i.val]).lower : ℝ) ≤ e i ∧ e i ≤ ((balls[i.val]).upper : ℝ)) :
    ebhCountBall α balls ≤ (ebhRejectSet balls.size (α : ℝ) e).card := by
  rw [ebhCountBall_eq_ebhCountRat, array_toList_map_eq_ofFn, ebhCountRat_ofFn_eq hα]
  have hαr : (0 : ℝ) < (α : ℝ) := Rat.cast_pos.mpr hα
  have hmono := (ebh_monotone_in_e hαr (e₁ := fun i : Fin balls.size => ((balls[i.val]).lower : ℝ))
    (e₂ := e) (fun i => (hB i).1)).1
  exact hmono.trans_eq (ebhCount_eq_card_ebhRejectSet hαr)

end EbhSoundness

section ScoreCastsAndMasterSoundness

theorem twoTimeWfScoreBall_cast_real (n1 n2 k1 k2 : Nat) :
    (twoTimeWfScoreBall n1 n2 k1 k2 : ℝ) =
      (k2 : ℝ) / (n2 : ℝ) - (k1 : ℝ) / (n1 : ℝ) := by
  unfold twoTimeWfScoreBall
  push_cast
  rfl

theorem treeBalanceScoreBall_cast_real (b : Bool) :
    (treeBalanceScoreBall b : ℝ) = if b then (2 : ℝ) / 3 else -(1 / 3) := by
  unfold treeBalanceScoreBall
  cases b <;> norm_num

theorem noisyStrataScoreBall_cast_real (wb : Bool × Bool) :
    (noisyStrataScoreBall wb : ℝ) =
      (if wb.1 then (1 : ℝ) else 0) - (if wb.2 then (1 : ℝ) else 0) := by
  unfold noisyStrataScoreBall
  cases wb.1 <;> cases wb.2 <;> norm_num

theorem pattersonF4ScoreBall_cast_real (nA nB nC nD kA kB kC kD : Nat) :
    (pattersonF4ScoreBall nA nB nC nD kA kB kC kD : ℝ) =
      ((kA : ℝ) / (nA : ℝ) - (kB : ℝ) / (nB : ℝ)) *
        ((kC : ℝ) / (nC : ℝ) - (kD : ℝ) / (nD : ℝ)) := by
  unfold pattersonF4ScoreBall
  push_cast
  rfl

theorem abbaScoreBall_cast_real (p : AbbaPattern) :
    (abbaScoreBall p : ℝ) =
      match p with
      | .abba => 1
      | .baba => -1
      | _ => 0 := by
  cases p <;> simp [abbaScoreBall]

theorem kingScoreBall_cast_real (φ0 : Rat) (g1 g2 : Nat) :
    (kingScoreBall φ0 g1 g2 : ℝ) =
      ((if g1 = 1 ∧ g2 = 1 then (1 : ℝ) else 0) -
        2 * (if (g1 = 0 ∧ g2 = 2) ∨ (g1 = 2 ∧ g2 = 0) then (1 : ℝ) else 0) -
        (φ0 : ℝ) * ((if g1 = 1 then (1 : ℝ) else 0) + (if g2 = 1 then (1 : ℝ) else 0))) / 2 := by
  unfold kingScoreBall
  split_ifs <;> push_cast <;> rfl

theorem ldscScoreBall_cast_real (B χHi χLo : Rat) :
    (ldscScoreBall B χHi χLo : ℝ) = ((χHi : ℝ) - (χLo : ℝ)) / (B : ℝ) := by
  unfold ldscScoreBall
  push_cast
  rfl

def reqBettingLam : EValueCertRequest → Rat
  | .twoTimeWf lam _ _ _ _ _ _ => lam
  | .treeBalance lam _ _ _ _ => lam
  | .noisyStrata lam _ _ _ _ => lam
  | .pattersonF4 lam _ _ _ _ _ _ _ _ => lam
  | .abbaBaba lam _ _ _ _ => lam
  | .kingKinship _ lam _ _ _ _ => lam
  | .ldsc _ lam _ _ _ _ => lam
  | .ebh _ _ _ => 0

def reqAlphaDelta : EValueCertRequest → Rat × Rat
  | .twoTimeWf _ α δ _ _ _ _ => (α, δ)
  | .treeBalance _ α δ _ _ => (α, δ)
  | .noisyStrata _ α δ _ _ => (α, δ)
  | .pattersonF4 _ α δ _ _ _ _ _ _ => (α, δ)
  | .abbaBaba _ α δ _ _ => (α, δ)
  | .kingKinship _ _ α δ _ _ => (α, δ)
  | .ldsc _ _ α δ _ _ => (α, δ)
  | .ebh α _ _ => (α, 0)

def reqExponent : EValueCertRequest → Int
  | .twoTimeWf _ _ _ e _ _ _ => e
  | .treeBalance _ _ _ e _ => e
  | .noisyStrata _ _ _ e _ => e
  | .pattersonF4 _ _ _ e _ _ _ _ _ => e
  | .abbaBaba _ _ _ e _ => e
  | .kingKinship _ _ _ _ e _ => e
  | .ldsc _ _ _ _ e _ => e
  | .ebh _ _ _ => 0

noncomputable def reqRealProduct : EValueCertRequest → ℝ
  | .ebh _ _ _ => 0
  | req =>
    ((requestScores req).toList.map fun (z : Rat) => 1 + (reqBettingLam req : ℝ) * (z : ℝ)).prod

def EValueCertAcceptedSpec : EValueCertRequest → Prop
  | .ebh α minRej balls =>
    (0 : ℝ) < (α : ℝ) ∧
      ∀ e : Fin balls.size → ℝ,
        (∀ i : Fin balls.size,
          ((balls[i.val]).lower : ℝ) ≤ e i ∧ e i ≤ ((balls[i.val]).upper : ℝ)) →
        minRej ≤ (ebhRejectSet balls.size (α : ℝ) e).card
  | req =>
    BallPow.checkExponentBound (reqExponent req) = true ∧
      (reqAlphaDelta req).2 < (reqAlphaDelta req).1 ∧
      1 / (((reqAlphaDelta req).1 : ℝ) - ((reqAlphaDelta req).2 : ℝ)) ≤ reqRealProduct req

theorem evalEValueCertBall_contains_real {req : EValueCertRequest} {b : Ball.Dyadic}
    (h : evalEValueCertBall req = some b) :
    BallPow.checkExponentBound (reqExponent req) = true ∧
      (b.lower : ℝ) ≤ reqRealProduct req ∧ reqRealProduct req ≤ (b.upper : ℝ) := by
  cases req with
  | ebh α minRej balls =>
    simp [evalEValueCertBall] at h
  | twoTimeWf lam α δ e n1 n2 obs
  | treeBalance lam α δ e obs
  | noisyStrata lam α δ e obs
  | pattersonF4 lam α δ e nA nB nC nD obs
  | abbaBaba lam α δ e obs
  | kingKinship φ0 lam α δ e obs
  | ldsc B lam α δ e obs =>
    simp only [evalEValueCertBall, reqExponent, reqRealProduct, reqBettingLam] at h ⊢
    split_ifs at h with he
    have hb : evalScoreBettingBall lam _ e = b := Option.some.inj h
    subst b
    exact ⟨he, evalScoreBettingBall_contains_real lam _ e⟩

private theorem betting_cert_accepted_aux {lam α δ : Rat} {e : Int} {scores : Array Rat}
    (h : (BallPow.checkExponentBound e &&
      decideConfidenceSetRejectionBall α δ (evalScoreBettingBall lam scores e)) = true) :
    BallPow.checkExponentBound e = true ∧
      δ < α ∧
      1 / ((α : ℝ) - (δ : ℝ)) ≤
        (scores.toList.map fun (z : Rat) => 1 + (lam : ℝ) * (z : ℝ)).prod := by
  rw [Bool.and_eq_true] at h
  have hrej_rat := (decideConfidenceSetRejectionBall_eq_true_iff α δ _).mp h.2
  have hrej_real := (decideConfidenceSetRejectionBall_eq_true_iff_real α δ _).mp h.2
  have hball := evalScoreBettingBall_contains_real lam scores e
  exact ⟨h.1, hrej_rat.1, hrej_real.2.trans hball.1⟩

theorem eValueCert_accepted_sound (req : EValueCertRequest)
    (h : evalEValueCert req = true) :
    EValueCertAcceptedSpec req := by
  cases req with
  | twoTimeWf lam α δ e n1 n2 obs
  | treeBalance lam α δ e obs
  | noisyStrata lam α δ e obs
  | pattersonF4 lam α δ e nA nB nC nD obs
  | abbaBaba lam α δ e obs
  | kingKinship φ0 lam α δ e obs
  | ldsc B lam α δ e obs =>
    simpa only [evalEValueCert, EValueCertAcceptedSpec, reqExponent, reqAlphaDelta,
      reqRealProduct, reqBettingLam] using betting_cert_accepted_aux h
  | ebh α minRej balls =>
    simp only [evalEValueCert, decide_eq_true_eq] at h
    refine ⟨Rat.cast_pos.mpr h.1, fun e hB => ?_⟩
    exact h.2.trans (ebhCountBall_le_card_ebhRejectSet h.1 balls e hB)

theorem eValueCert_betting_typeI_error_le_alpha {X : Type*} [Fintype X]
    (P Q : Law X) (lam α δ : Rat) (e : Int) (scores : X → Array Rat)
    (hnonneg : ∀ x, 0 ≤ ((scores x).toList.map fun (z : Rat) => 1 + (lam : ℝ) * (z : ℝ)).prod)
    (hQ : rejection Q
      (fun x => ((scores x).toList.map fun (z : Rat) => 1 + (lam : ℝ) * (z : ℝ)).prod) ≤ 1)
    (hα : 0 ≤ α) (hTV : totalVariation P Q ≤ (δ : ℝ)) :
    probability P (fun x =>
      (BallPow.checkExponentBound e &&
        decideConfidenceSetRejectionBall α δ (evalScoreBettingBall lam (scores x) e)) = true) ≤
      (α : ℝ) := by
  have hsub :
      ∀ x,
        (BallPow.checkExponentBound e &&
          decideConfidenceSetRejectionBall α δ (evalScoreBettingBall lam (scores x) e)) = true →
        decideConfidenceSetRejectionBall α δ (evalScoreBettingBall lam (scores x) e) = true := by
    intro x hx
    exact (Bool.and_eq_true _ _ |>.mp hx).2
  have hmono := probability_mono P hsub
  have hsound := (ball_confidence_set_cert_sound (Θ := Unit)
    (E := fun _ x => ((scores x).toList.map fun (z : Rat) => 1 + (lam : ℝ) * (z : ℝ)).prod)
    (B := fun _ x => evalScoreBettingBall lam (scores x) e)
    P Q (θ := ())
    (fun x => evalScoreBettingBall_contains_real lam (scores x) e)
    hnonneg hQ hα hTV).2
  exact hmono.trans hsound

theorem eValueCert_request_typeI_error_le_alpha {X : Type*} [Fintype X]
    (P Q : Law X) (α δ : Rat) (req : X → EValueCertRequest)
    (hnot_ebh : ∀ x a m bs, req x ≠ .ebh a m bs)
    (hparam : ∀ x, reqAlphaDelta (req x) = (α, δ))
    (hnonneg : ∀ x, 0 ≤ reqRealProduct (req x))
    (hQ : rejection Q (fun x => reqRealProduct (req x)) ≤ 1)
    (hα : 0 ≤ α) (hTV : totalVariation P Q ≤ (δ : ℝ)) :
    probability P (fun x => evalEValueCert (req x) = true) ≤ (α : ℝ) := by
  by_cases hδα : (δ : ℝ) < (α : ℝ)
  · have hsub :
        ∀ x, evalEValueCert (req x) = true →
          1 / ((α : ℝ) - (δ : ℝ)) ≤ reqRealProduct (req x) := by
      intro x hx
      have hspec := eValueCert_accepted_sound (req x) hx
      cases hr : req x with
      | ebh a m bs => exact absurd hr (hnot_ebh x a m bs)
      | twoTimeWf lam α' δ' e n1 n2 obs
      | treeBalance lam α' δ' e obs
      | noisyStrata lam α' δ' e obs
      | pattersonF4 lam α' δ' e nA nB nC nD obs
      | abbaBaba lam α' δ' e obs
      | kingKinship φ0 lam α' δ' e obs
      | ldsc B lam α' δ' e obs =>
        rw [hr] at hspec
        have hp := hparam x
        rw [hr] at hp
        simp only [reqAlphaDelta, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩
        simpa only [EValueCertAcceptedSpec, reqAlphaDelta, hr] using hspec.2.2
    exact (probability_mono P hsub).trans
      (dependence_inflated_evalue_soundness P Q (fun x => reqRealProduct (req x))
        hnonneg hQ hδα hTV)
  · have hzero : probability P (fun x => evalEValueCert (req x) = true) = 0 := by
      classical
      unfold probability
      apply Finset.sum_eq_zero
      intro x _
      have hfalse : evalEValueCert (req x) ≠ true := by
        intro hx
        have hspec := eValueCert_accepted_sound (req x) hx
        cases hr : req x with
        | ebh a m bs => exact absurd hr (hnot_ebh x a m bs)
        | twoTimeWf lam α' δ' e n1 n2 obs
        | treeBalance lam α' δ' e obs
        | noisyStrata lam α' δ' e obs
        | pattersonF4 lam α' δ' e nA nB nC nD obs
        | abbaBaba lam α' δ' e obs
        | kingKinship φ0 lam α' δ' e obs
        | ldsc B lam α' δ' e obs =>
          rw [hr] at hspec
          have hp := hparam x
          rw [hr] at hp
          simp only [reqAlphaDelta, Prod.mk.injEq] at hp
          rcases hp with ⟨rfl, rfl⟩
          exact hδα (Rat.cast_lt.mpr hspec.2.1)
      simp [hfalse]
    rw [hzero]
    exact Rat.cast_nonneg.mpr hα

end ScoreCastsAndMasterSoundness

section KernelVerifiedWitnesses

theorem witness_confidence_set_ball_treeBalance :
    evalEValueCert
      (.treeBalance (1 / 2) (1 / 20) (1 / 100) (-16)
        #[true, true, true, true, true, true, true, true, true, true, true, true]) = true := by
  decide +kernel

theorem witness_confidence_set_ball_ldsc :
    evalEValueCert
      (.ldsc 10 1 (1 / 20) (1 / 100) (-16)
        #[(20, 10), (25, 10), (20, 10), (20, 10), (15, 10)]) = true := by
  decide +kernel

theorem witness_confidence_set_ball_ebh :
    evalEValueCert
      (.ebh (1 / 10) 4
        #[⟨30, 0, 1⟩, ⟨28, 0, 1⟩, ⟨27, 0, 1⟩, ⟨26, 0, 1⟩, ⟨10, 0, 1⟩,
          ⟨5, 0, 1⟩, ⟨2, 0, 0⟩, ⟨1, 0, 0⟩, ⟨1, -1, 0⟩, ⟨1, -2, 0⟩]) = true := by
  decide +kernel

theorem witness_confidence_set_ball_dos_guard_rejects :
    evalEValueCert
      (.treeBalance (1 / 2) (1 / 20) (1 / 100) (-20000)
        #[true, true, true, true, true, true, true, true, true, true, true, true]) = false := by
  decide +kernel

end KernelVerifiedWitnesses

end Rhone.Computation.Ball.EValueCertifier
