/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Moran.Ibd
public import Rhone.MarkovChain.HaploidRecombinationHeterozygosity
public import Rhone.MarkovChain.JumpProcesses.WeightedUpdates
public import Rhone.MarkovChain.Trajectory

/-! # Founder identity by descent in multilocus Moran replacement with recombination -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.MoranRecombinationIbd

open Finset EffectiveSize
open HaploidRecombination (Draw sourceSlot drawWeight)
open DiploidRecombination (switchWeight)

abbrev MultilocusRoster (M K : ℕ) (A : Type*) := Fin M → Fin (K + 1) → A

def parentAt {M K : ℕ} (d : Draw M K) (l : Fin (K + 1)) : Fin M :=
  d.1 (sourceSlot d.2 l)

def replaceMoran {M K : ℕ} {A : Type*} (g : MultilocusRoster M K A) (die : Fin M)
    (d : Draw M K) : MultilocusRoster M K A :=
  fun x l => if x = die then g (parentAt d l) l else g x l

def eventWeight (M : ℕ) {K : ℕ} (r : Fin K → unitInterval) (e : Fin M × Draw M K) : ℝ :=
  drawWeight r e.2 / (M : ℝ)

def locusIbd {M K : ℕ} {A : Type*} [DecidableEq A] (l : Fin (K + 1))
    (g : MultilocusRoster M K A) : ℝ :=
  distinctCopyIbd M (fun x => g x l)

def jointTwoLocusIbd {M : ℕ} {A : Type*} [DecidableEq A]
    (g : MultilocusRoster M 1 A) : ℝ :=
  distinctCopyIbd M (fun x => (g x 0, g x 1))

def nextExpect {M K : ℕ} {A : Type*} (r : Fin K → unitInterval)
    (f : MultilocusRoster M K A → ℝ) (g : MultilocusRoster M K A) : ℝ :=
  ∑ e : Fin M × Draw M K, eventWeight M r e * f (replaceMoran g e.1 e.2)

private theorem switchWeight_nonneg {K : ℕ} (r : Fin K → unitInterval) (sw : Fin K → Bool) :
    0 ≤ switchWeight r sw := by
  apply prod_nonneg
  intro j _
  split <;> linarith [(r j).property.1, (r j).property.2]

private theorem sum_switchWeight {K : ℕ} (r : Fin K → unitInterval) :
    ∑ sw : Fin K → Bool, switchWeight r sw = 1 := by
  unfold switchWeight
  rw [← Fintype.prod_sum (κ := fun _ : Fin K => Bool)
    (fun j b => if b = true then (r j : ℝ) else 1 - (r j : ℝ))]
  simp

private theorem drawWeight_nonneg {M K : ℕ} (r : Fin K → unitInterval) (d : Draw M K) :
    0 ≤ drawWeight r d :=
  div_nonneg (switchWeight_nonneg r d.2) (pow_nonneg (Nat.cast_nonneg M) _)

private theorem sum_drawWeight {M K : ℕ} (hM : 0 < M) (r : Fin K → unitInterval) :
    ∑ d : Draw M K, drawWeight r d = 1 := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [Fintype.sum_prod_type]
  simp only [drawWeight, ← sum_div, sum_switchWeight]
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, mul_one, div_self (pow_ne_zero _ hM0)]

theorem eventWeight_nonneg (M : ℕ) {K : ℕ} (r : Fin K → unitInterval)
    (e : Fin M × Draw M K) : 0 ≤ eventWeight M r e :=
  div_nonneg (drawWeight_nonneg r e.2) (Nat.cast_nonneg M)

theorem sum_eventWeight {M K : ℕ} (hM : 0 < M) (r : Fin K → unitInterval) :
    ∑ e : Fin M × Draw M K, eventWeight M r e = 1 := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [Fintype.sum_prod_type]
  simp only [eventWeight, ← sum_div, sum_drawWeight hM r]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, div_self hM0]

private theorem average_seed {M K : ℕ} (hM : 0 < M) (slot : Fin (K + 1)) (f : Fin M → ℝ) :
    (∑ seeds : Fin (K + 1) → Fin M, f (seeds slot) / (M : ℝ) ^ (K + 1)) =
      (∑ p : Fin M, f p) / (M : ℝ) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have h : (∑ seeds : Fin (K + 1) → Fin M, f (seeds slot)) =
      (∑ p : Fin M, f p) * (M : ℝ) ^ K := by
    calc
      _ = ∑ seeds : Fin (K + 1) → Fin M,
            ∏ j : Fin (K + 1), if j = slot then f (seeds j) else 1 := by
        apply sum_congr rfl
        intro seeds _
        rw [Finset.prod_eq_single slot]
        · simp
        · intro j _ hj; simp [hj]
        · intro hmem; exact absurd (mem_univ slot) hmem
      _ = ∏ j : Fin (K + 1), ∑ p : Fin M, if j = slot then f p else 1 :=
        (Fintype.prod_sum (κ := fun _ : Fin (K + 1) => Fin M)
          (fun j p => if j = slot then f p else 1)).symm
      _ = (∑ p : Fin M, f p) * (M : ℝ) ^ K := by
        rw [← Finset.mul_prod_erase univ _ (mem_univ slot)]
        simp only [ite_true]
        congr 1
        have he : ∀ j ∈ univ.erase slot,
            (∑ p : Fin M, if j = slot then f p else (1 : ℝ)) = M := by
          intro j hj
          have hne : j ≠ slot := (mem_erase.mp hj).1
          simp only [hne, ite_false, sum_const, card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
        rw [Finset.prod_congr rfl he, Finset.prod_const, card_erase_of_mem (mem_univ slot),
          card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  rw [← sum_div, h, pow_succ', mul_div_mul_right _ _ (pow_ne_zero K hM0)]

theorem sum_drawWeight_parentAt {M K : ℕ} (hM : 0 < M) (r : Fin K → unitInterval)
    (l : Fin (K + 1)) (f : Fin M → ℝ) :
    (∑ d : Draw M K, drawWeight r d * f (parentAt d l)) = (∑ p : Fin M, f p) / (M : ℝ) := by
  rw [Fintype.sum_prod_type, sum_comm]
  have hinner (sw : Fin K → Bool) :
      (∑ seeds : Fin (K + 1) → Fin M,
          drawWeight r (seeds, sw) * f (parentAt (seeds, sw) l)) =
        switchWeight r sw * ((∑ p : Fin M, f p) / (M : ℝ)) := by
    have ht (seeds : Fin (K + 1) → Fin M) :
        drawWeight r (seeds, sw) * f (parentAt (seeds, sw) l) =
          switchWeight r sw * (f (seeds (sourceSlot sw l)) / (M : ℝ) ^ (K + 1)) := by
      unfold drawWeight parentAt
      ring
    simp_rw [ht, ← mul_sum]
    rw [average_seed hM (sourceSlot sw l) f]
  simp_rw [hinner, ← sum_mul, sum_switchWeight r, one_mul]

theorem parentAt_marginal {M K : ℕ} (hM : 0 < M) (r : Fin K → unitInterval)
    (l : Fin (K + 1)) (p : Fin M) :
    (∑ d : Draw M K, if parentAt d l = p then drawWeight r d else 0) = 1 / (M : ℝ) := by
  have h : (∑ d : Draw M K, if parentAt d l = p then drawWeight r d else 0) =
      ∑ d : Draw M K, drawWeight r d * (if parentAt d l = p then (1 : ℝ) else 0) := by
    apply sum_congr rfl
    intro d _
    by_cases hp : parentAt d l = p <;> simp [hp]
  rw [h, sum_drawWeight_parentAt hM r l (fun q => if q = p then (1 : ℝ) else 0)]
  simp

private theorem nextDistinctCopyIbd_eq_expect {M : ℕ} {A : Type*} [DecidableEq A]
    (g : Fin M → A) (w : Fin M → ℝ) :
    MoranIbd.nextDistinctCopyIbd g w =
      (∑ die : Fin M, ∑ p : Fin M,
        w p * distinctCopyIbd M (MoranIbd.replaceCopy g die p)) / (M : ℝ) := by
  have hEq (die p : Fin M) :
      distinctCopyIbd M (MoranIbd.replaceCopy g die p) =
        ∑ ab : Fin M × Fin M, distinctCopyPairMass M ab *
          MoranIbd.same (MoranIbd.replaceCopy g die p ab.1)
            (MoranIbd.replaceCopy g die p ab.2) := by
    rw [distinct_copy_ibd_pushforward]
    apply sum_congr rfl
    intro ab _
    by_cases h : MoranIbd.replaceCopy g die p ab.1 = MoranIbd.replaceCopy g die p ab.2 <;>
      simp [MoranIbd.same, h]
  unfold MoranIbd.nextDistinctCopyIbd MoranIbd.pairIbd
  calc
    _ = ∑ ab : Fin M × Fin M, (∑ die : Fin M, ∑ p : Fin M,
          distinctCopyPairMass M ab * (w p * MoranIbd.same
            (MoranIbd.replaceCopy g die p ab.1)
            (MoranIbd.replaceCopy g die p ab.2))) / (M : ℝ) := by
      apply sum_congr rfl
      intro ab _
      rw [← mul_div_assoc]
      congr 1
      simp only [mul_sum]
    _ = (∑ ab : Fin M × Fin M, ∑ die : Fin M, ∑ p : Fin M,
          distinctCopyPairMass M ab * (w p * MoranIbd.same
            (MoranIbd.replaceCopy g die p ab.1)
            (MoranIbd.replaceCopy g die p ab.2))) / (M : ℝ) := by
      rw [← sum_div]
    _ = (∑ die : Fin M, ∑ p : Fin M, ∑ ab : Fin M × Fin M,
          w p * (distinctCopyPairMass M ab * MoranIbd.same
            (MoranIbd.replaceCopy g die p ab.1)
            (MoranIbd.replaceCopy g die p ab.2))) / (M : ℝ) := by
      congr 1
      rw [sum_comm]
      apply sum_congr rfl
      intro die _
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro ab _
      ring
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro die _
      apply sum_congr rfl
      intro p _
      rw [← mul_sum, hEq]

/-- Source: durrett2008, sec. 1.2, proof of Thm. 1.3, p. 7; sec. 5.2, pp. 165–166. -/
theorem focal_locus_ibd_recursion {M K : ℕ} {A : Type*} [DecidableEq A] (hM : 2 ≤ M)
    (r : Fin K → unitInterval) (l : Fin (K + 1)) (g : MultilocusRoster M K A) :
    nextExpect r (locusIbd l) g =
      2 / (M : ℝ) ^ 2 + (1 - 2 / (M : ℝ) ^ 2) * locusIbd l g := by
  have hM0 : 0 < M := by omega
  let gL : Fin M → A := fun i => g i l
  have hstep : nextExpect r (locusIbd l) g =
      MoranIbd.nextDistinctCopyIbd gL (fun _ => 1 / (M : ℝ)) := by
    rw [nextDistinctCopyIbd_eq_expect]
    unfold nextExpect locusIbd
    rw [Fintype.sum_prod_type]
    have hinner (die : Fin M) :
        (∑ d : Draw M K,
            eventWeight M r (die, d) * distinctCopyIbd M (fun x => replaceMoran g die d x l)) =
          (∑ p : Fin M, (1 / (M : ℝ)) * distinctCopyIbd M (MoranIbd.replaceCopy gL die p)) /
            (M : ℝ) := by
      have ht (d : Draw M K) :
          eventWeight M r (die, d) * distinctCopyIbd M (fun x => replaceMoran g die d x l) =
            (drawWeight r d *
              distinctCopyIbd M (MoranIbd.replaceCopy gL die (parentAt d l))) / (M : ℝ) := by
        unfold eventWeight replaceMoran MoranIbd.replaceCopy
        dsimp only [gL]
        ring
      simp_rw [ht, ← sum_div]
      rw [sum_drawWeight_parentAt hM0 r l
        (fun p => distinctCopyIbd M (MoranIbd.replaceCopy gL die p))]
      congr 1
      rw [← mul_sum, one_div, mul_comm, ← div_eq_mul_inv]
    simp_rw [hinner, ← sum_div]
  rw [hstep, MoranIbd.neutral_moran_ibd hM gL]
  rfl

/-- Source: durrett2008, sec. 1.2, proof of Thm. 1.3, p. 7; sec. 5.2, pp. 165–166. -/
theorem two_locus_marker_ibd_recursion {M : ℕ} {A : Type*} [DecidableEq A] (hM : 2 ≤ M)
    (r : Fin 1 → unitInterval) (l : Fin 2) (g : MultilocusRoster M 1 A) :
    nextExpect r (locusIbd l) g =
      2 / (M : ℝ) ^ 2 + (1 - 2 / (M : ℝ) ^ 2) * locusIbd l g :=
  focal_locus_ibd_recursion hM r l g

/-- Source: durrett2008, sec. 1.2, proof of Thm. 1.3, p. 7; sec. 5.2, pp. 165–166. -/
theorem multilocus_marker_ibd_recursion {M K : ℕ} {A : Type*} [DecidableEq A] (hM : 2 ≤ M)
    (r : Fin (K + 2) → unitInterval) (l : Fin (K + 3)) (g : MultilocusRoster M (K + 2) A) :
    nextExpect r (locusIbd l) g =
      2 / (M : ℝ) ^ 2 + (1 - 2 / (M : ℝ) ^ 2) * locusIbd l g :=
  focal_locus_ibd_recursion hM r l g

def chain {M K : ℕ} {A : Type*} [Fintype A] (hM : 0 < M) (r : Fin K → unitInterval) :
    FinChain (MultilocusRoster M K A) :=
  FinChain.ofWeightedUpdate (eventWeight M r) (eventWeight_nonneg M r)
    (sum_eventWeight hM r) (fun g e => replaceMoran g e.1 e.2)

theorem chain_expect {M K : ℕ} {A : Type*} [Fintype A] (hM : 0 < M)
    (r : Fin K → unitInterval) (f : MultilocusRoster M K A → ℝ)
    (g : MultilocusRoster M K A) :
    (chain hM r).expect f g = nextExpect r f g :=
  FinChain.expect_ofWeightedUpdate _ _ _ _ f g

theorem chain_expectN_focal_ibd {M K : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hM : 2 ≤ M) (r : Fin K → unitInterval) (l : Fin (K + 1)) (t : ℕ)
    (g : MultilocusRoster M K A) :
    (chain (by omega : 0 < M) r).expectN t (locusIbd l) g =
      1 - (1 - 2 / (M : ℝ) ^ 2) ^ t * (1 - locusIbd l g) := by
  let C := chain (A := A) (by omega : 0 < M) r
  let f : MultilocusRoster M K A → ℝ := fun h => 1 - locusIbd l h
  have he : C.expect f = (1 - 2 / (M : ℝ) ^ 2) • f := by
    funext h
    change C.expect ((fun _ => 1) - locusIbd l) h = (1 - 2 / (M : ℝ) ^ 2) * f h
    rw [FinChain.expect_sub_fun, Pi.sub_apply, FinChain.expect_const, chain_expect,
      focal_locus_ibd_recursion hM r l h]
    dsimp only [f]
    ring
  have hnon : C.expectN t f g = (1 - 2 / (M : ℝ) ^ 2) ^ t * f g := by
    induction t with
    | zero => simp [f]
    | succ t ih =>
      rw [FinChain.expectN_succ', he, FinChain.expectN_smul, Pi.smul_apply, smul_eq_mul,
        ih, pow_succ']
      ring
  change C.expectN t ((fun _ => 1) - locusIbd l) g = _ at hnon
  rw [FinChain.expectN_sub_fun, Pi.sub_apply, FinChain.expectN_const] at hnon
  dsimp only [f] at hnon
  linarith

theorem chain_integral_focal_ibd {M K : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace (MultilocusRoster M K A)]
    [DiscreteMeasurableSpace (MultilocusRoster M K A)]
    (hM : 2 ≤ M) (r : Fin K → unitInterval) (l : Fin (K + 1)) (t : ℕ)
    (g : MultilocusRoster M K A) :
    ∫ ω, locusIbd l (ω t) ∂(chain (by omega : 0 < M) r).pathLaw g =
      1 - (1 - 2 / (M : ℝ) ^ 2) ^ t * (1 - locusIbd l g) := by
  rw [FinChain.integral_eval, chain_expectN_focal_ibd hM r l t g]

private theorem sum_fin1_bool (f : (Fin 1 → Bool) → ℝ) :
    (∑ sw : Fin 1 → Bool, f sw) = f (fun _ => false) + f (fun _ => true) := by
  let he : (Fin 1 → Bool) ≃ Bool :=
    { toFun := fun sw => sw 0
      invFun := fun b _ => b
      left_inv := fun sw => by funext i; fin_cases i; rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_equiv he.symm (fun b => f (fun _ => b)) f (fun _ => rfl),
    Fintype.sum_bool, add_comm]

private theorem switchWeight_fin1_false (r : Fin 1 → unitInterval) :
    switchWeight r (fun _ => false) = 1 - (r 0 : ℝ) := by
  rw [switchWeight, Fin.prod_univ_one]
  simp

private theorem switchWeight_fin1_true (r : Fin 1 → unitInterval) :
    switchWeight r (fun _ => true) = (r 0 : ℝ) := by
  rw [switchWeight, Fin.prod_univ_one]
  simp

private theorem sourceSlot_false_zero : sourceSlot (fun _ : Fin 1 => false) 0 = 0 := by decide
private theorem sourceSlot_false_one : sourceSlot (fun _ : Fin 1 => false) 1 = 0 := by decide
private theorem sourceSlot_true_zero : sourceSlot (fun _ : Fin 1 => true) 0 = 0 := by decide
private theorem sourceSlot_true_one : sourceSlot (fun _ : Fin 1 => true) 1 = 1 := by decide

theorem joint_ibd_no_recombination {M : ℕ} {A : Type*} [DecidableEq A] (hM : 2 ≤ M)
    (r : Fin 1 → unitInterval) (hr : (r 0 : ℝ) = 0) (g : MultilocusRoster M 1 A) :
    nextExpect r jointTwoLocusIbd g =
      2 / (M : ℝ) ^ 2 + (1 - 2 / (M : ℝ) ^ 2) * jointTwoLocusIbd g := by
  have hM0 : 0 < M := by omega
  let gP : Fin M → A × A := fun x => (g x 0, g x 1)
  have hstep : nextExpect r jointTwoLocusIbd g =
      MoranIbd.nextDistinctCopyIbd gP (fun _ => 1 / (M : ℝ)) := by
    rw [nextDistinctCopyIbd_eq_expect]
    unfold nextExpect jointTwoLocusIbd
    rw [Fintype.sum_prod_type]
    have hinner (die : Fin M) :
        (∑ d : Draw M 1, eventWeight M r (die, d) *
            distinctCopyIbd M (fun x => (replaceMoran g die d x 0, replaceMoran g die d x 1))) =
          (∑ p : Fin M, (1 / (M : ℝ)) * distinctCopyIbd M (MoranIbd.replaceCopy gP die p)) /
            (M : ℝ) := by
      rw [Fintype.sum_prod_type, sum_comm, sum_fin1_bool]
      have htrue : (∑ seeds : Fin 2 → Fin M,
          eventWeight M r (die, (seeds, fun _ => true)) *
            distinctCopyIbd M (fun x =>
              (replaceMoran g die (seeds, fun _ => true) x 0,
               replaceMoran g die (seeds, fun _ => true) x 1))) = 0 := by
        apply sum_eq_zero
        intro seeds _
        simp [eventWeight, drawWeight, switchWeight_fin1_true, hr]
      rw [htrue, add_zero]
      have hfalse (seeds : Fin 2 → Fin M) :
          eventWeight M r (die, (seeds, fun _ => false)) *
              distinctCopyIbd M (fun x =>
                (replaceMoran g die (seeds, fun _ => false) x 0,
                 replaceMoran g die (seeds, fun _ => false) x 1)) =
            (distinctCopyIbd M (MoranIbd.replaceCopy gP die (seeds 0)) / (M : ℝ) ^ (1 + 1)) /
              (M : ℝ) := by
        have hfun : (fun x =>
            (replaceMoran g die (seeds, fun _ => false) x 0,
             replaceMoran g die (seeds, fun _ => false) x 1)) =
            MoranIbd.replaceCopy gP die (seeds 0) := by
          funext x
          by_cases hx : x = die
          · subst x
            simp [replaceMoran, MoranIbd.replaceCopy, gP, parentAt,
              sourceSlot_false_zero, sourceSlot_false_one]
          · simp [replaceMoran, MoranIbd.replaceCopy, gP, hx]
        rw [hfun]
        simp only [eventWeight, drawWeight, switchWeight_fin1_false, hr, sub_zero]
        ring
      simp_rw [hfalse]
      rw [← sum_div, average_seed hM0 (0 : Fin 2)
        (fun p => distinctCopyIbd M (MoranIbd.replaceCopy gP die p))]
      congr 1
      rw [← mul_sum, one_div, mul_comm, ← div_eq_mul_inv]
    simp_rw [hinner, ← sum_div]
  rw [hstep, MoranIbd.neutral_moran_ibd hM gP]
  rfl

def distinctFounders (M : ℕ) : MultilocusRoster M 1 (Fin M) := fun i _ => i

private theorem founder_replace_joint_ibd {M : ℕ} (die p0 p1 : Fin M) :
    distinctCopyIbd M (fun x : Fin M =>
        (if x = die then p0 else x, if x = die then p1 else x)) =
      if p0 = p1 ∧ p0 ≠ die then 2 / ((M : ℝ) * (M - 1 : ℕ)) else 0 := by
  let h : Fin M → Fin M × Fin M := fun x => (if x = die then p0 else x, if x = die then p1 else x)
  change distinctCopyIbd M h = _
  unfold distinctCopyIbd
  rw [Fintype.sum_prod_type]
  set C : ℝ := 1 / ((M : ℝ) * (M - 1 : ℕ))
  by_cases hp : p0 = p1 ∧ p0 ≠ die
  · rw [ite_eq_left hp]
    rcases hp with ⟨rfl, hne⟩
    have hcell (x y : Fin M) :
        (if x ≠ y ∧ h x = h y then C else 0) =
          (if x = die ∧ y = p0 then C else 0) + (if x = p0 ∧ y = die then C else 0) := by
      by_cases hx : x = die
      · subst x
        by_cases hy : y = p0
        · subst y
          simp [h, hne, Ne.symm hne]
        · by_cases hyd : y = die
          · subst y
            simp [hy]
          · simp [h, hy, hyd, Ne.symm hy]
      · by_cases hy : y = die
        · subst y
          by_cases hxp : x = p0
          · subst x
            simp [h, hne]
          · simp [h, hx, hxp]
        · by_cases hxy : x = y
          · subst y
            simp [hx]
          · simp [h, hx, hy, hxy]
    have hsum1 : (∑ x : Fin M, ∑ y : Fin M, if x = die ∧ y = p0 then C else 0) = C := by
      have h1 (x : Fin M) :
          (∑ y : Fin M, if x = die ∧ y = p0 then C else 0) = if x = die then C else 0 := by
        by_cases hx : x = die <;> simp [hx]
      simp_rw [h1]
      simp
    have hsum2 : (∑ x : Fin M, ∑ y : Fin M, if x = p0 ∧ y = die then C else 0) = C := by
      have h2 (x : Fin M) :
          (∑ y : Fin M, if x = p0 ∧ y = die then C else 0) = if x = p0 then C else 0 := by
        by_cases hx : x = p0 <;> simp [hx]
      simp_rw [h2]
      simp
    simp_rw [hcell, sum_add_distrib, hsum1, hsum2]
    dsimp only [C]
    ring
  · rw [ite_eq_right hp]
    apply sum_eq_zero
    intro x _
    apply sum_eq_zero
    intro y _
    have hne : ¬ (x ≠ y ∧ h x = h y) := by
      rintro ⟨hxy, heq⟩
      by_cases hx : x = die
      · subst x
        have hyd : y ≠ die := Ne.symm hxy
        simp only [h, ite_true, hyd, ite_false, Prod.mk.injEq] at heq
        exact hp ⟨heq.1.trans heq.2.symm, heq.1.symm ▸ hyd⟩
      · by_cases hy : y = die
        · subst y
          simp only [h, hx, ite_false, ite_true, Prod.mk.injEq] at heq
          exact hp ⟨heq.1.symm.trans heq.2, heq.1 ▸ hx⟩
        · simp only [h, hx, hy, ite_false, Prod.mk.injEq] at heq
          exact hxy heq.1
    simp [hne]

theorem joint_ibd_from_distinct_founders {M : ℕ} (hM : 2 ≤ M) (r : Fin 1 → unitInterval) :
    nextExpect r jointTwoLocusIbd (distinctFounders M) =
      (2 / (M : ℝ) ^ 2) * (1 - (r 0 : ℝ) + (r 0 : ℝ) / (M : ℝ)) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM1 : ((M - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold nextExpect jointTwoLocusIbd
  rw [Fintype.sum_prod_type, sum_comm]
  have hdie (d : Draw M 1) :
      (∑ die : Fin M, eventWeight M r (die, d) *
          distinctCopyIbd M (fun x =>
            (replaceMoran (distinctFounders M) die d x 0,
             replaceMoran (distinctFounders M) die d x 1))) =
        drawWeight r d *
          (if parentAt d 0 = parentAt d 1 then 2 / (M : ℝ) ^ 2 else 0) := by
    have ht (die : Fin M) :
        eventWeight M r (die, d) *
            distinctCopyIbd M (fun x =>
              (replaceMoran (distinctFounders M) die d x 0,
               replaceMoran (distinctFounders M) die d x 1)) =
          (drawWeight r d / (M : ℝ)) *
            (if parentAt d 0 = parentAt d 1 ∧ parentAt d 0 ≠ die
              then 2 / ((M : ℝ) * (M - 1 : ℕ)) else 0) := by
      rw [← founder_replace_joint_ibd die (parentAt d 0) (parentAt d 1)]
      rfl
    simp_rw [ht, ← mul_sum]
    by_cases hp : parentAt d 0 = parentAt d 1
    · simp only [hp, true_and, ite_true]
      have hcnt : (∑ die : Fin M,
          if parentAt d 1 ≠ die then 2 / ((M : ℝ) * (M - 1 : ℕ)) else 0) =
          ((M - 1 : ℕ) : ℝ) * (2 / ((M : ℝ) * (M - 1 : ℕ))) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        congr 1
        have hf : (univ.filter fun die : Fin M => parentAt d 1 ≠ die) =
            univ.erase (parentAt d 1) := by
          ext die
          simp [ne_comm]
        rw [hf, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      rw [hcnt]
      field_simp [hM0, hM1]
    · simp [hp]
  simp_rw [hdie]
  rw [Fintype.sum_prod_type, sum_comm, sum_fin1_bool]
  have hfalse : (∑ seeds : Fin 2 → Fin M, drawWeight r (seeds, fun _ => false) *
      (if parentAt (seeds, fun _ => false) 0 = parentAt (seeds, fun _ => false) 1
        then 2 / (M : ℝ) ^ 2 else 0)) =
      (1 - (r 0 : ℝ)) * (2 / (M : ℝ) ^ 2) := by
    have hpt (seeds : Fin 2 → Fin M) :
        drawWeight r (seeds, fun _ => false) *
            (if parentAt (seeds, fun _ => false) 0 = parentAt (seeds, fun _ => false) 1
              then 2 / (M : ℝ) ^ 2 else 0) =
          ((1 - (r 0 : ℝ)) / (M : ℝ) ^ 2) * (2 / (M : ℝ) ^ 2) := by
      simp [drawWeight, switchWeight_fin1_false, parentAt,
        sourceSlot_false_zero, sourceSlot_false_one]
    simp_rw [hpt]
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    field_simp [hM0]
  have htrue : (∑ seeds : Fin 2 → Fin M, drawWeight r (seeds, fun _ => true) *
      (if parentAt (seeds, fun _ => true) 0 = parentAt (seeds, fun _ => true) 1
        then 2 / (M : ℝ) ^ 2 else 0)) =
      ((r 0 : ℝ) / (M : ℝ)) * (2 / (M : ℝ) ^ 2) := by
    have hpt (seeds : Fin 2 → Fin M) :
        drawWeight r (seeds, fun _ => true) *
            (if parentAt (seeds, fun _ => true) 0 = parentAt (seeds, fun _ => true) 1
              then 2 / (M : ℝ) ^ 2 else 0) =
          ((r 0 : ℝ) / (M : ℝ) ^ 2) * (2 / (M : ℝ) ^ 2) *
            (if seeds 0 = seeds 1 then (1 : ℝ) else 0) := by
      by_cases hs : seeds 0 = seeds 1 <;>
        simp [drawWeight, switchWeight_fin1_true, parentAt,
          sourceSlot_true_zero, sourceSlot_true_one, hs]
    simp_rw [hpt, ← mul_sum]
    let heq : (Fin 2 → Fin M) ≃ Fin M × Fin M :=
      { toFun := fun f => (f 0, f 1)
        invFun := fun p i => if i = 0 then p.1 else p.2
        left_inv := fun f => by funext i; fin_cases i <;> rfl
        right_inv := fun p => by simp }
    have hdiag : (∑ seeds : Fin 2 → Fin M, if seeds 0 = seeds 1 then (1 : ℝ) else 0) = M := by
      rw [← Fintype.sum_equiv heq.symm
        (fun p : Fin M × Fin M => if p.1 = p.2 then (1 : ℝ) else 0)
        (fun seeds => if seeds 0 = seeds 1 then (1 : ℝ) else 0)
        (fun p => by simp [heq]), Fintype.sum_prod_type]
      simp
    rw [hdiag]
    field_simp [hM0]
  rw [hfalse, htrue]
  ring

theorem joint_ibd_free_recombination_ne_square {M : ℕ} (hM : 3 ≤ M)
    (r : Fin 1 → unitInterval) (hr : (r 0 : ℝ) = 1) :
    nextExpect r jointTwoLocusIbd (distinctFounders M) ≠
      (nextExpect r (locusIbd 0) (distinctFounders M)) ^ 2 := by
  have hF0 : locusIbd 0 (distinctFounders M) = 0 := by
    unfold locusIbd distinctCopyIbd distinctFounders
    apply sum_eq_zero
    intro ab _
    by_cases h : ab.1 = ab.2 <;> simp [h]
  rw [joint_ibd_from_distinct_founders (by omega) r,
    focal_locus_ibd_recursion (by omega) r 0 (distinctFounders M), hF0, hr]
  have hMr : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (M : ℝ) ≠ 0 := by linarith
  intro h
  have hclear : 2 * (M : ℝ) = 4 := by
    have h1 : (2 / (M : ℝ) ^ 2) * (1 - 1 + 1 / (M : ℝ)) * (M : ℝ) ^ 4 =
        (2 / (M : ℝ) ^ 2 + (1 - 2 / (M : ℝ) ^ 2) * 0) ^ 2 * (M : ℝ) ^ 4 :=
      congrArg (fun x => x * (M : ℝ) ^ 4) h
    have hL : (2 / (M : ℝ) ^ 2) * (1 - 1 + 1 / (M : ℝ)) * (M : ℝ) ^ 4 = 2 * (M : ℝ) := by
      field_simp [hM0]
      ring
    have hR : (2 / (M : ℝ) ^ 2 + (1 - 2 / (M : ℝ) ^ 2) * 0) ^ 2 * (M : ℝ) ^ 4 = 4 := by
      field_simp [hM0]
      ring
    linarith
  linarith

def rZero : Fin 1 → unitInterval := fun _ => ⟨0, by constructor <;> norm_num⟩
def rThird : Fin 1 → unitInterval := fun _ => ⟨1 / 3, by constructor <;> norm_num⟩
def rOne : Fin 1 → unitInterval := fun _ => ⟨1, by constructor <;> norm_num⟩

theorem three_copy_joint_ibd_values :
    nextExpect rZero jointTwoLocusIbd (distinctFounders 3) = 2 / 9 ∧
      nextExpect rThird jointTwoLocusIbd (distinctFounders 3) = 14 / 81 ∧
      nextExpect rOne jointTwoLocusIbd (distinctFounders 3) = 2 / 27 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [joint_ibd_from_distinct_founders (by decide) rZero]
    norm_num [rZero]
  · rw [joint_ibd_from_distinct_founders (by decide) rThird]
    norm_num [rThird]
  · rw [joint_ibd_from_distinct_founders (by decide) rOne]
    norm_num [rOne]

end Rhone.MarkovChain.MoranRecombinationIbd
