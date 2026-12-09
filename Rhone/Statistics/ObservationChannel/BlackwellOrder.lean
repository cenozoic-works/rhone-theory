/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.DependentPairedTest.FiniteProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Observation channels, Blackwell refinement preorder, and data processing inequalities -/

@[expose] public section

open scoped BigOperators
namespace Rhone.Statistics.ObservationChannel

open Rhone.Statistics.DependenceBudget

structure ObsChannel (M X : Type*) [Fintype X] where
  law : M → Law X

theorem law_ext {X : Type*} [Fintype X] {P Q : Law X}
    (h : ∀ x, P.mass x = Q.mass x) : P = Q := by
  cases P with
  | mk pf pnn ptot =>
    cases Q with
    | mk qf qnn qtot =>
      have hfun : pf = qf := funext h
      subst hfun
      rfl

noncomputable def pushforward {X Y : Type*} [Fintype X] [Fintype Y]
    (P : Law X) (K : X → Law Y) : Law Y where
  mass := fun y => ∑ x, P.mass x * (K x).mass y
  nonneg := fun y => Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg x) ((K x).nonneg y)
  total := by
    rw [Finset.sum_comm]
    have h : ∀ x, (∑ y, P.mass x * (K x).mass y) = P.mass x := by
      intro x
      rw [← Finset.mul_sum, (K x).total, mul_one]
    simp_rw [h]
    exact P.total

noncomputable def detKernel {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) : X → Law Y :=
  fun x =>
    { mass := fun y => if y = f x then 1 else 0
      nonneg := fun y => by split_ifs <;> linarith
      total := by simp }

noncomputable def detPushforward {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (P : Law X) (f : X → Y) : Law Y :=
  pushforward P (detKernel f)

noncomputable def compKernel {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (K₁ : X → Law Y) (K₂ : Y → Law Z) : X → Law Z :=
  fun x => pushforward (K₁ x) K₂

theorem pushforward_comp {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (P : Law X) (K₁ : X → Law Y) (K₂ : Y → Law Z) :
    pushforward (pushforward P K₁) K₂ = pushforward P (compKernel K₁ K₂) := by
  apply law_ext
  intro z
  change (∑ y, (∑ x, P.mass x * (K₁ x).mass y) * (K₂ y).mass z) =
      ∑ x, P.mass x * ∑ y, (K₁ x).mass y * (K₂ y).mass z
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem pushforward_detKernel_id {X : Type*} [Fintype X] [DecidableEq X] (P : Law X) :
    pushforward P (detKernel id) = P := by
  apply law_ext
  intro x
  change (∑ x', P.mass x' * if x = x' then 1 else 0) = P.mass x
  simp [mul_ite]

theorem rejection_pushforward {X Y : Type*} [Fintype X] [Fintype Y]
    (P : Law X) (K : X → Law Y) (φ : Y → ℝ) :
    rejection (pushforward P K) φ = readoutRejection P K φ :=
  rfl

def Refines {M X Y : Type*} [Fintype X] [Fintype Y]
    (Φ₁ : ObsChannel M X) (Φ₂ : ObsChannel M Y) : Prop :=
  ∃ K : X → Law Y, ∀ m, pushforward (Φ₁.law m) K = Φ₂.law m

theorem refines_refl {M X : Type*} [Fintype X] (Φ : ObsChannel M X) : Refines Φ Φ := by
  classical
  exact ⟨detKernel id, fun m => pushforward_detKernel_id (Φ.law m)⟩

theorem refines_trans {M X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {Φ₁ : ObsChannel M X} {Φ₂ : ObsChannel M Y} {Φ₃ : ObsChannel M Z}
    (h₁₂ : Refines Φ₁ Φ₂) (h₂₃ : Refines Φ₂ Φ₃) : Refines Φ₁ Φ₃ := by
  obtain ⟨K₁, hK₁⟩ := h₁₂
  obtain ⟨K₂, hK₂⟩ := h₂₃
  exact ⟨compKernel K₁ K₂, fun m => by rw [← pushforward_comp, hK₁ m, hK₂ m]⟩

noncomputable def prodLaw {X Y : Type*} [Fintype X] [Fintype Y]
    (P : Law X) (Q : Law Y) : Law (X × Y) where
  mass := fun xy => P.mass xy.1 * Q.mass xy.2
  nonneg := fun xy => mul_nonneg (P.nonneg xy.1) (Q.nonneg xy.2)
  total := by
    rw [Fintype.sum_prod_type]
    have h : ∀ x, (∑ y, P.mass x * Q.mass y) = P.mass x := by
      intro x
      rw [← Finset.mul_sum, Q.total, mul_one]
    simp_rw [h]
    exact P.total

noncomputable def prodChannel {M X Y : Type*} [Fintype X] [Fintype Y]
    (Φ₁ : ObsChannel M X) (Φ₂ : ObsChannel M Y) : ObsChannel M (X × Y) where
  law := fun m => prodLaw (Φ₁.law m) (Φ₂.law m)

theorem prodChannel_refines_left {M X Y : Type*} [Fintype X] [Fintype Y]
    (Φ₁ : ObsChannel M X) (Φ₂ : ObsChannel M Y) :
    Refines (prodChannel Φ₁ Φ₂) Φ₁ := by
  classical
  refine ⟨detKernel Prod.fst, fun m => ?_⟩
  apply law_ext
  intro x
  change (∑ xy : X × Y,
      (Φ₁.law m).mass xy.1 * (Φ₂.law m).mass xy.2 * (if x = xy.1 then 1 else 0)) =
      (Φ₁.law m).mass x
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x', (∑ y, (Φ₁.law m).mass x' * (Φ₂.law m).mass y *
      (if x = x' then 1 else 0)) = (Φ₁.law m).mass x' * (if x = x' then 1 else 0) := by
    intro x'
    have hrw : ∀ y, (Φ₁.law m).mass x' * (Φ₂.law m).mass y * (if x = x' then 1 else 0) =
        ((Φ₁.law m).mass x' * (if x = x' then 1 else 0)) * (Φ₂.law m).mass y := by
      intro y; ring
    simp_rw [hrw]
    rw [← Finset.mul_sum, (Φ₂.law m).total, mul_one]
  simp_rw [hinner]
  simp [mul_ite]

theorem prodChannel_refines_right {M X Y : Type*} [Fintype X] [Fintype Y]
    (Φ₁ : ObsChannel M X) (Φ₂ : ObsChannel M Y) :
    Refines (prodChannel Φ₁ Φ₂) Φ₂ := by
  classical
  refine ⟨detKernel Prod.snd, fun m => ?_⟩
  apply law_ext
  intro y
  change (∑ xy : X × Y,
      (Φ₁.law m).mass xy.1 * (Φ₂.law m).mass xy.2 * (if y = xy.2 then 1 else 0)) =
      (Φ₂.law m).mass y
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ y', (∑ x, (Φ₁.law m).mass x * (Φ₂.law m).mass y' *
      (if y = y' then 1 else 0)) = (Φ₂.law m).mass y' * (if y = y' then 1 else 0) := by
    intro y'
    have hrw : ∀ x, (Φ₁.law m).mass x * (Φ₂.law m).mass y' * (if y = y' then 1 else 0) =
        (Φ₁.law m).mass x * ((Φ₂.law m).mass y' * (if y = y' then 1 else 0)) := by
      intro x; ring
    simp_rw [hrw]
    rw [← Finset.sum_mul, (Φ₁.law m).total, one_mul]
  simp_rw [hinner]
  simp [mul_ite]

noncomputable def iidKernel {X Y : Type*} [Fintype X] [Fintype Y]
    (K : X → Law Y) (N : ℕ) : (Fin N → X) → Law (Fin N → Y) :=
  fun x =>
    { mass := fun y => ∏ i, (K (x i)).mass (y i)
      nonneg := fun y => Finset.prod_nonneg fun i _ => (K (x i)).nonneg (y i)
      total := by
        rw [← Fintype.prod_sum]
        simp [(K _).total] }

theorem pushforward_iid {X Y : Type*} [Fintype X] [Fintype Y]
    (P : Law X) (K : X → Law Y) (N : ℕ) :
    pushforward (DependentPairedTest.iid P N) (iidKernel K N) =
      DependentPairedTest.iid (pushforward P K) N := by
  apply law_ext
  intro y
  change (∑ x : Fin N → X, (∏ i, P.mass (x i)) * ∏ i, (K (x i)).mass (y i)) =
      ∏ i, ∑ x, P.mass x * (K x).mass (y i)
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => P.mass x * (K x).mass (y i))).symm

noncomputable def hellingerAffinity {X : Type*} [Fintype X] (P Q : Law X) : ℝ :=
  ∑ x, Real.sqrt (P.mass x * Q.mass x)

noncomputable def squaredHellinger {X : Type*} [Fintype X] (P Q : Law X) : ℝ :=
  (∑ x, (Real.sqrt (P.mass x) - Real.sqrt (Q.mass x)) ^ 2) / 2

theorem hellingerAffinity_comm {X : Type*} [Fintype X] (P Q : Law X) :
    hellingerAffinity P Q = hellingerAffinity Q P := by
  unfold hellingerAffinity
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_comm]

theorem hellingerAffinity_nonneg {X : Type*} [Fintype X] (P Q : Law X) :
    0 ≤ hellingerAffinity P Q :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem squaredHellinger_nonneg {X : Type*} [Fintype X] (P Q : Law X) :
    0 ≤ squaredHellinger P Q := by
  unfold squaredHellinger
  positivity

theorem squaredHellinger_eq_one_sub_affinity {X : Type*} [Fintype X] (P Q : Law X) :
    squaredHellinger P Q = 1 - hellingerAffinity P Q := by
  have hterm : ∀ x, (Real.sqrt (P.mass x) - Real.sqrt (Q.mass x)) ^ 2 =
      P.mass x - 2 * Real.sqrt (P.mass x * Q.mass x) + Q.mass x := by
    intro x
    have h1 : Real.sqrt (P.mass x) ^ 2 = P.mass x := Real.sq_sqrt (P.nonneg x)
    have h2 : Real.sqrt (Q.mass x) ^ 2 = Q.mass x := Real.sq_sqrt (Q.nonneg x)
    have h3 : Real.sqrt (P.mass x * Q.mass x) =
        Real.sqrt (P.mass x) * Real.sqrt (Q.mass x) :=
      Real.sqrt_mul (P.nonneg x) (Q.mass x)
    nlinarith [h1, h2, h3]
  unfold squaredHellinger hellingerAffinity
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, P.total, Q.total]
  ring

theorem hellingerAffinity_le_one {X : Type*} [Fintype X] (P Q : Law X) :
    hellingerAffinity P Q ≤ 1 := by
  have h1 := squaredHellinger_nonneg P Q
  rw [squaredHellinger_eq_one_sub_affinity] at h1
  linarith

def AbsCont {X : Type*} [Fintype X] (P Q : Law X) : Prop :=
  ∀ x, Q.mass x = 0 → P.mass x = 0

theorem absCont_refl {X : Type*} [Fintype X] (P : Law X) : AbsCont P P :=
  fun _ h => h

theorem absCont_trans {X : Type*} [Fintype X] {P Q R : Law X}
    (hPQ : AbsCont P Q) (hQR : AbsCont Q R) : AbsCont P R :=
  fun x hR => hPQ x (hQR x hR)

theorem absCont_pushforward {X Y : Type*} [Fintype X] [Fintype Y]
    {P Q : Law X} (K : X → Law Y) (hac : AbsCont P Q) :
    AbsCont (pushforward P K) (pushforward Q K) := by
  intro y hqy
  have hnn : ∀ x ∈ (Finset.univ : Finset X), 0 ≤ Q.mass x * (K x).mass y :=
    fun x _ => mul_nonneg (Q.nonneg x) ((K x).nonneg y)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hqy
  change ∑ x, P.mass x * (K x).mass y = 0
  refine Finset.sum_eq_zero fun x hx => ?_
  rcases mul_eq_zero.mp (hzero x hx) with hqx | hkx
  · rw [hac x hqx, zero_mul]
  · rw [hkx, mul_zero]

noncomputable def chiSqDivergence {X : Type*} [Fintype X] (P Q : Law X) : ℝ :=
  ∑ x, (P.mass x - Q.mass x) ^ 2 / Q.mass x

theorem chiSqDivergence_absCont {X : Type*} [Fintype X] {P Q : Law X}
    (hac : AbsCont P Q) :
    chiSqDivergence P Q = (∑ x, P.mass x ^ 2 / Q.mass x) - 1 ∧
    (∀ s : Finset X, (∀ x, Q.mass x ≠ 0 → x ∈ s) →
      chiSqDivergence P Q = ∑ x ∈ s, (P.mass x - Q.mass x) ^ 2 / Q.mass x) ∧
    (∀ x, Q.mass x = 0 → P.mass x = 0 ∧ (P.mass x - Q.mass x) ^ 2 / Q.mass x = 0) := by
  have hterm : ∀ x, (P.mass x - Q.mass x) ^ 2 / Q.mass x =
      P.mass x ^ 2 / Q.mass x - 2 * P.mass x + Q.mass x := by
    intro x
    by_cases hq : Q.mass x = 0
    · have hp : P.mass x = 0 := hac x hq
      simp [hq, hp]
    · field_simp [hq]
      ring
  refine ⟨?_, ?_, ?_⟩
  · unfold chiSqDivergence
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, P.total, Q.total]
    ring
  · intro s hs
    unfold chiSqDivergence
    symm
    refine Finset.sum_subset (Finset.subset_univ s) fun x _ hxs => ?_
    have hq : Q.mass x = 0 := by
      by_contra hne
      exact hxs (hs x hne)
    rw [hq, div_zero]
  · intro x hq
    have hp : P.mass x = 0 := hac x hq
    exact ⟨hp, by simp [hq, hp]⟩

theorem chiSqDivergence_nonneg_of_absCont {X : Type*} [Fintype X] {P Q : Law X}
    (hac : AbsCont P Q) : 0 ≤ chiSqDivergence P Q := by
  unfold chiSqDivergence
  refine Finset.sum_nonneg fun x _ => ?_
  by_cases hq : Q.mass x = 0
  · rw [hac x hq, hq, sub_self, zero_pow two_ne_zero, zero_div]
  · exact div_nonneg (sq_nonneg _) (Q.nonneg x)

theorem chiSqDivergence_eq_zero_iff_of_absCont {X : Type*} [Fintype X] {P Q : Law X}
    (hac : AbsCont P Q) : chiSqDivergence P Q = 0 ↔ P = Q := by
  constructor
  · intro h0
    apply law_ext
    intro x
    have hterm_nn : ∀ y ∈ (Finset.univ : Finset X),
        0 ≤ (P.mass y - Q.mass y) ^ 2 / Q.mass y :=
      fun y _ => div_nonneg (sq_nonneg _) (Q.nonneg y)
    have hx0 : (P.mass x - Q.mass x) ^ 2 / Q.mass x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp h0 x (Finset.mem_univ x)
    by_cases hq : Q.mass x = 0
    · rw [hac x hq, hq]
    · have hsq : (P.mass x - Q.mass x) ^ 2 = 0 := (div_eq_zero_iff.mp hx0).resolve_right hq
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl
    unfold chiSqDivergence
    simp

theorem totalVariation_comm {X : Type*} [Fintype X] (P Q : Law X) :
    totalVariation P Q = totalVariation Q P := by
  unfold totalVariation
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  exact abs_sub_comm (P.mass x) (Q.mass x)

theorem totalVariation_nonneg {X : Type*} [Fintype X] (P Q : Law X) :
    0 ≤ totalVariation P Q := by
  unfold totalVariation
  positivity

theorem tv_pushforward_le {X Y : Type*} [Fintype X] [Fintype Y]
    (P Q : Law X) (K : X → Law Y) :
    totalVariation (pushforward P K) (pushforward Q K) ≤ totalVariation P Q := by
  unfold totalVariation
  have hsum : (∑ y, |(pushforward P K).mass y - (pushforward Q K).mass y|) ≤
      ∑ x, |P.mass x - Q.mass x| := by
    calc
      ∑ y, |(pushforward P K).mass y - (pushforward Q K).mass y|
          = ∑ y, |∑ x, (P.mass x - Q.mass x) * (K x).mass y| := by
            apply Finset.sum_congr rfl
            intro y _
            change |∑ x, P.mass x * (K x).mass y - ∑ x, Q.mass x * (K x).mass y| = _
            rw [← Finset.sum_sub_distrib]
            congr 1
            apply Finset.sum_congr rfl
            intro x _
            ring
      _ ≤ ∑ y, ∑ x, |(P.mass x - Q.mass x) * (K x).mass y| :=
            Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y, ∑ x, |P.mass x - Q.mass x| * (K x).mass y := by
            apply Finset.sum_congr rfl
            intro y _
            apply Finset.sum_congr rfl
            intro x _
            rw [abs_mul, abs_of_nonneg ((K x).nonneg y)]
      _ = ∑ x, ∑ y, |P.mass x - Q.mass x| * (K x).mass y := Finset.sum_comm
      _ = ∑ x, |P.mass x - Q.mass x| := by
            apply Finset.sum_congr rfl
            intro x _
            rw [← Finset.mul_sum, (K x).total, mul_one]
  linarith

theorem hellingerAffinity_le_pushforward {X Y : Type*} [Fintype X] [Fintype Y]
    (P Q : Law X) (K : X → Law Y) :
    hellingerAffinity P Q ≤ hellingerAffinity (pushforward P K) (pushforward Q K) := by
  have hy : ∀ y : Y,
      (∑ x, Real.sqrt (P.mass x * Q.mass x) * (K x).mass y) ≤
      Real.sqrt ((pushforward P K).mass y * (pushforward Q K).mass y) := by
    intro y
    let a : X → ℝ := fun x => Real.sqrt (P.mass x * (K x).mass y)
    let b : X → ℝ := fun x => Real.sqrt (Q.mass x * (K x).mass y)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    have hab : ∀ x, a x * b x = Real.sqrt (P.mass x * Q.mass x) * (K x).mass y := by
      intro x
      dsimp only [a, b]
      rw [← Real.sqrt_mul (mul_nonneg (P.nonneg x) ((K x).nonneg y))]
      have hmul : P.mass x * (K x).mass y * (Q.mass x * (K x).mass y) =
          (P.mass x * Q.mass x) * ((K x).mass y * (K x).mass y) := by ring
      rw [hmul, Real.sqrt_mul (mul_nonneg (P.nonneg x) (Q.nonneg x)),
        Real.sqrt_mul_self ((K x).nonneg y)]
    have ha2 : (∑ x, a x ^ 2) = (pushforward P K).mass y := by
      apply Finset.sum_congr rfl
      intro x _
      exact Real.sq_sqrt (mul_nonneg (P.nonneg x) ((K x).nonneg y))
    have hb2 : (∑ x, b x ^ 2) = (pushforward Q K).mass y := by
      apply Finset.sum_congr rfl
      intro x _
      exact Real.sq_sqrt (mul_nonneg (Q.nonneg x) ((K x).nonneg y))
    simp_rw [hab] at hcs
    rw [ha2, hb2] at hcs
    have hnn : 0 ≤ ∑ x, Real.sqrt (P.mass x * Q.mass x) * (K x).mass y :=
      Finset.sum_nonneg fun x _ => mul_nonneg (Real.sqrt_nonneg _) ((K x).nonneg y)
    calc
      ∑ x, Real.sqrt (P.mass x * Q.mass x) * (K x).mass y
          = Real.sqrt ((∑ x, Real.sqrt (P.mass x * Q.mass x) * (K x).mass y) ^ 2) :=
            (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt ((pushforward P K).mass y * (pushforward Q K).mass y) :=
            Real.sqrt_le_sqrt hcs
  calc
    hellingerAffinity P Q
        = ∑ x, Real.sqrt (P.mass x * Q.mass x) * ∑ y, (K x).mass y := by
          unfold hellingerAffinity
          apply Finset.sum_congr rfl
          intro x _
          rw [(K x).total, mul_one]
    _ = ∑ x, ∑ y, Real.sqrt (P.mass x * Q.mass x) * (K x).mass y := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
    _ = ∑ y, ∑ x, Real.sqrt (P.mass x * Q.mass x) * (K x).mass y := Finset.sum_comm
    _ ≤ ∑ y, Real.sqrt ((pushforward P K).mass y * (pushforward Q K).mass y) :=
          Finset.sum_le_sum fun y _ => hy y
    _ = hellingerAffinity (pushforward P K) (pushforward Q K) := rfl

theorem squaredHellinger_pushforward_le {X Y : Type*} [Fintype X] [Fintype Y]
    (P Q : Law X) (K : X → Law Y) :
    squaredHellinger (pushforward P K) (pushforward Q K) ≤ squaredHellinger P Q := by
  rw [squaredHellinger_eq_one_sub_affinity, squaredHellinger_eq_one_sub_affinity]
  linarith [hellingerAffinity_le_pushforward P Q K]

theorem chiSq_pushforward_le {X Y : Type*} [Fintype X] [Fintype Y]
    (P Q : Law X) (K : X → Law Y) (hac : ∀ x, Q.mass x = 0 → P.mass x = 0) :
    chiSqDivergence (pushforward P K) (pushforward Q K) ≤ chiSqDivergence P Q := by
  classical
  have hy : ∀ y : Y,
      ((pushforward P K).mass y - (pushforward Q K).mass y) ^ 2 / (pushforward Q K).mass y ≤
      ∑ x, ((P.mass x - Q.mass x) ^ 2 / Q.mass x) * (K x).mass y := by
    intro y
    rcases eq_or_ne ((pushforward Q K).mass y) 0 with hqy0 | hqy
    · rw [hqy0, div_zero]
      exact Finset.sum_nonneg fun x _ =>
        mul_nonneg (div_nonneg (sq_nonneg _) (Q.nonneg x)) ((K x).nonneg y)
    · have hqy_pos : 0 < (pushforward Q K).mass y :=
        lt_of_le_of_ne ((pushforward Q K).nonneg y) (Ne.symm hqy)
      let a : X → ℝ := fun x =>
        if Q.mass x = 0 then 0
        else ((P.mass x - Q.mass x) / Real.sqrt (Q.mass x)) * Real.sqrt ((K x).mass y)
      let b : X → ℝ := fun x => Real.sqrt (Q.mass x * (K x).mass y)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
      have hab : ∀ x, a x * b x = (P.mass x - Q.mass x) * (K x).mass y := by
        intro x
        dsimp only [a, b]
        by_cases hqx : Q.mass x = 0
        · have hpx : P.mass x = 0 := hac x hqx
          simp [hqx, hpx]
        · have hqx_pos : 0 < Q.mass x := lt_of_le_of_ne (Q.nonneg x) (Ne.symm hqx)
          have hsq_ne : Real.sqrt (Q.mass x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hqx_pos)
          rw [ite_eq_right hqx, Real.sqrt_mul (Q.nonneg x)]
          calc
            (P.mass x - Q.mass x) / Real.sqrt (Q.mass x) * Real.sqrt ((K x).mass y) *
                (Real.sqrt (Q.mass x) * Real.sqrt ((K x).mass y))
                = (P.mass x - Q.mass x) *
                    (Real.sqrt (Q.mass x) / Real.sqrt (Q.mass x)) *
                    Real.sqrt ((K x).mass y) ^ 2 := by ring
            _ = (P.mass x - Q.mass x) * (K x).mass y := by
                  rw [div_self hsq_ne, mul_one, Real.sq_sqrt ((K x).nonneg y)]
      have hsum_ab : (∑ x, a x * b x) =
          (pushforward P K).mass y - (pushforward Q K).mass y := by
        simp_rw [hab]
        change (∑ x, (P.mass x - Q.mass x) * (K x).mass y) =
            ∑ x, P.mass x * (K x).mass y - ∑ x, Q.mass x * (K x).mass y
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro x _
        ring
      have ha2 : ∀ x, a x ^ 2 = ((P.mass x - Q.mass x) ^ 2 / Q.mass x) * (K x).mass y := by
        intro x
        dsimp only [a]
        by_cases hqx : Q.mass x = 0
        · simp [hqx]
        · rw [ite_eq_right hqx, mul_pow, div_pow, Real.sq_sqrt (Q.nonneg x),
            Real.sq_sqrt ((K x).nonneg y)]
      have hb2 : (∑ x, b x ^ 2) = (pushforward Q K).mass y := by
        apply Finset.sum_congr rfl
        intro x _
        exact Real.sq_sqrt (mul_nonneg (Q.nonneg x) ((K x).nonneg y))
      rw [hsum_ab, hb2] at hcs
      simp_rw [ha2] at hcs
      exact (div_le_iff₀ hqy_pos).mpr hcs
  calc
    chiSqDivergence (pushforward P K) (pushforward Q K)
        ≤ ∑ y, ∑ x, ((P.mass x - Q.mass x) ^ 2 / Q.mass x) * (K x).mass y :=
          Finset.sum_le_sum fun y _ => hy y
    _ = ∑ x, ∑ y, ((P.mass x - Q.mass x) ^ 2 / Q.mass x) * (K x).mass y := Finset.sum_comm
    _ = ∑ x, ((P.mass x - Q.mass x) ^ 2 / Q.mass x) * ∑ y, (K x).mass y := by
          apply Finset.sum_congr rfl
          intro x _
          rw [← Finset.mul_sum]
    _ = chiSqDivergence P Q := by
          unfold chiSqDivergence
          apply Finset.sum_congr rfl
          intro x _
          rw [(K x).total, mul_one]

theorem refines_tv_le {M X Y : Type*} [Fintype X] [Fintype Y]
    {Φ₁ : ObsChannel M X} {Φ₂ : ObsChannel M Y}
    (h : Refines Φ₁ Φ₂) (m₁ m₂ : M) :
    totalVariation (Φ₂.law m₁) (Φ₂.law m₂) ≤ totalVariation (Φ₁.law m₁) (Φ₁.law m₂) := by
  obtain ⟨K, hK⟩ := h
  rw [← hK m₁, ← hK m₂]
  exact tv_pushforward_le (Φ₁.law m₁) (Φ₁.law m₂) K

theorem refines_hellingerAffinity_le {M X Y : Type*} [Fintype X] [Fintype Y]
    {Φ₁ : ObsChannel M X} {Φ₂ : ObsChannel M Y}
    (h : Refines Φ₁ Φ₂) (m₁ m₂ : M) :
    hellingerAffinity (Φ₁.law m₁) (Φ₁.law m₂) ≤
      hellingerAffinity (Φ₂.law m₁) (Φ₂.law m₂) := by
  obtain ⟨K, hK⟩ := h
  rw [← hK m₁, ← hK m₂]
  exact hellingerAffinity_le_pushforward (Φ₁.law m₁) (Φ₁.law m₂) K

theorem refines_squaredHellinger_le {M X Y : Type*} [Fintype X] [Fintype Y]
    {Φ₁ : ObsChannel M X} {Φ₂ : ObsChannel M Y}
    (h : Refines Φ₁ Φ₂) (m₁ m₂ : M) :
    squaredHellinger (Φ₂.law m₁) (Φ₂.law m₂) ≤
      squaredHellinger (Φ₁.law m₁) (Φ₁.law m₂) := by
  obtain ⟨K, hK⟩ := h
  rw [← hK m₁, ← hK m₂]
  exact squaredHellinger_pushforward_le (Φ₁.law m₁) (Φ₁.law m₂) K

theorem refines_chiSq_le {M X Y : Type*} [Fintype X] [Fintype Y]
    {Φ₁ : ObsChannel M X} {Φ₂ : ObsChannel M Y}
    (h : Refines Φ₁ Φ₂) (m₁ m₂ : M)
    (hac : ∀ x, (Φ₁.law m₂).mass x = 0 → (Φ₁.law m₁).mass x = 0) :
    chiSqDivergence (Φ₂.law m₁) (Φ₂.law m₂) ≤
      chiSqDivergence (Φ₁.law m₁) (Φ₁.law m₂) := by
  obtain ⟨K, hK⟩ := h
  rw [← hK m₁, ← hK m₂]
  exact chiSq_pushforward_le (Φ₁.law m₁) (Φ₁.law m₂) K hac

theorem refines_iid_tv_le {M X Y : Type*} [Fintype X] [Fintype Y]
    {Φ₁ : ObsChannel M X} {Φ₂ : ObsChannel M Y}
    (h : Refines Φ₁ Φ₂) (m₁ m₂ : M) (N : ℕ) :
    totalVariation (DependentPairedTest.iid (Φ₂.law m₁) N)
        (DependentPairedTest.iid (Φ₂.law m₂) N) ≤
      totalVariation (DependentPairedTest.iid (Φ₁.law m₁) N)
        (DependentPairedTest.iid (Φ₁.law m₂) N) := by
  obtain ⟨K, hK⟩ := h
  rw [← hK m₁, ← hK m₂, ← pushforward_iid, ← pushforward_iid]
  exact tv_pushforward_le (DependentPairedTest.iid (Φ₁.law m₁) N)
    (DependentPairedTest.iid (Φ₁.law m₂) N) (iidKernel K N)

theorem hellingerAffinity_iid {X : Type*} [Fintype X] (P Q : Law X) (N : ℕ) :
    hellingerAffinity (DependentPairedTest.iid P N) (DependentPairedTest.iid Q N) =
      (hellingerAffinity P Q) ^ N := by
  have hsum : (hellingerAffinity P Q) ^ N =
      ∑ v : Fin N → X, ∏ i, Real.sqrt (P.mass (v i) * Q.mass (v i)) := by
    change (∑ x, Real.sqrt (P.mass x * Q.mass x)) ^ N = _
    rw [Finset.sum_pow' (Finset.univ : Finset X)
      (fun x => Real.sqrt (P.mass x * Q.mass x)) N, Fintype.piFinset_univ]
  rw [hsum]
  change (∑ v : Fin N → X,
      Real.sqrt ((DependentPairedTest.iid P N).mass v *
        (DependentPairedTest.iid Q N).mass v)) =
      ∑ v : Fin N → X, ∏ i, Real.sqrt (P.mass (v i) * Q.mass (v i))
  apply Finset.sum_congr rfl
  intro v _
  change Real.sqrt ((∏ i, P.mass (v i)) * (∏ i, Q.mass (v i))) =
      ∏ i, Real.sqrt (P.mass (v i) * Q.mass (v i))
  rw [← Finset.prod_mul_distrib]
  exact Real.sqrt_prod _ fun i _ => mul_nonneg (P.nonneg (v i)) (Q.nonneg (v i))

theorem tv_le_sqrt_one_sub_affinity_sq {X : Type*} [Fintype X] (P Q : Law X) :
    totalVariation P Q ≤ Real.sqrt (1 - (hellingerAffinity P Q) ^ 2) := by
  let f : X → ℝ := fun x => |Real.sqrt (P.mass x) - Real.sqrt (Q.mass x)|
  let g : X → ℝ := fun x => Real.sqrt (P.mass x) + Real.sqrt (Q.mass x)
  have hgnn : ∀ x, 0 ≤ g x := fun x =>
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hfg : ∀ x, f x * g x = |P.mass x - Q.mass x| := by
    intro x
    have h1 : Real.sqrt (P.mass x) ^ 2 = P.mass x := Real.sq_sqrt (P.nonneg x)
    have h2 : Real.sqrt (Q.mass x) ^ 2 = Q.mass x := Real.sq_sqrt (Q.nonneg x)
    have hdiff : (Real.sqrt (P.mass x) - Real.sqrt (Q.mass x)) *
        (Real.sqrt (P.mass x) + Real.sqrt (Q.mass x)) = P.mass x - Q.mass x := by
      nlinarith [h1, h2]
    dsimp only [f, g]
    rw [← hdiff, abs_mul, abs_of_nonneg (hgnn x)]
  have hcs : (∑ x, f x * g x) ^ 2 ≤ (∑ x, f x ^ 2) * ∑ x, g x ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hf2 : ∀ x, f x ^ 2 =
      P.mass x - 2 * Real.sqrt (P.mass x * Q.mass x) + Q.mass x := by
    intro x
    have h1 : Real.sqrt (P.mass x) ^ 2 = P.mass x := Real.sq_sqrt (P.nonneg x)
    have h2 : Real.sqrt (Q.mass x) ^ 2 = Q.mass x := Real.sq_sqrt (Q.nonneg x)
    have h3 : Real.sqrt (P.mass x * Q.mass x) =
        Real.sqrt (P.mass x) * Real.sqrt (Q.mass x) :=
      Real.sqrt_mul (P.nonneg x) (Q.mass x)
    dsimp only [f]
    rw [sq_abs]
    nlinarith [h1, h2, h3]
  have hg2 : ∀ x, g x ^ 2 =
      P.mass x + 2 * Real.sqrt (P.mass x * Q.mass x) + Q.mass x := by
    intro x
    have h1 : Real.sqrt (P.mass x) ^ 2 = P.mass x := Real.sq_sqrt (P.nonneg x)
    have h2 : Real.sqrt (Q.mass x) ^ 2 = Q.mass x := Real.sq_sqrt (Q.nonneg x)
    have h3 : Real.sqrt (P.mass x * Q.mass x) =
        Real.sqrt (P.mass x) * Real.sqrt (Q.mass x) :=
      Real.sqrt_mul (P.nonneg x) (Q.mass x)
    dsimp only [g]
    nlinarith [h1, h2, h3]
  have hsumf2 : (∑ x, f x ^ 2) = 2 - 2 * hellingerAffinity P Q := by
    simp_rw [hf2]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, P.total, Q.total]
    unfold hellingerAffinity
    ring
  have hsumg2 : (∑ x, g x ^ 2) = 2 + 2 * hellingerAffinity P Q := by
    simp_rw [hg2]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, P.total, Q.total]
    unfold hellingerAffinity
    ring
  have hsumfg : (∑ x, f x * g x) = 2 * totalVariation P Q := by
    simp_rw [hfg]
    unfold totalVariation
    ring
  rw [hsumfg, hsumf2, hsumg2] at hcs
  have htv2 : totalVariation P Q ^ 2 ≤ 1 - (hellingerAffinity P Q) ^ 2 := by nlinarith [hcs]
  calc
    totalVariation P Q = Real.sqrt (totalVariation P Q ^ 2) :=
      (Real.sqrt_sq (totalVariation_nonneg P Q)).symm
    _ ≤ Real.sqrt (1 - (hellingerAffinity P Q) ^ 2) := Real.sqrt_le_sqrt htv2

end Rhone.Statistics.ObservationChannel
