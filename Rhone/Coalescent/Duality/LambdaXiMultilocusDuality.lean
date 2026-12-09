/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Duality.LambdaXiGenuineRecombinationDuality

/-!
# Multilocus Λ-ARG and Ξ-ARG recombination duality

Source: birkner_blath_eldon2013, sec. 2; jenkins_song2012, sec. 2. -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.LambdaXiMultilocus

open Finset MvPolynomial MeasureTheory Matrix Rhone.MarkovChain Rhone.Diffusion Rhone.Coalescent
open scoped ENNReal

abbrev Hap (L : ℕ) := Fin L → Bool

abbrev LocusMask (L : ℕ) := Fin L → Bool

def isSimplexMulti {L : ℕ} (x : Hap L → ℝ) : Prop :=
  (∀ h : Hap L, 0 ≤ x h) ∧ ∑ h : Hap L, x h = 1

abbrev SimplexMulti (L : ℕ) := { x : Hap L → ℝ // isSimplexMulti x }

def hapBasisMulti {L : ℕ} (h : Hap L) : Hap L → ℝ :=
  fun g => if g = h then 1 else 0

def prefixMarg {L : ℕ} (x : Hap L → ℝ) (k : Fin (L - 1)) (h : Hap L) : ℝ :=
  ∑ g : Hap L, if (∀ i : Fin L, i.val ≤ k.val → g i = h i) then x g else 0

def suffixMarg {L : ℕ} (x : Hap L → ℝ) (k : Fin (L - 1)) (h : Hap L) : ℝ :=
  ∑ g : Hap L, if (∀ i : Fin L, k.val < i.val → g i = h i) then x g else 0

structure LineageMulti (L : ℕ) where
  mask : LocusMask L
  locusFn : Fin L → Bool → ℝ

def LineageMulti.eval {L : ℕ} (ℓ : LineageMulti L) (h : Hap L) : ℝ :=
  ∏ i : Fin L, if ℓ.mask i then ℓ.locusFn i (h i) else 1

def LineageMulti.leftSplit {L : ℕ} (k : Fin (L - 1)) (ℓ : LineageMulti L) : LineageMulti L :=
  ⟨fun i => ℓ.mask i && decide (i.val ≤ k.val), ℓ.locusFn⟩

def LineageMulti.rightSplit {L : ℕ} (k : Fin (L - 1)) (ℓ : LineageMulti L) : LineageMulti L :=
  ⟨fun i => ℓ.mask i && decide (k.val < i.val), ℓ.locusFn⟩

def LineageMulti.mul {L : ℕ} (ℓ₁ ℓ₂ : LineageMulti L) : LineageMulti L :=
  ⟨fun i => ℓ₁.mask i || ℓ₂.mask i,
   fun i b => (if ℓ₁.mask i then ℓ₁.locusFn i b else 1) *
              (if ℓ₂.mask i then ℓ₂.locusFn i b else 1)⟩

theorem LineageMulti.eval_mul {L : ℕ} (ℓ₁ ℓ₂ : LineageMulti L) (h : Hap L) :
    (ℓ₁.mul ℓ₂).eval h = ℓ₁.eval h * ℓ₂.eval h := by
  unfold LineageMulti.eval LineageMulti.mul
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  dsimp only
  by_cases h1 : ℓ₁.mask i = true <;> by_cases h2 : ℓ₂.mask i = true <;> simp [h1, h2]

def linEvalMulti {L : ℕ} (x : Hap L → ℝ) (φ : Hap L → ℝ) : ℝ :=
  ∑ h : Hap L, x h * φ h

def hapLinPolyMulti {L : ℕ} (φ : Hap L → ℝ) : MvPolynomial (Hap L) ℝ :=
  ∑ h : Hap L, C (φ h) * X h

def prodLinPolyMulti {L n : ℕ} (φ : Fin n → Hap L → ℝ) : MvPolynomial (Hap L) ℝ :=
  ∏ k : Fin n, hapLinPolyMulti (φ k)

def momentHMulti {L n : ℕ} (x : Hap L → ℝ) (φ : Fin n → Hap L → ℝ) : ℝ :=
  ∏ k : Fin n, linEvalMulti x (φ k)

def configPolyMulti {L n : ℕ} (η : Fin n → LineageMulti L) : MvPolynomial (Hap L) ℝ :=
  prodLinPolyMulti (fun k => (η k).eval)

def configHMulti {L n : ℕ} (x : Hap L → ℝ) (η : Fin n → LineageMulti L) : ℝ :=
  momentHMulti x (fun k => (η k).eval)

def mergedHMulti {L n : ℕ} (x : Hap L → ℝ) (φ : Fin n → Hap L → ℝ) (S : Finset (Fin n)) : ℝ :=
  linEvalMulti x (fun h => ∏ k ∈ S, φ k h) * ∏ k ∈ univ \ S, linEvalMulti x (φ k)

def xiMergedHMulti {L n r : ℕ} (x : Hap L → ℝ) (φ : Fin n → Hap L → ℝ)
    (a : Fin n → Option (Fin r)) : ℝ :=
  (∏ k ∈ dustOf a, linEvalMulti x (φ k)) *
    (∏ j : Fin r, linEvalMulti x (fun h => ∏ k ∈ recBlockOf a j, φ k h))

theorem eval_hapLinPolyMulti {L : ℕ} (x φ : Hap L → ℝ) :
    MvPolynomial.eval x (hapLinPolyMulti φ) = linEvalMulti x φ := by
  unfold hapLinPolyMulti linEvalMulti
  rw [map_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [map_mul, eval_C, eval_X, mul_comm]

theorem eval_prodLinPolyMulti {L n : ℕ} (x : Hap L → ℝ) (φ : Fin n → Hap L → ℝ) :
    MvPolynomial.eval x (prodLinPolyMulti φ) = momentHMulti x φ := by
  unfold prodLinPolyMulti momentHMulti
  rw [map_prod]
  exact prod_congr rfl fun k _ => eval_hapLinPolyMulti x (φ k)

theorem eval_configPolyMulti {L n : ℕ} (x : Hap L → ℝ) (η : Fin n → LineageMulti L) :
    MvPolynomial.eval x (configPolyMulti η) = configHMulti x η :=
  eval_prodLinPolyMulti x (fun k => (η k).eval)

private theorem pderiv_hapLinPolyMulti {L : ℕ} (φ : Hap L → ℝ) (h : Hap L) :
    pderiv h (hapLinPolyMulti φ) = C (φ h) := by
  unfold hapLinPolyMulti
  rw [map_sum, Finset.sum_eq_single h]
  · rw [pderiv_C_mul, pderiv_X_self, mul_one]
  · intro g _ hgh
    rw [pderiv_C_mul, pderiv_X, Pi.single_eq_of_ne hgh, mul_zero]
  · intro habs; exact absurd (mem_univ h) habs

private theorem pderiv_prodLinPolyMulti {L n : ℕ} (φ : Fin n → Hap L → ℝ) (h : Hap L) :
    pderiv h (prodLinPolyMulti φ) =
      ∑ k : Fin n, C (φ k h) * ∏ i ∈ univ.erase k, hapLinPolyMulti (φ i) := by
  unfold prodLinPolyMulti
  rw [derivation_prod]
  refine sum_congr rfl fun k _ => ?_
  rw [pderiv_hapLinPolyMulti]

private theorem pderiv_pderiv_prodLinPolyMulti {L n : ℕ} (φ : Fin n → Hap L → ℝ) (h h' : Hap L) :
    pderiv h (pderiv h' (prodLinPolyMulti φ)) =
      ∑ k : Fin n, ∑ l ∈ univ.erase k,
        C (φ k h' * φ l h) * ∏ i ∈ (univ.erase k).erase l, hapLinPolyMulti (φ i) := by
  rw [pderiv_prodLinPolyMulti, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [pderiv_C_mul, derivation_prod, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [pderiv_hapLinPolyMulti, map_mul]
  ring

private def spliceHap {L : ℕ} (k : Fin (L - 1)) (g₁ g₂ : Hap L) : Hap L :=
  fun i => if i.val ≤ k.val then g₁ i else g₂ i

private theorem eval_spliceHap {L : ℕ} (k : Fin (L - 1)) (ℓ : LineageMulti L) (g₁ g₂ : Hap L) :
    ℓ.eval (spliceHap k g₁ g₂) = (ℓ.leftSplit k).eval g₁ * (ℓ.rightSplit k).eval g₂ := by
  unfold LineageMulti.eval LineageMulti.leftSplit LineageMulti.rightSplit spliceHap
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i.val ≤ k.val
  · have hnot : ¬ k.val < i.val := by omega
    simp [hi, hnot]
  · have hlt : k.val < i.val := by omega
    simp [hi, hlt]

/-- Source: birkner_blath_eldon2013, sec. 2. -/
theorem sum_prefixMarg_mul_suffixMarg_mul_eval {L : ℕ} (x : Hap L → ℝ) (k : Fin (L - 1))
    (ℓ : LineageMulti L) :
    ∑ h : Hap L, prefixMarg x k h * suffixMarg x k h * ℓ.eval h =
      linEvalMulti x (ℓ.leftSplit k).eval * linEvalMulti x (ℓ.rightSplit k).eval := by
  unfold prefixMarg suffixMarg
  have hexp : ∀ h : Hap L,
      (∑ g₁ : Hap L, if (∀ i : Fin L, i.val ≤ k.val → g₁ i = h i) then x g₁ else 0) *
      (∑ g₂ : Hap L, if (∀ i : Fin L, k.val < i.val → g₂ i = h i) then x g₂ else 0) *
      ℓ.eval h =
      ∑ g₁ : Hap L, ∑ g₂ : Hap L,
        if h = spliceHap k g₁ g₂ then x g₁ * x g₂ * ℓ.eval h else 0 := by
    intro h
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun g₁ _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun g₂ _ => ?_
    have hiff : ((∀ i : Fin L, i.val ≤ k.val → g₁ i = h i) ∧
        (∀ i : Fin L, k.val < i.val → g₂ i = h i)) ↔ h = spliceHap k g₁ g₂ := by
      constructor
      · rintro ⟨h1, h2⟩
        funext i
        unfold spliceHap
        split_ifs with hi
        · exact (h1 i hi).symm
        · exact (h2 i (by omega)).symm
      · intro heq
        subst heq
        refine ⟨fun i hi => by simp [spliceHap, hi], fun i hi => by simp [spliceHap, by omega]⟩
    by_cases hp : ∀ i : Fin L, i.val ≤ k.val → g₁ i = h i <;>
      by_cases hs : ∀ i : Fin L, k.val < i.val → g₂ i = h i
    · have heq : h = spliceHap k g₁ g₂ := hiff.mp ⟨hp, hs⟩
      rw [ite_eq_left hp, ite_eq_left hs, ite_eq_left heq]
    · have hne : h ≠ spliceHap k g₁ g₂ := fun heq => hs (hiff.mpr heq).2
      rw [ite_eq_left hp, ite_eq_right hs, ite_eq_right hne, mul_zero, zero_mul]
    · have hne : h ≠ spliceHap k g₁ g₂ := fun heq => hp (hiff.mpr heq).1
      rw [ite_eq_right hp, ite_eq_right hne, zero_mul, zero_mul]
    · have hne : h ≠ spliceHap k g₁ g₂ := fun heq => hp (hiff.mpr heq).1
      rw [ite_eq_right hp, ite_eq_right hne, zero_mul, zero_mul]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∀ g₁ : Hap L,
      (∑ h : Hap L, ∑ g₂ : Hap L,
        if h = spliceHap k g₁ g₂ then x g₁ * x g₂ * ℓ.eval h else 0) =
      ∑ g₂ : Hap L, x g₁ * x g₂ * ℓ.eval (spliceHap k g₁ g₂) := by
    intro g₁
    rw [Finset.sum_comm]
    refine sum_congr rfl fun g₂ _ => ?_
    rw [Finset.sum_ite_eq']
    simp
  simp_rw [hswap, eval_spliceHap]
  unfold linEvalMulti
  rw [sum_mul]
  refine sum_congr rfl fun g₁ _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun g₂ _ => by ring

def kingmanMultiOp {L : ℕ} (F : MvPolynomial (Hap L) ℝ) (x : Hap L → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ h : Hap L, ∑ h' : Hap L,
    x h * ((if h = h' then (1 : ℝ) else 0) - x h') *
      MvPolynomial.eval x (pderiv h (pderiv h' F))

def lambdaJumpMultiState {L : ℕ} (x : Hap L → ℝ) (u : ℝ) (h : Hap L) : Hap L → ℝ :=
  fun g => (1 - u) * x g + u * hapBasisMulti h g

def lambdaJumpMultiIncrement {L : ℕ} (F : MvPolynomial (Hap L) ℝ) (x : Hap L → ℝ) (u : ℝ) : ℝ :=
  (∑ h : Hap L, x h * MvPolynomial.eval (lambdaJumpMultiState x u h) F) - MvPolynomial.eval x F

def lambdaJumpMultiIntegrand {L : ℕ} (F : MvPolynomial (Hap L) ℝ) (x : Hap L → ℝ) (u : ℝ) : ℝ :=
  lambdaJumpMultiIncrement F x u / u ^ 2

def recombMultiOp {L : ℕ} (ρ : Fin (L - 1) → ℝ) (F : MvPolynomial (Hap L) ℝ) (x : Hap L → ℝ) : ℝ :=
  ∑ k : Fin (L - 1), ρ k *
    ∑ h : Hap L, (prefixMarg x k h * suffixMarg x k h - x h) * MvPolynomial.eval x (pderiv h F)

def recombTermMulti {L : ℕ} (x : Hap L → ℝ) (k : Fin (L - 1)) (ℓ : LineageMulti L) : ℝ :=
  linEvalMulti x (ℓ.leftSplit k).eval * linEvalMulti x (ℓ.rightSplit k).eval -
    linEvalMulti x ℓ.eval

/-- Source: birkner_blath_eldon2013, sec. 2. -/
def forwardLambdaMultilocusARGGen {L : ℕ} (Λ : Measure ℝ) (ρ : Fin (L - 1) → ℝ)
    (F : MvPolynomial (Hap L) ℝ) (x : Hap L → ℝ) : ℝ :=
  (Λ {0}).toReal * kingmanMultiOp F x +
    (∫ u in Set.Ioc (0 : ℝ) 1, lambdaJumpMultiIntegrand F x u ∂Λ) +
    recombMultiOp ρ F x

/-- Source: birkner_blath_eldon2013, sec. 2. -/
def backwardLambdaMultilocusARGGen {L : ℕ} (Λ : Measure ℝ) (ρ : Fin (L - 1) → ℝ) {n : ℕ}
    (η : Fin n → LineageMulti L) (x : Hap L → ℝ) : ℝ :=
  (∑ S ∈ univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card),
    lambdaRate Λ n S.card * (mergedHMulti x (fun k => (η k).eval) S - configHMulti x η)) +
  (∑ k : Fin (L - 1), ∑ j : Fin n,
    ρ k * recombTermMulti x k (η j) * ∏ i ∈ univ.erase j, linEvalMulti x ((η i).eval))

def xiJumpMultiState {L r : ℕ} (x : Hap L → ℝ) (u : Fin r → ℝ) (h : Fin r → Hap L) : Hap L → ℝ :=
  fun g => (1 - ∑ j : Fin r, u j) * x g + ∑ j : Fin r, u j * hapBasisMulti (h j) g

def xiJumpMultiIncrement {L r : ℕ} (u : Fin r → ℝ) (F : MvPolynomial (Hap L) ℝ)
    (x : Hap L → ℝ) : ℝ :=
  (∑ h : Fin r → Hap L, (∏ j : Fin r, x (h j)) * MvPolynomial.eval (xiJumpMultiState x u h) F) -
    MvPolynomial.eval x F

def xiJumpMultiOp {L r : ℕ} (u : Fin r → ℝ) (F : MvPolynomial (Hap L) ℝ) (x : Hap L → ℝ) : ℝ :=
  xiJumpMultiIncrement u F x / collisionMass u

/-- Source: birkner_blath_eldon2013, sec. 2. -/
def forwardXiMultilocusARGGen {L r : ℕ} (Ξ : Measure (Fin r → ℝ)) (ρ : Fin (L - 1) → ℝ)
    (F : MvPolynomial (Hap L) ℝ) (x : Hap L → ℝ) : ℝ :=
  (Ξ {0}).toReal * kingmanMultiOp F x +
    (∫ u in PaintboxSimplexPos r, xiJumpMultiOp u F x ∂Ξ) +
    recombMultiOp ρ F x

/-- Source: birkner_blath_eldon2013, sec. 2. -/
def backwardXiMultilocusARGGen {L r : ℕ} (Ξ : Measure (Fin r → ℝ)) (ρ : Fin (L - 1) → ℝ) {n : ℕ}
    (η : Fin n → LineageMulti L) (x : Hap L → ℝ) : ℝ :=
  (Ξ {0}).toReal * (∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = 2),
    (mergedHMulti x (fun k => (η k).eval) S - configHMulti x η)) +
  (∑ a ∈ univ.filter (fun a : Fin n → Option (Fin r) => isMerging a),
    xiAssignRate Ξ a * (xiMergedHMulti x (fun k => (η k).eval) a - configHMulti x η)) +
  (∑ k : Fin (L - 1), ∑ j : Fin n,
    ρ k * recombTermMulti x k (η j) * ∏ i ∈ univ.erase j, linEvalMulti x ((η i).eval))

private theorem linEvalMulti_lambdaJumpMultiState {L : ℕ} (x φ : Hap L → ℝ) (u : ℝ) (h : Hap L) :
    linEvalMulti (lambdaJumpMultiState x u h) φ = (1 - u) * linEvalMulti x φ + u * φ h := by
  unfold linEvalMulti lambdaJumpMultiState hapBasisMulti
  have hsplit : ∀ g : Hap L,
      ((1 - u) * x g + u * (if g = h then 1 else 0)) * φ g =
        (1 - u) * (x g * φ g) + (if g = h then u * φ g else 0) := by
    intro g; split_ifs <;> ring
  simp_rw [hsplit, sum_add_distrib, ← mul_sum]
  simp

private theorem mergedHMulti_empty {L n : ℕ} {x : Hap L → ℝ} (hx : ∑ h, x h = 1)
    (φ : Fin n → Hap L → ℝ) :
    mergedHMulti x φ ∅ = momentHMulti x φ := by
  simp [mergedHMulti, linEvalMulti, momentHMulti, hx]

private theorem mergedHMulti_singleton {L n : ℕ} (x : Hap L → ℝ) (φ : Fin n → Hap L → ℝ)
    (j : Fin n) :
    mergedHMulti x φ {j} = momentHMulti x φ := by
  unfold mergedHMulti momentHMulti
  have h1 : (fun h => ∏ k ∈ ({j} : Finset (Fin n)), φ k h) = φ j := by ext h; simp
  rw [h1, sdiff_singleton_eq_erase]
  exact mul_prod_erase univ (fun k => linEvalMulti x (φ k)) (mem_univ j)

theorem lambdaJumpMultiIncrement_prodLinPolyMulti {L n : ℕ} (φ : Fin n → Hap L → ℝ)
    {x : Hap L → ℝ} (hx : ∑ h, x h = 1) (u : ℝ) :
    lambdaJumpMultiIncrement (prodLinPolyMulti φ) x u =
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card),
        u ^ S.card * (1 - u) ^ (n - S.card) * (mergedHMulti x φ S - momentHMulti x φ) := by
  unfold lambdaJumpMultiIncrement
  simp_rw [eval_prodLinPolyMulti]
  have hexp : ∀ h : Hap L,
      momentHMulti (lambdaJumpMultiState x u h) φ =
        ∑ S : Finset (Fin n),
          u ^ S.card * (1 - u) ^ (n - S.card) *
            ((∏ k ∈ S, φ k h) * ∏ k ∈ univ \ S, linEvalMulti x (φ k)) := by
    intro h
    unfold momentHMulti
    simp_rw [linEvalMulti_lambdaJumpMultiState, add_comm ((1 - u) * _)]
    rw [Fintype.prod_add]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const]
    have hcard : (univ \ S).card = n - S.card := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have hc : Sᶜ = univ \ S := by ext k; simp
    rw [hc, hcard]
    ring
  simp_rw [hexp, mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ S : Finset (Fin n),
      (∑ h : Hap L, x h * (u ^ S.card * (1 - u) ^ (n - S.card) *
        ((∏ k ∈ S, φ k h) * ∏ k ∈ univ \ S, linEvalMulti x (φ k)))) =
      u ^ S.card * (1 - u) ^ (n - S.card) * mergedHMulti x φ S := by
    intro S
    have hpull : ∀ h : Hap L,
        x h * (u ^ S.card * (1 - u) ^ (n - S.card) *
          ((∏ k ∈ S, φ k h) * ∏ k ∈ univ \ S, linEvalMulti x (φ k))) =
        (u ^ S.card * (1 - u) ^ (n - S.card) * ∏ k ∈ univ \ S, linEvalMulti x (φ k)) *
          (x h * ∏ k ∈ S, φ k h) := fun h => by ring
    simp_rw [hpull, ← mul_sum]
    unfold mergedHMulti linEvalMulti
    ring
  simp_rw [h1]
  have hbinom : (∑ S : Finset (Fin n), u ^ S.card * (1 - u) ^ (n - S.card)) = 1 := by
    have hprod : (∏ _k : Fin n, (u + (1 - u))) = 1 := by simp
    conv_rhs => rw [← hprod, Fintype.prod_add]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_const, prod_const]
    have hcard : Sᶜ.card = n - S.card := by rw [card_compl, Fintype.card_fin]
    rw [hcard]
  have hm : momentHMulti x φ =
      ∑ S : Finset (Fin n), u ^ S.card * (1 - u) ^ (n - S.card) * momentHMulti x φ := by
    rw [← sum_mul, hbinom, one_mul]
  conv_lhs => rw [hm, ← sum_sub_distrib]
  have hsub : ∀ S : Finset (Fin n),
      u ^ S.card * (1 - u) ^ (n - S.card) * mergedHMulti x φ S -
        u ^ S.card * (1 - u) ^ (n - S.card) * momentHMulti x φ =
      u ^ S.card * (1 - u) ^ (n - S.card) * (mergedHMulti x φ S - momentHMulti x φ) :=
    fun _ => by ring
  simp_rw [hsub]
  symm
  refine Finset.sum_subset (filter_subset _ _) fun S _ hnot => ?_
  have hlt : S.card < 2 := by
    simp only [mem_filter, mem_univ, true_and, not_le] at hnot
    exact hnot
  by_cases h0 : S.card = 0
  · rw [card_eq_zero.mp h0, mergedHMulti_empty hx, sub_self, mul_zero]
  · have h1' : S.card = 1 := by omega
    obtain ⟨j, rfl⟩ := card_eq_one.mp h1'
    rw [mergedHMulti_singleton, sub_self, mul_zero]

theorem lambdaJumpMultiIntegrand_prodLinPolyMulti {L n : ℕ} (φ : Fin n → Hap L → ℝ)
    {x : Hap L → ℝ} (hx : ∑ h, x h = 1) {u : ℝ} (hu : u ≠ 0) :
    lambdaJumpMultiIntegrand (prodLinPolyMulti φ) x u =
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card),
        u ^ (S.card - 2) * (1 - u) ^ (n - S.card) * (mergedHMulti x φ S - momentHMulti x φ) := by
  unfold lambdaJumpMultiIntegrand
  rw [lambdaJumpMultiIncrement_prodLinPolyMulti φ hx u, sum_div]
  refine sum_congr rfl fun S hS => ?_
  have h2 : 2 ≤ S.card := (mem_filter.mp hS).2
  have hpow : u ^ S.card = u ^ (S.card - 2) * u ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel h2]
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  rw [hpow]
  field_simp

private theorem kingmanMultiOp_prodLinPolyMulti_pairs {L n : ℕ} (φ : Fin n → Hap L → ℝ)
    (x : Hap L → ℝ) :
    kingmanMultiOp (prodLinPolyMulti φ) x =
      ∑ k : Fin n, ∑ l ∈ univ.filter (fun l : Fin n => k < l),
        (linEvalMulti x (fun h => φ k h * φ l h) - linEvalMulti x (φ k) * linEvalMulti x (φ l)) *
          ∏ i ∈ (univ.erase k).erase l, linEvalMulti x (φ i) := by
  unfold kingmanMultiOp
  have hev : ∀ h h' : Hap L,
      MvPolynomial.eval x (pderiv h (pderiv h' (prodLinPolyMulti φ))) =
        ∑ k : Fin n, ∑ l ∈ univ.erase k,
          (φ k h' * φ l h) * ∏ i ∈ (univ.erase k).erase l, linEvalMulti x (φ i) := by
    intro h h'
    rw [pderiv_pderiv_prodLinPolyMulti, map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [map_mul, eval_C, map_prod]
    congr 1
    exact prod_congr rfl fun i _ => eval_hapLinPolyMulti x (φ i)
  have hdist :
      (∑ h : Hap L, ∑ h' : Hap L,
        x h * ((if h = h' then (1 : ℝ) else 0) - x h') *
          MvPolynomial.eval x (pderiv h (pderiv h' (prodLinPolyMulti φ)))) =
      ∑ h : Hap L, ∑ h' : Hap L, ∑ k : Fin n, ∑ l ∈ univ.erase k,
        x h * ((if h = h' then (1 : ℝ) else 0) - x h') *
          ((φ k h' * φ l h) * ∏ i ∈ (univ.erase k).erase l, linEvalMulti x (φ i)) := by
    refine sum_congr rfl fun h _ => sum_congr rfl fun h' _ => ?_
    rw [hev h h', mul_sum]
    exact sum_congr rfl fun k _ => mul_sum _ _ _
  have hswap :
      (∑ h : Hap L, ∑ h' : Hap L, ∑ k : Fin n, ∑ l ∈ univ.erase k,
        x h * ((if h = h' then (1 : ℝ) else 0) - x h') *
          ((φ k h' * φ l h) * ∏ i ∈ (univ.erase k).erase l, linEvalMulti x (φ i))) =
      ∑ k : Fin n, ∑ l ∈ univ.erase k,
        (∑ h : Hap L, ∑ h' : Hap L,
          x h * ((if h = h' then (1 : ℝ) else 0) - x h') * (φ k h' * φ l h)) *
          ∏ i ∈ (univ.erase k).erase l, linEvalMulti x (φ i) := by
    trans ∑ h' : Hap L, ∑ k : Fin n, ∑ l ∈ univ.erase k, ∑ h : Hap L,
      x h * ((if h = h' then (1 : ℝ) else 0) - x h') *
        ((φ k h' * φ l h) * ∏ i ∈ (univ.erase k).erase l, linEvalMulti x (φ i))
    · rw [Finset.sum_comm]
      refine sum_congr rfl fun h' _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun k _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm, sum_mul]
      refine sum_congr rfl fun h _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun h' _ => by ring
  rw [hdist, hswap]
  have hpair : ∀ k l : Fin n,
      (∑ h : Hap L, ∑ h' : Hap L,
        x h * ((if h = h' then (1 : ℝ) else 0) - x h') * (φ k h' * φ l h)) =
      linEvalMulti x (fun h => φ k h * φ l h) - linEvalMulti x (φ k) * linEvalMulti x (φ l) := by
    intro k l
    have hsplit : ∀ h h' : Hap L,
        x h * ((if h = h' then (1 : ℝ) else 0) - x h') * (φ k h' * φ l h) =
          (if h = h' then x h * (φ k h * φ l h) else 0) - (x h' * φ k h') * (x h * φ l h) := by
      intro h h'
      by_cases hh : h = h'
      · subst hh; simp; ring
      · simp [hh]; ring
    simp_rw [hsplit, sum_sub_distrib]
    congr 1
    · unfold linEvalMulti
      refine sum_congr rfl fun h _ => ?_
      rw [Finset.sum_ite_eq]; simp
    · unfold linEvalMulti
      rw [mul_sum]
      refine sum_congr rfl fun h _ => ?_
      rw [sum_mul]
  simp_rw [hpair]
  let F (k l : Fin n) : ℝ :=
    (linEvalMulti x (fun h => φ k h * φ l h) - linEvalMulti x (φ k) * linEvalMulti x (φ l)) *
      ∏ i ∈ (univ.erase k).erase l, linEvalMulti x (φ i)
  have hFsym : ∀ k l : Fin n, F k l = F l k := fun k l => by
    unfold F
    rw [Finset.erase_right_comm]
    congr 1
    have hlin : linEvalMulti x (fun h => φ k h * φ l h) =
        linEvalMulti x (fun h => φ l h * φ k h) :=
      sum_congr rfl fun h _ => by ring
    rw [hlin, mul_comm (linEvalMulti x (φ k))]
  have hsym : ∑ k : Fin n, ∑ l ∈ univ.erase k, F k l =
      2 * ∑ k : Fin n, ∑ l ∈ univ.filter (fun l : Fin n => k < l), F k l := by
    have hsplit : ∀ k : Fin n,
        ∑ l ∈ univ.erase k, F k l =
          (∑ l ∈ univ.filter (fun l : Fin n => k < l), F k l) +
          (∑ l ∈ univ.filter (fun l : Fin n => l < k), F k l) := by
      intro k
      rw [← sum_union]
      · refine sum_congr ?_ fun _ _ => rfl
        ext l
        simp only [mem_erase, mem_univ, and_true, mem_union, mem_filter, true_and]
        rw [ne_comm]
        exact ne_iff_lt_or_gt
      · rw [disjoint_left]
        intro l h1 h2
        exact lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
    simp_rw [hsplit, sum_add_distrib]
    have h2 : (∑ k : Fin n, ∑ l ∈ univ.filter (fun l : Fin n => l < k), F k l) =
        ∑ k : Fin n, ∑ l ∈ univ.filter (fun l : Fin n => k < l), F k l := by
      simp_rw [sum_filter]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      split_ifs
      · exact hFsym l k
      · rfl
    rw [h2, two_mul]
  change (1 / 2 : ℝ) * ∑ k : Fin n, ∑ l ∈ univ.erase k, F k l =
    ∑ k : Fin n, ∑ l ∈ univ.filter (fun l : Fin n => k < l), F k l
  rw [hsym]
  ring

private theorem mergedHMulti_pair {L n : ℕ} (x : Hap L → ℝ) (φ : Fin n → Hap L → ℝ)
    {k l : Fin n} (hkl : k ≠ l) :
    mergedHMulti x φ {k, l} - momentHMulti x φ =
      (linEvalMulti x (fun h => φ k h * φ l h) - linEvalMulti x (φ k) * linEvalMulti x (φ l)) *
        ∏ i ∈ (univ.erase k).erase l, linEvalMulti x (φ i) := by
  have hsdiff : univ \ ({k, l} : Finset (Fin n)) = (univ.erase k).erase l := by
    ext i; simp [and_comm, ne_comm]
  have hprod : ∀ h : Hap L, (∏ i ∈ ({k, l} : Finset (Fin n)), φ i h) = φ k h * φ l h := fun h =>
    prod_pair hkl
  have hmom : momentHMulti x φ =
      (linEvalMulti x (φ k) * linEvalMulti x (φ l)) *
        ∏ i ∈ (univ.erase k).erase l, linEvalMulti x (φ i) := by
    unfold momentHMulti
    rw [← mul_prod_erase univ (fun i => linEvalMulti x (φ i)) (mem_univ k)]
    rw [← mul_prod_erase (univ.erase k) (fun i => linEvalMulti x (φ i))
      (mem_erase.mpr ⟨hkl.symm, mem_univ l⟩)]
    ring
  unfold mergedHMulti
  simp_rw [hprod]
  rw [hsdiff, hmom]
  ring

theorem kingmanMultiOp_prodLinPolyMulti {L n : ℕ} (φ : Fin n → Hap L → ℝ) (x : Hap L → ℝ) :
    kingmanMultiOp (prodLinPolyMulti φ) x =
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = 2),
        (mergedHMulti x φ S - momentHMulti x φ) := by
  rw [kingmanMultiOp_prodLinPolyMulti_pairs]
  have hsig :
      (∑ k : Fin n, ∑ l ∈ univ.filter (fun l : Fin n => k < l),
        (linEvalMulti x (fun h => φ k h * φ l h) - linEvalMulti x (φ k) * linEvalMulti x (φ l)) *
          ∏ i ∈ (univ.erase k).erase l, linEvalMulti x (φ i)) =
      ∑ p ∈ (univ : Finset (Fin n)).sigma (fun k => univ.filter (fun l : Fin n => k < l)),
        (linEvalMulti x (fun h => φ p.1 h * φ p.2 h) -
          linEvalMulti x (φ p.1) * linEvalMulti x (φ p.2)) *
          ∏ i ∈ (univ.erase p.1).erase p.2, linEvalMulti x (φ i) :=
    (Finset.sum_sigma (univ : Finset (Fin n)) (fun k => univ.filter (fun l : Fin n => k < l))
      (fun p => (linEvalMulti x (fun h => φ p.1 h * φ p.2 h) -
        linEvalMulti x (φ p.1) * linEvalMulti x (φ p.2)) *
        ∏ i ∈ (univ.erase p.1).erase p.2, linEvalMulti x (φ i))).symm
  rw [hsig]
  refine Finset.sum_nbij (fun p => ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp ⊢
    exact card_pair (ne_of_lt hp)
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
    simp only [mem_coe, mem_sigma, mem_univ, mem_filter, true_and] at hp₁ hp₂
    dsimp only at heq
    have h1 : a₁ ∈ ({a₂, b₂} : Finset (Fin n)) := heq ▸ mem_insert_self a₁ {b₁}
    have h2 : b₁ ∈ ({a₂, b₂} : Finset (Fin n)) :=
      heq ▸ mem_insert_of_mem (mem_singleton_self b₁)
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact absurd hp₁ (lt_irrefl _)
    · rfl
    · exact absurd (lt_trans hp₁ hp₂) (lt_irrefl _)
    · exact absurd hp₁ (lt_irrefl _)
  · intro S hS
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hS
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hS
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨⟨a, b⟩, by simp [hlt], rfl⟩
    · exact ⟨⟨b, a⟩, by simp [hgt], pair_comm b a⟩
  · intro p hp
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp
    exact (mergedHMulti_pair x φ (ne_of_lt hp)).symm

private theorem recomb_single_lineageMulti {L : ℕ} (x : Hap L → ℝ) (k : Fin (L - 1))
    (ℓ : LineageMulti L) :
    (∑ h : Hap L, (prefixMarg x k h * suffixMarg x k h - x h) * ℓ.eval h) =
      recombTermMulti x k ℓ := by
  have hsplit :
      (∑ h : Hap L, (prefixMarg x k h * suffixMarg x k h - x h) * ℓ.eval h) =
      (∑ h : Hap L, prefixMarg x k h * suffixMarg x k h * ℓ.eval h) -
        ∑ h : Hap L, x h * ℓ.eval h := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hsplit, sum_prefixMarg_mul_suffixMarg_mul_eval]
  rfl

theorem recombMultiOp_configPolyMulti {L n : ℕ} (ρ : Fin (L - 1) → ℝ)
    (η : Fin n → LineageMulti L) (x : Hap L → ℝ) :
    recombMultiOp ρ (configPolyMulti η) x =
      ∑ k : Fin (L - 1), ∑ j : Fin n,
        ρ k * recombTermMulti x k (η j) * ∏ i ∈ univ.erase j, linEvalMulti x ((η i).eval) := by
  unfold recombMultiOp configPolyMulti
  refine sum_congr rfl fun k _ => ?_
  have hev : ∀ h : Hap L,
      MvPolynomial.eval x (pderiv h (prodLinPolyMulti (fun j => (η j).eval))) =
        ∑ j : Fin n, (η j).eval h * ∏ i ∈ univ.erase j, linEvalMulti x ((η i).eval) := by
    intro h
    rw [pderiv_prodLinPolyMulti, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, eval_C, map_prod]
    congr 1
    exact prod_congr rfl fun i _ => eval_hapLinPolyMulti x ((η i).eval)
  have h1 :
      ρ k * (∑ h : Hap L, (prefixMarg x k h * suffixMarg x k h - x h) *
        MvPolynomial.eval x (pderiv h (prodLinPolyMulti (fun j => (η j).eval)))) =
      ρ k * ∑ j : Fin n, ∑ h : Hap L, (prefixMarg x k h * suffixMarg x k h - x h) *
        ((η j).eval h * ∏ i ∈ univ.erase j, linEvalMulti x ((η i).eval)) := by
    congr 1
    have h2 :
        (∑ h : Hap L, (prefixMarg x k h * suffixMarg x k h - x h) *
          MvPolynomial.eval x (pderiv h (prodLinPolyMulti (fun j => (η j).eval)))) =
        ∑ h : Hap L, ∑ j : Fin n, (prefixMarg x k h * suffixMarg x k h - x h) *
          ((η j).eval h * ∏ i ∈ univ.erase j, linEvalMulti x ((η i).eval)) :=
      sum_congr rfl fun h _ => by rw [hev h, mul_sum]
    rw [h2, Finset.sum_comm]
  rw [h1, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hpull :
      ρ k * (∑ h : Hap L, (prefixMarg x k h * suffixMarg x k h - x h) *
        ((η j).eval h * ∏ i ∈ univ.erase j, linEvalMulti x ((η i).eval))) =
      ρ k * (∑ h : Hap L, (prefixMarg x k h * suffixMarg x k h - x h) * (η j).eval h) *
        ∏ i ∈ univ.erase j, linEvalMulti x ((η i).eval) := by
    have h2 : ∀ h : Hap L,
        (prefixMarg x k h * suffixMarg x k h - x h) *
          ((η j).eval h * ∏ i ∈ univ.erase j, linEvalMulti x ((η i).eval)) =
        ((prefixMarg x k h * suffixMarg x k h - x h) * (η j).eval h) *
          ∏ i ∈ univ.erase j, linEvalMulti x ((η i).eval) := fun _ => by ring
    simp_rw [h2, ← sum_mul]
    ring
  rw [hpull, recomb_single_lineageMulti]

private theorem lambdaRate_eq_atom_add_Ioc_multi (Λ : Measure ℝ) [IsFiniteMeasure Λ]
    (n k : ℕ) (hk : 2 ≤ k) :
    lambdaRate Λ n k =
      (Λ {0}).toReal * (if k = 2 then (1 : ℝ) else 0) +
        ∫ u in Set.Ioc (0 : ℝ) 1, u ^ (k - 2) * (1 - u) ^ (n - k) ∂Λ := by
  unfold lambdaRate
  have hunion : Set.Icc (0 : ℝ) 1 = {0} ∪ Set.Ioc (0 : ℝ) 1 := by
    ext u
    simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · rintro ⟨h0, h1⟩
      rcases eq_or_lt_of_le h0 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, h1⟩
    · rintro (rfl | ⟨hlt, h1⟩)
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨hlt.le, h1⟩
  have hdisj : Disjoint ({0} : Set ℝ) (Set.Ioc (0 : ℝ) 1) := by
    rw [Set.disjoint_singleton_left]; simp
  have hint : IntegrableOn (fun u : ℝ => u ^ (k - 2) * (1 - u) ^ (n - k)) (Set.Icc 0 1) Λ :=
    integrableOn_lambdaIntegrand (measure_ne_top Λ _) (k - 2) (n - k)
  rw [hunion, setIntegral_union hdisj measurableSet_Ioc
    (hint.mono_set (by intro x hx; rw [hunion]; exact Or.inl hx))
    (hint.mono_set (by intro x hx; rw [hunion]; exact Or.inr hx))]
  congr 1
  rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul]
  congr 1
  by_cases h2 : k = 2
  · subst h2; simp
  · have hpos : k - 2 ≠ 0 := by omega
    simp [h2, zero_pow hpos]

/-- Source: birkner_blath_eldon2013, sec. 2. -/
theorem lambdaMultilocusARG_generator_duality {L : ℕ} (Λ : Measure ℝ) [IsFiniteMeasure Λ]
    (ρ : Fin (L - 1) → ℝ) {n : ℕ} (η : Fin n → LineageMulti L) {x : Hap L → ℝ}
    (hx : ∑ h, x h = 1) :
    forwardLambdaMultilocusARGGen Λ ρ (configPolyMulti η) x =
      backwardLambdaMultilocusARGGen Λ ρ η x := by
  unfold forwardLambdaMultilocusARGGen backwardLambdaMultilocusARGGen
  rw [recombMultiOp_configPolyMulti ρ η x]
  congr 1
  set φ : Fin n → Hap L → ℝ := fun k => (η k).eval
  have hcongr :
      ∫ u in Set.Ioc (0 : ℝ) 1, lambdaJumpMultiIntegrand (configPolyMulti η) x u ∂Λ =
      ∫ u in Set.Ioc (0 : ℝ) 1,
        ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card),
          u ^ (S.card - 2) * (1 - u) ^ (n - S.card) *
            (mergedHMulti x φ S - configHMulti x η) ∂Λ := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    exact lambdaJumpMultiIntegrand_prodLinPolyMulti φ hx (ne_of_gt hu.1)
  rw [hcongr]
  have hint_term : ∀ S ∈ univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card),
      IntegrableOn (fun u : ℝ =>
        u ^ (S.card - 2) * (1 - u) ^ (n - S.card) * (mergedHMulti x φ S - configHMulti x η))
        (Set.Ioc (0 : ℝ) 1) Λ := by
    intro S _
    have h0 := (integrableOn_lambdaIntegrand (Λ := Λ) (measure_ne_top Λ _) (S.card - 2)
      (n - S.card)).mono_set Set.Ioc_subset_Icc_self
    exact h0.mul_const _
  rw [integral_finsetSum _ hint_term]
  have hking : (Λ {0}).toReal * kingmanMultiOp (configPolyMulti η) x =
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card),
        (Λ {0}).toReal * (if S.card = 2 then (1 : ℝ) else 0) *
          (mergedHMulti x φ S - configHMulti x η) := by
    rw [configPolyMulti, kingmanMultiOp_prodLinPolyMulti, mul_sum]
    have hfilt :
        (∑ S ∈ univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card),
          (Λ {0}).toReal * (if S.card = 2 then (1 : ℝ) else 0) *
            (mergedHMulti x φ S - configHMulti x η)) =
        ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = 2),
          (Λ {0}).toReal * (mergedHMulti x φ S - configHMulti x η) := by
      symm
      refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
      · intro S hS
        simp only [mem_filter, mem_univ, true_and] at hS ⊢
        omega
      · intro S hS
        simp only [mem_sdiff, mem_filter, mem_univ, true_and] at hS
        simp [hS.2]
      · intro S hS
        simp only [mem_filter, mem_univ, true_and] at hS
        simp [hS]
    exact hfilt.symm
  rw [hking, ← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  have h2 : 2 ≤ S.card := (mem_filter.mp hS).2
  rw [integral_mul_const, lambdaRate_eq_atom_add_Ioc_multi Λ n S.card h2]
  ring

private theorem linEvalMulti_xiJumpMultiState {L r : ℕ} (x φ : Hap L → ℝ) (u : Fin r → ℝ)
    (h : Fin r → Hap L) :
    linEvalMulti (xiJumpMultiState x u h) φ =
      ∑ o : Option (Fin r),
        paintboxWeight u o * (match o with | none => linEvalMulti x φ | some j => φ (h j)) := by
  rw [Fintype.sum_option]
  simp only [paintboxWeight]
  unfold linEvalMulti xiJumpMultiState hapBasisMulti
  have h1 : ∀ g : Hap L,
      ((1 - ∑ j : Fin r, u j) * x g + ∑ j : Fin r, u j * (if g = h j then 1 else 0)) * φ g =
      (1 - ∑ j : Fin r, u j) * (x g * φ g) +
        ∑ j : Fin r, (if g = h j then u j * φ g else 0) := by
    intro g
    rw [add_mul, sum_mul]
    congr 1
    · ring
    · refine sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
  simp_rw [h1, sum_add_distrib, ← mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq']
  simp

private theorem prod_fibers_option_multi {n r : ℕ} (a : Fin n → Option (Fin r)) (f : Fin n → ℝ) :
    (∏ k : Fin n, f k) = (∏ k ∈ dustOf a, f k) * ∏ j : Fin r, ∏ k ∈ recBlockOf a j, f k := by
  have hpart : (∏ k : Fin n, f k) =
      ∏ o : Option (Fin r), ∏ k ∈ univ.filter (fun k => a k = o), f k := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := a) (t := univ) (fun _ _ => mem_univ _)]
  rw [hpart, Fintype.prod_option]
  rfl

private theorem xiMergedHMulti_of_not_isMerging {L n r : ℕ} {x : Hap L → ℝ} (hx : ∑ h, x h = 1)
    (φ : Fin n → Hap L → ℝ) {a : Fin n → Option (Fin r)} (hnot : ¬ isMerging a) :
    xiMergedHMulti x φ a = momentHMulti x φ := by
  unfold xiMergedHMulti momentHMulti
  rw [prod_fibers_option_multi a (fun k => linEvalMulti x (φ k))]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  have hle : (recBlockOf a j).card ≤ 1 := by
    by_contra hgt
    push Not at hgt
    exact hnot ⟨j, hgt⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · rw [card_eq_zero.mp h0]
    simp [linEvalMulti, hx]
  · obtain ⟨k, hk⟩ := card_eq_one.mp h1
    rw [hk]
    simp

theorem xiJumpMultiIncrement_prodLinPolyMulti {L n r : ℕ} (u : Fin r → ℝ) (φ : Fin n → Hap L → ℝ)
    {x : Hap L → ℝ} (hx : ∑ h, x h = 1) :
    xiJumpMultiIncrement u (prodLinPolyMulti φ) x =
      ∑ a ∈ univ.filter (fun a : Fin n → Option (Fin r) => isMerging a),
        (∏ k : Fin n, paintboxWeight u (a k)) * (xiMergedHMulti x φ a - momentHMulti x φ) := by
  unfold xiJumpMultiIncrement
  simp_rw [eval_prodLinPolyMulti]
  have hexp : ∀ h : Fin r → Hap L,
      momentHMulti (xiJumpMultiState x u h) φ =
        ∑ a : Fin n → Option (Fin r),
          (∏ k : Fin n, paintboxWeight u (a k)) *
            (∏ k : Fin n,
              match a k with | none => linEvalMulti x (φ k) | some j => φ k (h j)) := by
    intro h
    unfold momentHMulti
    simp_rw [linEvalMulti_xiJumpMultiState]
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [prod_mul_distrib]
  simp_rw [hexp, mul_sum]
  rw [Finset.sum_comm]
  have havg : ∀ a : Fin n → Option (Fin r),
      (∑ h : Fin r → Hap L, (∏ j : Fin r, x (h j)) *
        ((∏ k : Fin n, paintboxWeight u (a k)) *
          (∏ k : Fin n,
            match a k with | none => linEvalMulti x (φ k) | some j => φ k (h j)))) =
      (∏ k : Fin n, paintboxWeight u (a k)) * xiMergedHMulti x φ a := by
    intro a
    have hsplit : ∀ h : Fin r → Hap L,
        (∏ k : Fin n, match a k with | none => linEvalMulti x (φ k) | some j => φ k (h j)) =
          (∏ k ∈ dustOf a, linEvalMulti x (φ k)) *
            (∏ j : Fin r, ∏ k ∈ recBlockOf a j, φ k (h j)) := by
      intro h
      rw [prod_fibers_option_multi a]
      congr 1
      · refine prod_congr rfl fun k hk => ?_
        have hnone : a k = none := (mem_filter.mp hk).2
        simp [hnone]
      · refine prod_congr rfl fun j _ => prod_congr rfl fun k hk => ?_
        have hsome : a k = some j := (mem_filter.mp hk).2
        simp [hsome]
    simp_rw [hsplit]
    have hpull :
        (∑ h : Fin r → Hap L, (∏ j : Fin r, x (h j)) *
          ((∏ k : Fin n, paintboxWeight u (a k)) *
            ((∏ k ∈ dustOf a, linEvalMulti x (φ k)) *
              (∏ j : Fin r, ∏ k ∈ recBlockOf a j, φ k (h j))))) =
        (∏ k : Fin n, paintboxWeight u (a k)) * (∏ k ∈ dustOf a, linEvalMulti x (φ k)) *
          ∑ h : Fin r → Hap L, ∏ j : Fin r, (x (h j) * ∏ k ∈ recBlockOf a j, φ k (h j)) := by
      rw [mul_sum]
      refine sum_congr rfl fun h _ => ?_
      rw [prod_mul_distrib]
      ring
    have hps := Fintype.prod_sum
      (fun (j : Fin r) (g : Hap L) => x g * ∏ k ∈ recBlockOf a j, φ k g)
    rw [hpull, ← hps]
    unfold xiMergedHMulti linEvalMulti
    ring
  simp_rw [havg]
  have hsum1 : (1 : ℝ) = ∑ a : Fin n → Option (Fin r), ∏ k : Fin n, paintboxWeight u (a k) := by
    have hps := Fintype.prod_sum (fun (_k : Fin n) (o : Option (Fin r)) => paintboxWeight u o)
    rw [← hps]
    simp only [sum_paintboxWeight, prod_const_one]
  have hm : momentHMulti x φ =
      ∑ a : Fin n → Option (Fin r),
        (∏ k : Fin n, paintboxWeight u (a k)) * momentHMulti x φ := by
    rw [← sum_mul, ← hsum1, one_mul]
  conv_lhs => rw [hm, ← sum_sub_distrib]
  have hsub : ∀ a : Fin n → Option (Fin r),
      (∏ k : Fin n, paintboxWeight u (a k)) * xiMergedHMulti x φ a -
        (∏ k : Fin n, paintboxWeight u (a k)) * momentHMulti x φ =
      (∏ k : Fin n, paintboxWeight u (a k)) * (xiMergedHMulti x φ a - momentHMulti x φ) :=
    fun _ => by ring
  simp_rw [hsub]
  symm
  refine Finset.sum_subset (filter_subset _ _) fun a _ hnot => ?_
  simp only [mem_filter, mem_univ, true_and] at hnot
  rw [xiMergedHMulti_of_not_isMerging hx φ hnot, sub_self, mul_zero]

/-- Source: birkner_blath_eldon2013, sec. 2. -/
theorem xiMultilocusARG_generator_duality {L r : ℕ} (Ξ : Measure (Fin r → ℝ)) [IsFiniteMeasure Ξ]
    (ρ : Fin (L - 1) → ℝ) {n : ℕ} (η : Fin n → LineageMulti L) {x : Hap L → ℝ}
    (hx : ∑ h, x h = 1) :
    forwardXiMultilocusARGGen Ξ ρ (configPolyMulti η) x =
      backwardXiMultilocusARGGen Ξ ρ η x := by
  unfold forwardXiMultilocusARGGen backwardXiMultilocusARGGen
  rw [configPolyMulti, kingmanMultiOp_prodLinPolyMulti, ← configPolyMulti,
    recombMultiOp_configPolyMulti ρ η x]
  congr 1
  congr 1
  set φ : Fin n → Hap L → ℝ := fun k => (η k).eval
  have hcongr :
      ∫ u in PaintboxSimplexPos r, xiJumpMultiOp u (configPolyMulti η) x ∂Ξ =
      ∫ u in PaintboxSimplexPos r,
        ∑ a ∈ univ.filter (fun a : Fin n → Option (Fin r) => isMerging a),
          ((∏ k : Fin n, paintboxWeight u (a k)) / collisionMass u) *
            (xiMergedHMulti x φ a - configHMulti x η) ∂Ξ := by
    refine setIntegral_congr_fun (measurableSet_paintboxSimplexPos r) fun u _ => ?_
    unfold xiJumpMultiOp configPolyMulti configHMulti
    rw [xiJumpMultiIncrement_prodLinPolyMulti u φ hx, sum_div]
    refine sum_congr rfl fun a _ => ?_
    ring
  rw [hcongr, integral_finsetSum]
  · refine sum_congr rfl fun a _ => ?_
    rw [integral_mul_const]
    rfl
  · intro a ha
    exact (integrableOn_xiAssignIntegrand Ξ (mem_filter.mp ha).2).mul_const _

/-- Source: birkner_blath_eldon2013, sec. 2. -/
theorem xiAtomMultilocusARG_generator_duality {L r : ℕ} {u : Fin r → ℝ}
    (hu : u ∈ PaintboxSimplexPos r) (ρ : Fin (L - 1) → ℝ) {n : ℕ} (η : Fin n → LineageMulti L)
    {x : Hap L → ℝ} (hx : ∑ h, x h = 1) :
    xiJumpMultiOp u (configPolyMulti η) x + recombMultiOp ρ (configPolyMulti η) x =
      (∑ a ∈ univ.filter (fun a : Fin n → Option (Fin r) => isMerging a),
        ((∏ k : Fin n, paintboxWeight u (a k)) / collisionMass u) *
          (xiMergedHMulti x (fun k => (η k).eval) a - configHMulti x η)) +
      (∑ k : Fin (L - 1), ∑ j : Fin n,
        ρ k * recombTermMulti x k (η j) * ∏ i ∈ univ.erase j, linEvalMulti x ((η i).eval)) := by
  have hne : u ≠ 0 := by
    intro h0
    have hcm : collisionMass u = 0 := by simp [collisionMass, h0]
    linarith [hu.2.2]
  have h := xiMultilocusARG_generator_duality (Measure.dirac u) ρ η hx
  unfold forwardXiMultilocusARGGen backwardXiMultilocusARGGen at h
  have h0 : (Measure.dirac u {0}).toReal = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton 0)]
    simp [Set.indicator, hne]
  have hdirac :
      ∫ v in PaintboxSimplexPos r, xiJumpMultiOp v (configPolyMulti η) x ∂(Measure.dirac u) =
        xiJumpMultiOp u (configPolyMulti η) x := by
    classical
    rw [setIntegral_dirac, ite_eq_left hu]
  have hrate : ∀ a : Fin n → Option (Fin r),
      xiAssignRate (Measure.dirac u) a =
        (∏ k : Fin n, paintboxWeight u (a k)) / collisionMass u := by
    intro a
    unfold xiAssignRate
    classical
    rw [setIntegral_dirac, ite_eq_left hu]
  simp_rw [h0, zero_mul, zero_add, hdirac, hrate] at h
  exact h

abbrev ActiveMask (L : ℕ) := { m : LocusMask L // ∃ i : Fin L, m i = true }

structure MultiState (L N : ℕ) where
  counts : ActiveMask L → Fin (N + 1)
  locus_bound : ∀ i : Fin L, (∑ m : ActiveMask L, if m.1 i then (counts m).val else 0) ≤ N
  deriving DecidableEq

def multiStateEquiv (L N : ℕ) :
    MultiState L N ≃
      { c : ActiveMask L → Fin (N + 1) //
        ∀ i : Fin L, (∑ m : ActiveMask L, if m.1 i then (c m).val else 0) ≤ N } where
  toFun s := ⟨s.counts, s.locus_bound⟩
  invFun t := ⟨t.1, t.2⟩
  left_inv s := by cases s; rfl
  right_inv t := by rcases t with ⟨c, h⟩; rfl

instance (L N : ℕ) : Fintype (MultiState L N) :=
  Fintype.ofEquiv _ (multiStateEquiv L N).symm

def MultiState.total {L N : ℕ} (s : MultiState L N) : ℕ :=
  ∑ m : ActiveMask L, (s.counts m).val

def maskLineage {L : ℕ} (h0 : Hap L) (m : LocusMask L) : LineageMulti L :=
  ⟨m, fun i b => if b = h0 i then 1 else 0⟩

def slotEquiv {L N : ℕ} (s : MultiState L N) :
    (Σ m : ActiveMask L, Fin (s.counts m).val) ≃ Fin s.total :=
  (Fintype.equivFin (Σ m : ActiveMask L, Fin (s.counts m).val)).trans
    (finCongr (by simp [MultiState.total]))

def maskOfIdx {L N : ℕ} (s : MultiState L N) (k : Fin s.total) : ActiveMask L :=
  ((slotEquiv s).symm k).1

def idxOfMask {L N : ℕ} (s : MultiState L N) (m : ActiveMask L) : Finset (Fin s.total) :=
  univ.filter (fun k => maskOfIdx s k = m)

theorem card_idxOfMask {L N : ℕ} (s : MultiState L N) (m : ActiveMask L) :
    (idxOfMask s m).card = (s.counts m).val := by
  unfold idxOfMask
  conv_rhs => rw [← Fintype.card_fin (s.counts m).val, ← card_univ]
  symm
  refine Finset.card_bij (fun (j : Fin (s.counts m).val) _ => slotEquiv s ⟨m, j⟩) ?_ ?_ ?_
  · intro j _
    exact mem_filter.mpr ⟨mem_univ _, by simp [maskOfIdx]⟩
  · intro j₁ _ j₂ _ heq
    have h := (slotEquiv s).injective heq
    exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
  · intro k hk
    rcases h : (slotEquiv s).symm k with ⟨m', j'⟩
    have hm' : m' = m := by simpa [maskOfIdx, h] using (mem_filter.mp hk).2
    subst hm'
    exact ⟨j', mem_univ _, by rw [← h, Equiv.apply_symm_apply]⟩

def multiStateConfig {L N : ℕ} (h0 : Hap L) (s : MultiState L N) :
    Fin s.total → LineageMulti L :=
  fun k => maskLineage h0 (maskOfIdx s k).1

def multiStatePoly {L N : ℕ} (h0 : Hap L) (s : MultiState L N) : MvPolynomial (Hap L) ℝ :=
  configPolyMulti (multiStateConfig h0 s)

def multiStateH {L N : ℕ} (h0 : Hap L) (s : MultiState L N) (x : Hap L → ℝ) : ℝ :=
  ∏ m : ActiveMask L, (linEvalMulti x (maskLineage h0 m.1).eval) ^ (s.counts m).val

private theorem prod_multiStateConfig_subset {L N : ℕ} (h0 : Hap L) (s : MultiState L N)
    (T : Finset (Fin s.total)) (x : Hap L → ℝ) :
    (∏ k ∈ T, linEvalMulti x ((multiStateConfig h0 s k).eval)) =
      ∏ m : ActiveMask L,
        (linEvalMulti x (maskLineage h0 m.1).eval) ^
          (T.filter (fun k => maskOfIdx s k = m)).card := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := maskOfIdx s) (t := univ) (fun _ _ => mem_univ _)]
  refine prod_congr rfl fun m _ => ?_
  rw [← prod_const]
  refine prod_congr rfl fun k hk => ?_
  have hm : maskOfIdx s k = m := (mem_filter.mp hk).2
  simp [multiStateConfig, hm]

theorem eval_multiStatePoly {L N : ℕ} (h0 : Hap L) (s : MultiState L N) (x : Hap L → ℝ) :
    MvPolynomial.eval x (multiStatePoly h0 s) = multiStateH h0 s x := by
  unfold multiStatePoly multiStateH
  rw [eval_configPolyMulti]
  unfold configHMulti momentHMulti
  rw [prod_multiStateConfig_subset]
  refine prod_congr rfl fun m _ => ?_
  rw [show univ.filter (fun k => maskOfIdx s k = m) = idxOfMask s m from rfl, card_idxOfMask]

def blockMask {L N : ℕ} (s : MultiState L N) (B : Finset (Fin s.total)) : LocusMask L :=
  fun i => decide (∃ k ∈ B, (maskOfIdx s k).1 i = true)

private theorem blockMask_active {L N : ℕ} (s : MultiState L N) {B : Finset (Fin s.total)}
    (hB : B.Nonempty) : ∃ i : Fin L, blockMask s B i = true := by
  obtain ⟨k, hk⟩ := hB
  obtain ⟨i, hi⟩ := (maskOfIdx s k).2
  exact ⟨i, by simp only [blockMask, decide_eq_true_eq]; exact ⟨k, hk, hi⟩⟩

private theorem prod_eval_multiStateConfig_block {L N : ℕ} (h0 : Hap L) (s : MultiState L N)
    (B : Finset (Fin s.total)) (h : Hap L) :
    (∏ k ∈ B, (multiStateConfig h0 s k).eval h) = (maskLineage h0 (blockMask s B)).eval h := by
  unfold multiStateConfig maskLineage LineageMulti.eval
  dsimp only
  rw [Finset.prod_comm]
  refine prod_congr rfl fun i _ => ?_
  by_cases hex : ∃ k ∈ B, (maskOfIdx s k).1 i = true
  · have hbm : blockMask s B i = true := by simp [blockMask, hex]
    simp only [hbm, ite_true]
    by_cases hh : h i = h0 i
    · rw [ite_eq_left hh]
      refine prod_eq_one fun k _ => ?_
      split_ifs <;> simp
    · rw [ite_eq_right hh]
      obtain ⟨k₀, hk₀, hmask⟩ := hex
      refine Finset.prod_eq_zero hk₀ ?_
      simp [hmask]
  · have hbm : blockMask s B i = false := by simp [blockMask, hex]
    simp only [hbm, Bool.false_eq_true, ite_false]
    refine prod_eq_one fun k hk => ?_
    have hfalse : (maskOfIdx s k).1 i = false := by
      cases hval : (maskOfIdx s k).1 i
      · rfl
      · exact absurd ⟨k, hk, hval⟩ hex
    simp [hfalse]

private theorem hasLocus_card_eq {L N : ℕ} (s : MultiState L N) (i : Fin L) :
    (univ.filter (fun k : Fin s.total => (maskOfIdx s k).1 i = true)).card =
      ∑ m : ActiveMask L, if m.1 i then (s.counts m).val else 0 := by
  rw [Finset.card_eq_sum_ones,
    ← Finset.sum_fiberwise_of_maps_to (g := maskOfIdx s) (t := univ) (fun _ _ => mem_univ _)
      (f := fun _ => (1 : ℕ))]
  refine sum_congr rfl fun m _ => ?_
  by_cases hi : m.1 i = true
  · rw [ite_eq_left hi]
    have hfilt : (univ.filter (fun k : Fin s.total => (maskOfIdx s k).1 i = true)).filter
        (fun k => maskOfIdx s k = m) = idxOfMask s m := by
      ext k
      simp only [mem_filter, mem_univ, true_and, idxOfMask]
      exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hi, h⟩⟩
    rw [hfilt, sum_const, smul_eq_mul, mul_one, card_idxOfMask]
  · rw [ite_eq_right hi]
    have hfilt : (univ.filter (fun k : Fin s.total => (maskOfIdx s k).1 i = true)).filter
        (fun k => maskOfIdx s k = m) = ∅ := by
      ext k
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      rintro ⟨h1, rfl⟩
      exact hi h1
    rw [hfilt, sum_empty]

private theorem sum_filter_mask_card {L N : ℕ} (s : MultiState L N) (T : Finset (Fin s.total))
    (i : Fin L) :
    (∑ m : ActiveMask L, if m.1 i then (T.filter (fun k => maskOfIdx s k = m)).card else 0) =
      (T.filter (fun k => (maskOfIdx s k).1 i = true)).card := by
  have h1 : ∀ m : ActiveMask L,
      (if m.1 i then (T.filter (fun k => maskOfIdx s k = m)).card else 0) =
        ((T.filter (fun k => (maskOfIdx s k).1 i = true)).filter
          (fun k => maskOfIdx s k = m)).card := by
    intro m
    by_cases hi : m.1 i = true
    · rw [ite_eq_left hi]
      congr 1; ext k; simp only [mem_filter]
      exact ⟨fun ⟨hT, hm⟩ => ⟨⟨hT, hm ▸ hi⟩, hm⟩, fun ⟨⟨hT, _⟩, hm⟩ => ⟨hT, hm⟩⟩
    · rw [ite_eq_right hi]
      symm
      rw [card_eq_zero, filter_eq_empty_iff]
      intro k hk hm
      exact hi (hm ▸ (mem_filter.mp hk).2)
  simp_rw [h1]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := T.filter (fun k => (maskOfIdx s k).1 i = true))
    (t := (univ : Finset (ActiveMask L))) (g := maskOfIdx s) (fun _ _ => mem_univ _)
    (f := fun _ => (1 : ℕ))
  simpa only [sum_const, smul_eq_mul, mul_one] using hfib

def mergeMultiState {L N : ℕ} (s : MultiState L N) (S : Finset (Fin s.total)) :
    MultiState L N :=
  let raw (m : ActiveMask L) : ℕ :=
    ((univ \ S).filter (fun k => maskOfIdx s k = m)).card +
      if S.Nonempty ∧ blockMask s S = m.1 then 1 else 0
  have hbound : ∀ i : Fin L, (∑ m : ActiveMask L, if m.1 i then raw m else 0) ≤ N := by
    intro i
    have hsplit : (∑ m : ActiveMask L, if m.1 i then raw m else 0) =
        (∑ m : ActiveMask L,
          if m.1 i then ((univ \ S).filter (fun k => maskOfIdx s k = m)).card else 0) +
        (∑ m : ActiveMask L,
          if m.1 i then (if S.Nonempty ∧ blockMask s S = m.1 then 1 else 0) else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun m _ => ?_
      by_cases hi : m.1 i = true
      · simp [hi, raw]
      · simp [hi]
    rw [hsplit, sum_filter_mask_card]
    have hblock_le :
        (∑ m : ActiveMask L,
          if m.1 i then (if S.Nonempty ∧ blockMask s S = m.1 then 1 else 0) else 0) ≤
        (S.filter (fun k => (maskOfIdx s k).1 i = true)).card := by
      by_cases hbm : blockMask s S i = true
      · have hex : ∃ k ∈ S, (maskOfIdx s k).1 i = true := by simpa [blockMask] using hbm
        obtain ⟨k₀, hk₀, hki⟩ := hex
        have hS : S.Nonempty := ⟨k₀, hk₀⟩
        let mS : ActiveMask L := ⟨blockMask s S, blockMask_active s hS⟩
        have hsum1 :
            (∑ m : ActiveMask L,
              if m.1 i then (if S.Nonempty ∧ blockMask s S = m.1 then 1 else 0) else 0) = 1 := by
          rw [Finset.sum_eq_single mS]
          · simp [mS, hbm, hS]
          · intro m _ hne
            have hneq : blockMask s S ≠ m.1 := fun heq => hne (Subtype.ext heq.symm)
            simp [hneq]
          · intro habs; exact absurd (mem_univ mS) habs
        rw [hsum1]
        exact card_pos.mpr ⟨k₀, mem_filter.mpr ⟨hk₀, hki⟩⟩
      · have hsum0 :
            (∑ m : ActiveMask L,
              if m.1 i then (if S.Nonempty ∧ blockMask s S = m.1 then 1 else 0) else 0) = 0 := by
          refine sum_eq_zero fun m _ => ?_
          split_ifs with h1 h2
          · exact absurd (h2.2 ▸ h1) hbm
          · rfl
          · rfl
        rw [hsum0]
        exact Nat.zero_le _
    have htot :
        ((univ \ S).filter (fun k => (maskOfIdx s k).1 i = true)).card +
        (S.filter (fun k => (maskOfIdx s k).1 i = true)).card =
        (univ.filter (fun k : Fin s.total => (maskOfIdx s k).1 i = true)).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext k; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]; tauto
      · rw [disjoint_left]; intro k h1 h2
        exact (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
    have hle : (univ.filter (fun k : Fin s.total => (maskOfIdx s k).1 i = true)).card ≤ N := by
      rw [hasLocus_card_eq]; exact s.locus_bound i
    omega
  have hlt : ∀ m : ActiveMask L, raw m < N + 1 := by
    intro m
    obtain ⟨i, hi⟩ := m.2
    have hle1 : raw m ≤ ∑ m' : ActiveMask L, if m'.1 i then raw m' else 0 := by
      have hterm : raw m = if m.1 i then raw m else 0 := by simp [hi]
      rw [hterm]
      exact Finset.single_le_sum (f := fun m' : ActiveMask L => if m'.1 i then raw m' else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ m)
    exact Nat.lt_succ_of_le (hle1.trans (hbound i))
  ⟨fun m => ⟨raw m, hlt m⟩, hbound⟩

theorem mergedHMulti_multiStateConfig {L N : ℕ} (h0 : Hap L) (s : MultiState L N)
    (S : Finset (Fin s.total)) {x : Hap L → ℝ} (hx : ∑ h, x h = 1) :
    mergedHMulti x (fun k => (multiStateConfig h0 s k).eval) S =
      multiStateH h0 (mergeMultiState s S) x := by
  unfold mergedHMulti multiStateH mergeMultiState
  dsimp only
  rw [prod_multiStateConfig_subset]
  have hlin : linEvalMulti x (fun h => ∏ k ∈ S, (multiStateConfig h0 s k).eval h) =
      linEvalMulti x (maskLineage h0 (blockMask s S)).eval := by
    congr 1; funext h; exact prod_eval_multiStateConfig_block h0 s S h
  rw [hlin]
  by_cases hS : S.Nonempty
  · let mS : ActiveMask L := ⟨blockMask s S, blockMask_active s hS⟩
    have hprod :
        (∏ m : ActiveMask L,
          (linEvalMulti x (maskLineage h0 m.1).eval) ^
            (((univ \ S).filter (fun k => maskOfIdx s k = m)).card +
              if S.Nonempty ∧ blockMask s S = m.1 then 1 else 0)) =
        (∏ m : ActiveMask L,
          (linEvalMulti x (maskLineage h0 m.1).eval) ^
            ((univ \ S).filter (fun k => maskOfIdx s k = m)).card) *
        (∏ m : ActiveMask L,
          (linEvalMulti x (maskLineage h0 m.1).eval) ^
            (if S.Nonempty ∧ blockMask s S = m.1 then 1 else 0)) := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun m _ => pow_add _ _ _
    rw [hprod, mul_comm]
    congr 1
    symm
    rw [Finset.prod_eq_single mS]
    · simp [mS, hS]
    · intro m _ hne
      have hneq : blockMask s S ≠ m.1 := fun heq => hne (Subtype.ext heq.symm)
      simp [hneq]
    · intro habs; exact absurd (mem_univ mS) habs
  · have hSe : S = ∅ := not_nonempty_iff_eq_empty.mp hS
    have hbm : blockMask s S = fun _ => false := by funext i; simp [blockMask, hSe]
    have hval1 : linEvalMulti x (maskLineage h0 (blockMask s S)).eval = 1 := by
      simp [hbm, linEvalMulti, maskLineage, LineageMulti.eval, hx]
    rw [hval1, one_mul]
    refine prod_congr rfl fun m _ => ?_
    simp [hS]

def xiMergeMultiState {L N r : ℕ} (s : MultiState L N) (a : Fin s.total → Option (Fin r)) :
    MultiState L N :=
  let raw (m : ActiveMask L) : ℕ :=
    ((dustOf a).filter (fun k => maskOfIdx s k = m)).card +
      (univ.filter (fun j : Fin r => (recBlockOf a j).Nonempty ∧ blockMask s (recBlockOf a j) = m.1)).card
  have hbound : ∀ i : Fin L, (∑ m : ActiveMask L, if m.1 i then raw m else 0) ≤ N := by
    intro i
    have hsplit : (∑ m : ActiveMask L, if m.1 i then raw m else 0) =
        (∑ m : ActiveMask L,
          if m.1 i then ((dustOf a).filter (fun k => maskOfIdx s k = m)).card else 0) +
        (∑ m : ActiveMask L,
          if m.1 i then
            (univ.filter (fun j : Fin r =>
              (recBlockOf a j).Nonempty ∧ blockMask s (recBlockOf a j) = m.1)).card
          else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun m _ => ?_
      by_cases hi : m.1 i = true
      · simp [hi, raw]
      · simp [hi]
    rw [hsplit, sum_filter_mask_card]
    let activeJ : Finset (Fin r) :=
      univ.filter (fun j : Fin r => blockMask s (recBlockOf a j) i = true)
    have hblock_eq :
        (∑ m : ActiveMask L,
          if m.1 i then
            (univ.filter (fun j : Fin r =>
              (recBlockOf a j).Nonempty ∧ blockMask s (recBlockOf a j) = m.1)).card
          else 0) = activeJ.card := by
      have hterm : ∀ m : ActiveMask L,
          (if m.1 i then
            (univ.filter (fun j : Fin r =>
              (recBlockOf a j).Nonempty ∧ blockMask s (recBlockOf a j) = m.1)).card
          else 0) =
          (activeJ.filter (fun j => blockMask s (recBlockOf a j) = m.1)).card := by
        intro m
        by_cases hi : m.1 i = true
        · rw [ite_eq_left hi]
          congr 1; ext j
          simp only [mem_filter, mem_univ, true_and, activeJ]
          constructor
          · rintro ⟨_, hm⟩; exact ⟨hm.symm ▸ hi, hm⟩
          · rintro ⟨hbi, hm⟩
            have hex : ∃ k ∈ recBlockOf a j, (maskOfIdx s k).1 i = true := by
              simpa [blockMask] using hbi
            obtain ⟨k, hk, _⟩ := hex
            exact ⟨⟨k, hk⟩, hm⟩
        · rw [ite_eq_right hi]
          symm
          rw [card_eq_zero, filter_eq_empty_iff]
          intro j hj hm
          exact hi (hm ▸ (mem_filter.mp hj).2)
      simp_rw [hterm]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := activeJ)
        (t := (univ : Finset (ActiveMask L)))
        (g := fun j => if hj : (recBlockOf a j).Nonempty then
          ⟨blockMask s (recBlockOf a j), blockMask_active s hj⟩
        else ⟨fun _ => true, ⟨i, rfl⟩⟩)
        (fun _ _ => mem_univ _) (f := fun _ => (1 : ℕ))
      rw [sum_const, smul_eq_mul, mul_one] at hfib
      rw [← hfib]
      refine sum_congr rfl fun m _ => ?_
      rw [sum_const, smul_eq_mul, mul_one]
      congr 1; ext j
      simp only [mem_filter]
      constructor
      · rintro ⟨hj, hm⟩
        have hbi : blockMask s (recBlockOf a j) i = true := (mem_filter.mp hj).2
        have hne : (recBlockOf a j).Nonempty := by
          have hex : ∃ k ∈ recBlockOf a j, (maskOfIdx s k).1 i = true := by
            simpa [blockMask] using hbi
          obtain ⟨k, hk, _⟩ := hex
          exact ⟨k, hk⟩
        refine ⟨hj, ?_⟩
        rw [dite_eq_left hne]
        exact Subtype.ext hm
      · rintro ⟨hj, hm⟩
        have hbi : blockMask s (recBlockOf a j) i = true := (mem_filter.mp hj).2
        have hne : (recBlockOf a j).Nonempty := by
          have hex : ∃ k ∈ recBlockOf a j, (maskOfIdx s k).1 i = true := by
            simpa [blockMask] using hbi
          obtain ⟨k, hk, _⟩ := hex
          exact ⟨k, hk⟩
        rw [dite_eq_left hne] at hm
        exact ⟨hj, congrArg Subtype.val hm⟩
    rw [hblock_eq]
    let target : Finset (Fin s.total) :=
      (univ \ dustOf a).filter (fun k => (maskOfIdx s k).1 i = true)
    have hcard_le : activeJ.card ≤ target.card := by
      by_cases hneJ : activeJ.Nonempty
      · have hex : ∀ j ∈ activeJ, ∃ k ∈ target, a k = some j := by
          intro j hj
          have hbi : blockMask s (recBlockOf a j) i = true := (mem_filter.mp hj).2
          have h1 : ∃ k ∈ recBlockOf a j, (maskOfIdx s k).1 i = true := by
            simpa [blockMask] using hbi
          obtain ⟨k, hk, hki⟩ := h1
          have hak : a k = some j := (mem_filter.mp hk).2
          refine ⟨k, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ k, ?_⟩, hki⟩, hak⟩
          simp [dustOf, hak]
        obtain ⟨j₀, hj₀⟩ := hneJ
        obtain ⟨k₀, _, _⟩ := hex j₀ hj₀
        choose f hf using hex
        refine Finset.card_le_card_of_injOn
          (fun j => if hj : j ∈ activeJ then f j hj else k₀) ?_ ?_
        · intro j hj
          have hj' : j ∈ activeJ := Finset.mem_coe.mp hj
          dsimp only
          rw [dite_eq_left hj']
          exact Finset.mem_coe.mpr (hf j hj').1
        · intro j₁ hj₁ j₂ hj₂ heq
          have hj₁' : j₁ ∈ activeJ := Finset.mem_coe.mp hj₁
          have hj₂' : j₂ ∈ activeJ := Finset.mem_coe.mp hj₂
          dsimp only at heq
          rw [dite_eq_left hj₁', dite_eq_left hj₂'] at heq
          have h1 := (hf j₁ hj₁').2
          have h2 := (hf j₂ hj₂').2
          rw [heq] at h1
          exact Option.some.inj (h1.symm.trans h2)
      · rw [not_nonempty_iff_eq_empty.mp hneJ, card_empty]
        exact Nat.zero_le _
    have htot :
        ((dustOf a).filter (fun k => (maskOfIdx s k).1 i = true)).card + target.card =
        (univ.filter (fun k : Fin s.total => (maskOfIdx s k).1 i = true)).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext k; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and, target]
        tauto
      · rw [disjoint_left]; intro k h1 h2
        exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
    have hle : (univ.filter (fun k : Fin s.total => (maskOfIdx s k).1 i = true)).card ≤ N := by
      rw [hasLocus_card_eq]; exact s.locus_bound i
    omega
  have hlt : ∀ m : ActiveMask L, raw m < N + 1 := by
    intro m
    obtain ⟨i, hi⟩ := m.2
    have hle1 : raw m ≤ ∑ m' : ActiveMask L, if m'.1 i then raw m' else 0 := by
      have hterm : raw m = if m.1 i then raw m else 0 := by simp [hi]
      rw [hterm]
      exact Finset.single_le_sum (f := fun m' : ActiveMask L => if m'.1 i then raw m' else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ m)
    exact Nat.lt_succ_of_le (hle1.trans (hbound i))
  ⟨fun m => ⟨raw m, hlt m⟩, hbound⟩

theorem xiMergedHMulti_multiStateConfig {L N r : ℕ} (h0 : Hap L) (s : MultiState L N)
    (a : Fin s.total → Option (Fin r)) {x : Hap L → ℝ} (hx : ∑ h, x h = 1) :
    xiMergedHMulti x (fun k => (multiStateConfig h0 s k).eval) a =
      multiStateH h0 (xiMergeMultiState s a) x := by
  unfold xiMergedHMulti multiStateH xiMergeMultiState
  dsimp only
  rw [prod_multiStateConfig_subset]
  have hsplit :
      (∏ m : ActiveMask L,
        (linEvalMulti x (maskLineage h0 m.1).eval) ^
          (((dustOf a).filter (fun k => maskOfIdx s k = m)).card +
            (univ.filter (fun j : Fin r =>
              (recBlockOf a j).Nonempty ∧ blockMask s (recBlockOf a j) = m.1)).card)) =
      (∏ m : ActiveMask L,
        (linEvalMulti x (maskLineage h0 m.1).eval) ^
          ((dustOf a).filter (fun k => maskOfIdx s k = m)).card) *
      (∏ m : ActiveMask L,
        (linEvalMulti x (maskLineage h0 m.1).eval) ^
          (univ.filter (fun j : Fin r =>
            (recBlockOf a j).Nonempty ∧ blockMask s (recBlockOf a j) = m.1)).card) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun m _ => pow_add _ _ _
  rw [hsplit]
  congr 1
  let nonEmptyJ : Finset (Fin r) := univ.filter (fun j : Fin r => (recBlockOf a j).Nonempty)
  have hprod_ne :
      (∏ j : Fin r, linEvalMulti x (fun h => ∏ k ∈ recBlockOf a j, (multiStateConfig h0 s k).eval h)) =
      ∏ j ∈ nonEmptyJ, linEvalMulti x (maskLineage h0 (blockMask s (recBlockOf a j))).eval := by
    have hcongr : ∀ j : Fin r,
        linEvalMulti x (fun h => ∏ k ∈ recBlockOf a j, (multiStateConfig h0 s k).eval h) =
        linEvalMulti x (maskLineage h0 (blockMask s (recBlockOf a j))).eval := by
      intro j; congr 1; funext h; exact prod_eval_multiStateConfig_block h0 s (recBlockOf a j) h
    simp_rw [hcongr]
    symm
    refine Finset.prod_subset (filter_subset _ _) fun j _ hnot => ?_
    have hempty : recBlockOf a j = ∅ := by
      simp only [nonEmptyJ, mem_filter, mem_univ, true_and] at hnot
      exact not_nonempty_iff_eq_empty.mp hnot
    have hbm : blockMask s (recBlockOf a j) = fun _ => false := by
      funext i; simp [blockMask, hempty]
    simp [hbm, linEvalMulti, maskLineage, LineageMulti.eval, hx]
  rw [hprod_ne]
  by_cases hL : L = 0
  · subst hL
    have hempty : nonEmptyJ = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro j hj
      obtain ⟨k, _⟩ := (mem_filter.mp hj).2
      obtain ⟨i, _⟩ := (maskOfIdx s k).2
      exact Fin.elim0 i
    have hemptyM : (univ : Finset (ActiveMask 0)) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro m _
      obtain ⟨i, _⟩ := m.2
      exact Fin.elim0 i
    rw [hempty, hemptyM, prod_empty, prod_empty]
  · let defMask : ActiveMask L := ⟨fun _ => true, ⟨⟨0, by omega⟩, rfl⟩⟩
    rw [← Finset.prod_fiberwise_of_maps_to (s := nonEmptyJ) (t := (univ : Finset (ActiveMask L)))
      (g := fun j => if hj : (recBlockOf a j).Nonempty then
        ⟨blockMask s (recBlockOf a j), blockMask_active s hj⟩
      else defMask)
      (fun _ _ => mem_univ _)]
    refine prod_congr rfl fun m _ => ?_
    have hfilt :
        nonEmptyJ.filter (fun j =>
          (if hj : (recBlockOf a j).Nonempty then
            ⟨blockMask s (recBlockOf a j), blockMask_active s hj⟩
          else defMask) = m) =
        univ.filter (fun j : Fin r =>
          (recBlockOf a j).Nonempty ∧ blockMask s (recBlockOf a j) = m.1) := by
      ext j
      simp only [mem_filter, nonEmptyJ, mem_univ, true_and]
      constructor
      · rintro ⟨hne, heq⟩
        rw [dite_eq_left hne] at heq
        exact ⟨hne, congrArg Subtype.val heq⟩
      · rintro ⟨hne, heq⟩
        refine ⟨hne, ?_⟩
        rw [dite_eq_left hne]
        exact Subtype.ext heq
    rw [← prod_const]
    refine Finset.prod_congr hfilt fun j hj => ?_
    have hm : blockMask s (recBlockOf a j) = m.1 := (mem_filter.mp hj).2.2
    rw [hm]

def maskLeft {L : ℕ} (k : Fin (L - 1)) (m : LocusMask L) : LocusMask L :=
  fun i => m i && decide (i.val ≤ k.val)

def maskRight {L : ℕ} (k : Fin (L - 1)) (m : LocusMask L) : LocusMask L :=
  fun i => m i && decide (k.val < i.val)

def canSplitAt {L : ℕ} (k : Fin (L - 1)) (m : ActiveMask L) : Prop :=
  (∃ i : Fin L, maskLeft k m.1 i = true) ∧ (∃ i : Fin L, maskRight k m.1 i = true)

instance {L : ℕ} (k : Fin (L - 1)) (m : ActiveMask L) : Decidable (canSplitAt k m) :=
  instDecidableAnd

def splitMultiState {L N : ℕ} (s : MultiState L N) (m : ActiveMask L) (k : Fin (L - 1))
    (hm : 0 < (s.counts m).val) (hsplit : canSplitAt k m) : MultiState L N :=
  let mL : ActiveMask L := ⟨maskLeft k m.1, hsplit.1⟩
  let mR : ActiveMask L := ⟨maskRight k m.1, hsplit.2⟩
  let raw (m' : ActiveMask L) : ℕ :=
    ((s.counts m').val - if m' = m then 1 else 0) +
      (if m' = mL then 1 else 0) + (if m' = mR then 1 else 0)
  have hmL_ne : mL ≠ m := by
    intro heq
    obtain ⟨i, hi⟩ := hsplit.2
    have h1 : m.1 i = true ∧ k.val < i.val := by simpa [maskRight] using hi
    have h2 : mL.1 i = m.1 i := congrArg (fun a : ActiveMask L => a.1 i) heq
    have hnot : ¬ i.val ≤ k.val := by omega
    have h3 : mL.1 i = false := by simp [mL, maskLeft, hnot]
    rw [h3, h1.1] at h2
    exact Bool.false_ne_true h2
  have hmR_ne : mR ≠ m := by
    intro heq
    obtain ⟨i, hi⟩ := hsplit.1
    have h1 : m.1 i = true ∧ i.val ≤ k.val := by simpa [maskLeft] using hi
    have h2 : mR.1 i = m.1 i := congrArg (fun a : ActiveMask L => a.1 i) heq
    have hnot : ¬ k.val < i.val := by omega
    have h3 : mR.1 i = false := by simp [mR, maskRight, hnot]
    rw [h3, h1.1] at h2
    exact Bool.false_ne_true h2
  have hmLR_ne : mL ≠ mR := by
    intro heq
    obtain ⟨i, hi⟩ := hsplit.1
    have h1 : m.1 i = true ∧ i.val ≤ k.val := by simpa [maskLeft] using hi
    have h2 : mL.1 i = mR.1 i := congrArg (fun a : ActiveMask L => a.1 i) heq
    have hnot : ¬ k.val < i.val := by omega
    have h3 : mR.1 i = false := by simp [mR, maskRight, hnot]
    have h4 : mL.1 i = true := hi
    rw [h4, h3] at h2
    exact Bool.false_ne_true h2.symm
  have hsum_eq : ∀ i : Fin L,
      (∑ m' : ActiveMask L, if m'.1 i then raw m' else 0) =
        ∑ m' : ActiveMask L, if m'.1 i then (s.counts m').val else 0 := by
    intro i
    by_cases hmi : m.1 i = true
    · by_cases hi : i.val ≤ k.val
      · have hnot : ¬ k.val < i.val := by omega
        have hmLi : mL.1 i = true := by simp [mL, maskLeft, hmi, hi]
        have hmRi : mR.1 i = false := by simp [mR, maskRight, hnot]
        have hstep : ∀ m' : ActiveMask L,
            (if m'.1 i then raw m' else 0) + (if m' = m then 1 else 0) =
            (if m'.1 i then (s.counts m').val else 0) + (if m' = mL then 1 else 0) := by
          intro m'
          by_cases h1 : m' = m
          · subst h1; simp [raw, hmi, hmL_ne.symm, hmR_ne.symm]; omega
          · by_cases h2 : m' = mL
            · subst h2; simp [raw, hmLi, h1, hmLR_ne]
            · by_cases h3 : m' = mR
              · subst h3; simp [raw, hmRi, h1, h2]
              · simp [raw, h1, h2, h3]
        have hadd := congrArg (fun (f : ActiveMask L → ℕ) => ∑ m' : ActiveMask L, f m')
          (funext hstep)
        simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at hadd
        omega
      · have hlt : k.val < i.val := by omega
        have hmLi : mL.1 i = false := by simp [mL, maskLeft, hi]
        have hmRi : mR.1 i = true := by simp [mR, maskRight, hmi, hlt]
        have hstep : ∀ m' : ActiveMask L,
            (if m'.1 i then raw m' else 0) + (if m' = m then 1 else 0) =
            (if m'.1 i then (s.counts m').val else 0) + (if m' = mR then 1 else 0) := by
          intro m'
          by_cases h1 : m' = m
          · subst h1; simp [raw, hmi, hmL_ne.symm, hmR_ne.symm]; omega
          · by_cases h2 : m' = mL
            · subst h2; simp [raw, hmLi, h1, hmLR_ne]
            · by_cases h3 : m' = mR
              · subst h3; simp [raw, hmRi, h1, h2]
              · simp [raw, h1, h2, h3]
        have hadd := congrArg (fun (f : ActiveMask L → ℕ) => ∑ m' : ActiveMask L, f m')
          (funext hstep)
        simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at hadd
        omega
    · have hmLi : mL.1 i = false := by simp [mL, maskLeft, hmi]
      have hmRi : mR.1 i = false := by simp [mR, maskRight, hmi]
      refine sum_congr rfl fun m' _ => ?_
      by_cases h1 : m' = m
      · subst h1; simp [hmi]
      · by_cases h2 : m' = mL
        · subst h2; simp [hmLi]
        · by_cases h3 : m' = mR
          · subst h3; simp [hmRi]
          · simp [raw, h1, h2, h3]
  have hbound : ∀ i : Fin L, (∑ m' : ActiveMask L, if m'.1 i then raw m' else 0) ≤ N := by
    intro i; rw [hsum_eq i]; exact s.locus_bound i
  have hlt : ∀ m' : ActiveMask L, raw m' < N + 1 := by
    intro m'
    obtain ⟨i, hi⟩ := m'.2
    have hle1 : raw m' ≤ ∑ m'' : ActiveMask L, if m''.1 i then raw m'' else 0 := by
      have hterm : raw m' = if m'.1 i then raw m' else 0 := by simp [hi]
      rw [hterm]
      exact Finset.single_le_sum (f := fun m'' : ActiveMask L => if m''.1 i then raw m'' else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ m')
    exact Nat.lt_succ_of_le (hle1.trans (hbound i))
  ⟨fun m' => ⟨raw m', hlt m'⟩, hbound⟩

private theorem recombTermMulti_eq_zero_of_not_canSplitAt {L : ℕ} (h0 : Hap L)
    (k : Fin (L - 1)) (m : ActiveMask L) (hnot : ¬ canSplitAt k m)
    {x : Hap L → ℝ} (hx : ∑ h, x h = 1) :
    recombTermMulti x k (maskLineage h0 m.1) = 0 := by
  unfold recombTermMulti
  have hdisj : (∀ i : Fin L, maskLeft k m.1 i = false) ∨
      (∀ i : Fin L, maskRight k m.1 i = false) := by
    unfold canSplitAt at hnot
    by_cases hL : ∃ i : Fin L, maskLeft k m.1 i = true
    · right
      intro i
      cases h : maskRight k m.1 i
      · rfl
      · exact absurd ⟨hL, ⟨i, h⟩⟩ hnot
    · left
      intro i
      cases h : maskLeft k m.1 i
      · rfl
      · exact absurd ⟨i, h⟩ hL
  rcases hdisj with hL | hR
  · have hleft : ((maskLineage h0 m.1).leftSplit k).eval = fun _ => 1 := by
      funext h
      unfold LineageMulti.leftSplit maskLineage LineageMulti.eval
      refine prod_eq_one fun i _ => ?_
      have hi : (m.1 i && decide (i.val ≤ k.val)) = false := hL i
      simp [hi]
    have hright : ((maskLineage h0 m.1).rightSplit k).eval = (maskLineage h0 m.1).eval := by
      funext h
      unfold LineageMulti.rightSplit maskLineage LineageMulti.eval
      refine prod_congr rfl fun i _ => ?_
      have hi := hL i
      unfold maskLeft at hi
      by_cases hle : i.val ≤ k.val
      · simp [hle] at hi
        simp [hi]
      · have hgt : k.val < i.val := by omega
        simp [hgt]
    rw [hleft, hright]
    simp [linEvalMulti, hx]
  · have hright : ((maskLineage h0 m.1).rightSplit k).eval = fun _ => 1 := by
      funext h
      unfold LineageMulti.rightSplit maskLineage LineageMulti.eval
      refine prod_eq_one fun i _ => ?_
      have hi : (m.1 i && decide (k.val < i.val)) = false := hR i
      simp [hi]
    have hleft : ((maskLineage h0 m.1).leftSplit k).eval = (maskLineage h0 m.1).eval := by
      funext h
      unfold LineageMulti.leftSplit maskLineage LineageMulti.eval
      refine prod_congr rfl fun i _ => ?_
      have hi := hR i
      unfold maskRight at hi
      by_cases hgt : k.val < i.val
      · simp [hgt] at hi
        simp [hi]
      · have hle : i.val ≤ k.val := by omega
        simp [hle]
    rw [hleft, hright]
    simp [linEvalMulti, hx]

theorem recombMultiOp_multiStatePoly {L N : ℕ} (ρ : Fin (L - 1) → ℝ) (h0 : Hap L)
    (s : MultiState L N) {x : Hap L → ℝ} (hx : ∑ h, x h = 1) :
    recombMultiOp ρ (multiStatePoly h0 s) x =
      ∑ k : Fin (L - 1), ∑ m : ActiveMask L,
        if hm : 0 < (s.counts m).val ∧ canSplitAt k m then
          ((s.counts m).val : ℝ) * ρ k *
            (multiStateH h0 (splitMultiState s m k hm.1 hm.2) x - multiStateH h0 s x)
        else 0 := by
  unfold multiStatePoly
  rw [recombMultiOp_configPolyMulti ρ (multiStateConfig h0 s) x]
  refine sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := maskOfIdx s) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun m _ => ?_
  by_cases hm : 0 < (s.counts m).val ∧ canSplitAt k m
  · rw [dite_eq_left hm]
    obtain ⟨hpos, hsplit⟩ := hm
    have hterm : ∀ j ∈ univ.filter (fun j : Fin s.total => maskOfIdx s j = m),
        ρ k * recombTermMulti x k (multiStateConfig h0 s j) *
          ∏ i ∈ univ.erase j, linEvalMulti x ((multiStateConfig h0 s i).eval) =
        ρ k * (multiStateH h0 (splitMultiState s m k hpos hsplit) x - multiStateH h0 s x) := by
      intro j hj
      have hjm : maskOfIdx s j = m := (mem_filter.mp hj).2
      have hcfg : multiStateConfig h0 s j = maskLineage h0 m.1 := by
        simp [multiStateConfig, hjm]
      rw [hcfg, prod_multiStateConfig_subset]
      let mL : ActiveMask L := ⟨maskLeft k m.1, hsplit.1⟩
      let mR : ActiveMask L := ⟨maskRight k m.1, hsplit.2⟩
      have hcard : ∀ m' : ActiveMask L,
          ((univ.erase j).filter (fun i => maskOfIdx s i = m')).card =
            (s.counts m').val - if m' = m then 1 else 0 := by
        intro m'
        by_cases heq : m' = m
        · subst heq
          have hf : (univ.erase j).filter (fun i => maskOfIdx s i = m') =
              (idxOfMask s m').erase j := by
            ext i; simp only [mem_filter, mem_erase, mem_univ, and_true, idxOfMask]; tauto
          have hmem : j ∈ idxOfMask s m' := mem_filter.mpr ⟨mem_univ j, hjm⟩
          rw [hf, card_erase_of_mem hmem, card_idxOfMask]
          simp
        · have hf : (univ.erase j).filter (fun i => maskOfIdx s i = m') = idxOfMask s m' := by
            ext i; simp only [mem_filter, mem_erase, mem_univ, and_true, true_and, idxOfMask]
            exact ⟨fun h => h.2, fun h => ⟨fun hji => heq (h ▸ hji ▸ hjm), h⟩⟩
          rw [hf, card_idxOfMask]
          simp [heq]
      simp_rw [hcard]
      set base : ℝ :=
        ∏ m' : ActiveMask L,
          (linEvalMulti x (maskLineage h0 m'.1).eval) ^
            ((s.counts m').val - if m' = m then 1 else 0)
      have hmul_orig :
          linEvalMulti x (maskLineage h0 m.1).eval * base = multiStateH h0 s x := by
        unfold multiStateH
        have h1 :
            (∏ m' : ActiveMask L,
              (linEvalMulti x (maskLineage h0 m'.1).eval) ^ (s.counts m').val) =
            (∏ m' : ActiveMask L,
              (linEvalMulti x (maskLineage h0 m'.1).eval) ^
                (((s.counts m').val - if m' = m then 1 else 0) + if m' = m then 1 else 0)) := by
          refine prod_congr rfl fun m' _ => ?_
          by_cases heq : m' = m
          · subst heq; simp [Nat.sub_add_cancel hpos]
          · simp [heq]
        rw [h1]
        simp_rw [pow_add]
        rw [prod_mul_distrib, mul_comm]
        congr 1
        symm
        rw [Finset.prod_eq_single m]
        · simp
        · intro m' _ hne; simp [hne]
        · intro habs; exact absurd (mem_univ m) habs
      have hmul_split :
          linEvalMulti x ((maskLineage h0 m.1).leftSplit k).eval *
          linEvalMulti x ((maskLineage h0 m.1).rightSplit k).eval * base =
          multiStateH h0 (splitMultiState s m k hpos hsplit) x := by
        unfold multiStateH splitMultiState
        dsimp only
        have h1 :
            (∏ m' : ActiveMask L,
              (linEvalMulti x (maskLineage h0 m'.1).eval) ^
                (((s.counts m').val - if m' = m then 1 else 0) +
                  (if m' = mL then 1 else 0) + (if m' = mR then 1 else 0))) =
            base *
            (∏ m' : ActiveMask L,
              (linEvalMulti x (maskLineage h0 m'.1).eval) ^ (if m' = mL then 1 else 0)) *
            (∏ m' : ActiveMask L,
              (linEvalMulti x (maskLineage h0 m'.1).eval) ^ (if m' = mR then 1 else 0)) := by
          simp_rw [pow_add]
          rw [prod_mul_distrib, prod_mul_distrib]
        rw [h1]
        have hpL : (∏ m' : ActiveMask L,
            (linEvalMulti x (maskLineage h0 m'.1).eval) ^ (if m' = mL then 1 else 0)) =
            linEvalMulti x (maskLineage h0 mL.1).eval := by
          rw [Finset.prod_eq_single mL]
          · simp
          · intro m' _ hne; simp [hne]
          · intro habs; exact absurd (mem_univ mL) habs
        have hpR : (∏ m' : ActiveMask L,
            (linEvalMulti x (maskLineage h0 m'.1).eval) ^ (if m' = mR then 1 else 0)) =
            linEvalMulti x (maskLineage h0 mR.1).eval := by
          rw [Finset.prod_eq_single mR]
          · simp
          · intro m' _ hne; simp [hne]
          · intro habs; exact absurd (mem_univ mR) habs
        rw [hpL, hpR]
        change linEvalMulti x (maskLineage h0 mL.1).eval *
          linEvalMulti x (maskLineage h0 mR.1).eval * base = _
        ring
      unfold recombTermMulti
      calc ρ k * (linEvalMulti x ((maskLineage h0 m.1).leftSplit k).eval *
              linEvalMulti x ((maskLineage h0 m.1).rightSplit k).eval -
            linEvalMulti x (maskLineage h0 m.1).eval) * base
          = ρ k * (linEvalMulti x ((maskLineage h0 m.1).leftSplit k).eval *
              linEvalMulti x ((maskLineage h0 m.1).rightSplit k).eval * base -
            linEvalMulti x (maskLineage h0 m.1).eval * base) := by ring
        _ = ρ k * (multiStateH h0 (splitMultiState s m k hpos hsplit) x -
              multiStateH h0 s x) := by rw [hmul_split, hmul_orig]
    rw [sum_congr rfl hterm, sum_const,
      show (univ.filter (fun j : Fin s.total => maskOfIdx s j = m)) = idxOfMask s m from rfl,
      card_idxOfMask, nsmul_eq_mul]
    ring
  · rw [dite_eq_right hm]
    refine sum_eq_zero fun j hj => ?_
    have hjm : maskOfIdx s j = m := (mem_filter.mp hj).2
    have hpos : 0 < (s.counts m).val := by
      rw [← card_idxOfMask s m]
      exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hjm⟩⟩
    have hnot : ¬ canSplitAt k m := fun hs => hm ⟨hpos, hs⟩
    have hcfg : multiStateConfig h0 s j = maskLineage h0 m.1 := by
      simp [multiStateConfig, hjm]
    rw [hcfg, recombTermMulti_eq_zero_of_not_canSplitAt h0 k m hnot hx, mul_zero, zero_mul]

/-- Source: birkner_blath_eldon2013, sec. 2. -/
def lambdaMultilocusARGMatrix (L N : ℕ) (Λ : Measure ℝ) (ρ : Fin (L - 1) → ℝ) :
    Matrix (MultiState L N) (MultiState L N) ℝ :=
  fun s s' =>
    (∑ S ∈ univ.filter (fun S : Finset (Fin s.total) => 2 ≤ S.card),
      jumpRow s (mergeMultiState s S) (lambdaRate Λ s.total S.card) s') +
    (∑ k : Fin (L - 1), ∑ m : ActiveMask L,
      if hm : 0 < (s.counts m).val ∧ canSplitAt k m then
        jumpRow s (splitMultiState s m k hm.1 hm.2) (((s.counts m).val : ℝ) * ρ k) s'
      else 0)

theorem lambdaMultilocusARGMatrix_offDiag_nonneg (L N : ℕ) (Λ : Measure ℝ)
    {ρ : Fin (L - 1) → ℝ} (hρ : ∀ k, 0 ≤ ρ k)
    (s s' : MultiState L N) (hne : s ≠ s') :
    0 ≤ lambdaMultilocusARGMatrix L N Λ ρ s s' := by
  unfold lambdaMultilocusARGMatrix
  refine add_nonneg ?_ ?_
  · exact sum_nonneg fun S _ => jumpRow_offDiag_nonneg (lambdaRate_nonneg _ _) hne
  · refine sum_nonneg fun k _ => sum_nonneg fun m _ => ?_
    split_ifs with hm
    · exact jumpRow_offDiag_nonneg (mul_nonneg (Nat.cast_nonneg _) (hρ k)) hne
    · exact le_rfl

theorem lambdaMultilocusARGMatrix_row_sum (L N : ℕ) (Λ : Measure ℝ) (ρ : Fin (L - 1) → ℝ)
    (s : MultiState L N) :
    ∑ s' : MultiState L N, lambdaMultilocusARGMatrix L N Λ ρ s s' = 0 := by
  unfold lambdaMultilocusARGMatrix
  rw [sum_add_distrib, Finset.sum_comm]
  have h1 : (∑ S ∈ univ.filter (fun S : Finset (Fin s.total) => 2 ≤ S.card),
      ∑ s' : MultiState L N,
        jumpRow s (mergeMultiState s S) (lambdaRate Λ s.total S.card) s') = 0 :=
    sum_eq_zero fun S _ => sum_jumpRow _ _ _
  have h2 : (∑ s' : MultiState L N, ∑ k : Fin (L - 1), ∑ m : ActiveMask L,
      if hm : 0 < (s.counts m).val ∧ canSplitAt k m then
        jumpRow s (splitMultiState s m k hm.1 hm.2) (((s.counts m).val : ℝ) * ρ k) s'
      else 0) = 0 := by
    rw [Finset.sum_comm]
    refine sum_eq_zero fun k _ => ?_
    rw [Finset.sum_comm]
    refine sum_eq_zero fun m _ => ?_
    by_cases hm : 0 < (s.counts m).val ∧ canSplitAt k m
    · simp only [dite_eq_left hm]; exact sum_jumpRow _ _ _
    · simp only [dite_eq_right hm, sum_const_zero]
  rw [h1, h2, add_zero]

/-- Source: birkner_blath_eldon2013, sec. 2. -/
def lambdaMultilocusARGChain (L N : ℕ) (Λ : Measure ℝ) (ρ : Fin (L - 1) → ℝ)
    (hρ : ∀ k, 0 ≤ ρ k) : RateChain (MultiState L N) where
  Q := lambdaMultilocusARGMatrix L N Λ ρ
  off_diag_nonneg := lambdaMultilocusARGMatrix_offDiag_nonneg L N Λ hρ
  row_sum := lambdaMultilocusARGMatrix_row_sum L N Λ ρ

/-- Source: birkner_blath_eldon2013, sec. 2. -/
def xiMultilocusARGMatrix {r : ℕ} (L N : ℕ) (Ξ : Measure (Fin r → ℝ)) (ρ : Fin (L - 1) → ℝ) :
    Matrix (MultiState L N) (MultiState L N) ℝ :=
  fun s s' =>
    (Ξ {0}).toReal * (∑ S ∈ univ.filter (fun S : Finset (Fin s.total) => S.card = 2),
      jumpRow s (mergeMultiState s S) 1 s') +
    (∑ a ∈ univ.filter (fun a : Fin s.total → Option (Fin r) => isMerging a),
      jumpRow s (xiMergeMultiState s a) (xiAssignRate Ξ a) s') +
    (∑ k : Fin (L - 1), ∑ m : ActiveMask L,
      if hm : 0 < (s.counts m).val ∧ canSplitAt k m then
        jumpRow s (splitMultiState s m k hm.1 hm.2) (((s.counts m).val : ℝ) * ρ k) s'
      else 0)

theorem xiMultilocusARGMatrix_offDiag_nonneg {r : ℕ} (L N : ℕ) (Ξ : Measure (Fin r → ℝ))
    {ρ : Fin (L - 1) → ℝ} (hρ : ∀ k, 0 ≤ ρ k)
    (s s' : MultiState L N) (hne : s ≠ s') :
    0 ≤ xiMultilocusARGMatrix L N Ξ ρ s s' := by
  unfold xiMultilocusARGMatrix
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · refine mul_nonneg ENNReal.toReal_nonneg ?_
    exact sum_nonneg fun S _ => jumpRow_offDiag_nonneg zero_le_one hne
  · exact sum_nonneg fun a ha =>
      jumpRow_offDiag_nonneg (xiAssignRate_nonneg Ξ (mem_filter.mp ha).2) hne
  · refine sum_nonneg fun k _ => sum_nonneg fun m _ => ?_
    split_ifs with hm
    · exact jumpRow_offDiag_nonneg (mul_nonneg (Nat.cast_nonneg _) (hρ k)) hne
    · exact le_rfl

theorem xiMultilocusARGMatrix_row_sum {r : ℕ} (L N : ℕ) (Ξ : Measure (Fin r → ℝ))
    (ρ : Fin (L - 1) → ℝ) (s : MultiState L N) :
    ∑ s' : MultiState L N, xiMultilocusARGMatrix L N Ξ ρ s s' = 0 := by
  unfold xiMultilocusARGMatrix
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
  have h1 : (∑ s' : MultiState L N,
      ∑ S ∈ univ.filter (fun S : Finset (Fin s.total) => S.card = 2),
        jumpRow s (mergeMultiState s S) 1 s') = 0 := by
    rw [Finset.sum_comm]
    exact sum_eq_zero fun S _ => sum_jumpRow _ _ _
  have h2 : (∑ s' : MultiState L N,
      ∑ a ∈ univ.filter (fun a : Fin s.total → Option (Fin r) => isMerging a),
        jumpRow s (xiMergeMultiState s a) (xiAssignRate Ξ a) s') = 0 := by
    rw [Finset.sum_comm]
    exact sum_eq_zero fun a _ => sum_jumpRow _ _ _
  have h3 : (∑ s' : MultiState L N, ∑ k : Fin (L - 1), ∑ m : ActiveMask L,
      if hm : 0 < (s.counts m).val ∧ canSplitAt k m then
        jumpRow s (splitMultiState s m k hm.1 hm.2) (((s.counts m).val : ℝ) * ρ k) s'
      else 0) = 0 := by
    rw [Finset.sum_comm]
    refine sum_eq_zero fun k _ => ?_
    rw [Finset.sum_comm]
    refine sum_eq_zero fun m _ => ?_
    by_cases hm : 0 < (s.counts m).val ∧ canSplitAt k m
    · simp only [dite_eq_left hm]; exact sum_jumpRow _ _ _
    · simp only [dite_eq_right hm, sum_const_zero]
  rw [h1, h2, h3]
  ring

/-- Source: birkner_blath_eldon2013, sec. 2. -/
def xiMultilocusARGChain {r : ℕ} (L N : ℕ) (Ξ : Measure (Fin r → ℝ)) (ρ : Fin (L - 1) → ℝ)
    (hρ : ∀ k, 0 ≤ ρ k) : RateChain (MultiState L N) where
  Q := xiMultilocusARGMatrix L N Ξ ρ
  off_diag_nonneg := xiMultilocusARGMatrix_offDiag_nonneg L N Ξ hρ
  row_sum := xiMultilocusARGMatrix_row_sum L N Ξ ρ

private theorem sum_recombJumpRow_mul {L N : ℕ} (ρ : Fin (L - 1) → ℝ) (s : MultiState L N)
    (f : MultiState L N → ℝ) :
    (∑ s' : MultiState L N,
      (∑ k : Fin (L - 1), ∑ m : ActiveMask L,
        if hm : 0 < (s.counts m).val ∧ canSplitAt k m then
          jumpRow s (splitMultiState s m k hm.1 hm.2) (((s.counts m).val : ℝ) * ρ k) s'
        else 0) * f s') =
    ∑ k : Fin (L - 1), ∑ m : ActiveMask L,
      if hm : 0 < (s.counts m).val ∧ canSplitAt k m then
        ((s.counts m).val : ℝ) * ρ k * (f (splitMultiState s m k hm.1 hm.2) - f s)
      else 0 := by
  simp_rw [sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun m _ => ?_
  by_cases hm : 0 < (s.counts m).val ∧ canSplitAt k m
  · simp only [dite_eq_left hm]
    exact sum_jumpRow_mul _ _ _ _
  · simp only [dite_eq_right hm, zero_mul, sum_const_zero]

/-- Source: birkner_blath_eldon2013, sec. 2. -/
theorem lambdaMultilocusARGMatrix_duality (L N : ℕ) (Λ : Measure ℝ) [IsFiniteMeasure Λ]
    (ρ : Fin (L - 1) → ℝ) (h0 : Hap L) (s : MultiState L N) {x : Hap L → ℝ}
    (hx : ∑ h, x h = 1) :
    forwardLambdaMultilocusARGGen Λ ρ (multiStatePoly h0 s) x =
      (lambdaMultilocusARGMatrix L N Λ ρ *ᵥ fun s' => multiStateH h0 s' x) s := by
  unfold multiStatePoly
  rw [lambdaMultilocusARG_generator_duality Λ ρ (multiStateConfig h0 s) hx]
  unfold backwardLambdaMultilocusARGGen
  have hrec : (∑ k : Fin (L - 1), ∑ j : Fin s.total,
        ρ k * recombTermMulti x k (multiStateConfig h0 s j) *
          ∏ i ∈ univ.erase j, linEvalMulti x ((multiStateConfig h0 s i).eval)) =
      ∑ k : Fin (L - 1), ∑ m : ActiveMask L,
        if hm : 0 < (s.counts m).val ∧ canSplitAt k m then
          ((s.counts m).val : ℝ) * ρ k *
            (multiStateH h0 (splitMultiState s m k hm.1 hm.2) x - multiStateH h0 s x)
        else 0 := by
    rw [← recombMultiOp_configPolyMulti ρ (multiStateConfig h0 s) x]
    exact recombMultiOp_multiStatePoly ρ h0 s hx
  rw [hrec]
  have hcfg : configHMulti x (multiStateConfig h0 s) = multiStateH h0 s x := by
    rw [← eval_configPolyMulti]; exact eval_multiStatePoly h0 s x
  simp_rw [hcfg, mergedHMulti_multiStateConfig h0 s _ hx]
  rw [Matrix.mulVec, dotProduct]
  dsimp only [lambdaMultilocusARGMatrix]
  simp_rw [add_mul]
  rw [sum_add_distrib, sum_recombJumpRow_mul]
  congr 1
  simp_rw [sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_jumpRow_mul]

/-- Source: birkner_blath_eldon2013, sec. 2. -/
theorem xiMultilocusARGMatrix_duality {r : ℕ} (L N : ℕ) (Ξ : Measure (Fin r → ℝ))
    [IsFiniteMeasure Ξ] (ρ : Fin (L - 1) → ℝ) (h0 : Hap L) (s : MultiState L N)
    {x : Hap L → ℝ} (hx : ∑ h, x h = 1) :
    forwardXiMultilocusARGGen Ξ ρ (multiStatePoly h0 s) x =
      (xiMultilocusARGMatrix L N Ξ ρ *ᵥ fun s' => multiStateH h0 s' x) s := by
  unfold multiStatePoly
  rw [xiMultilocusARG_generator_duality Ξ ρ (multiStateConfig h0 s) hx]
  unfold backwardXiMultilocusARGGen
  have hrec : (∑ k : Fin (L - 1), ∑ j : Fin s.total,
        ρ k * recombTermMulti x k (multiStateConfig h0 s j) *
          ∏ i ∈ univ.erase j, linEvalMulti x ((multiStateConfig h0 s i).eval)) =
      ∑ k : Fin (L - 1), ∑ m : ActiveMask L,
        if hm : 0 < (s.counts m).val ∧ canSplitAt k m then
          ((s.counts m).val : ℝ) * ρ k *
            (multiStateH h0 (splitMultiState s m k hm.1 hm.2) x - multiStateH h0 s x)
        else 0 := by
    rw [← recombMultiOp_configPolyMulti ρ (multiStateConfig h0 s) x]
    exact recombMultiOp_multiStatePoly ρ h0 s hx
  rw [hrec]
  have hcfg : configHMulti x (multiStateConfig h0 s) = multiStateH h0 s x := by
    rw [← eval_configPolyMulti]; exact eval_multiStatePoly h0 s x
  simp_rw [hcfg, mergedHMulti_multiStateConfig h0 s _ hx,
    xiMergedHMulti_multiStateConfig h0 s _ hx]
  rw [Matrix.mulVec, dotProduct]
  dsimp only [xiMultilocusARGMatrix]
  simp_rw [add_mul]
  rw [sum_add_distrib, sum_add_distrib, sum_recombJumpRow_mul]
  have hA :
      (∑ s' : MultiState L N,
        (Ξ {0}).toReal * (∑ S ∈ univ.filter (fun S : Finset (Fin s.total) => S.card = 2),
          jumpRow s (mergeMultiState s S) 1 s') * multiStateH h0 s' x) =
      (Ξ {0}).toReal * (∑ S ∈ univ.filter (fun S : Finset (Fin s.total) => S.card = 2),
        (multiStateH h0 (mergeMultiState s S) x - multiStateH h0 s x)) := by
    simp_rw [mul_assoc, ← mul_sum]
    refine congrArg ((Ξ {0}).toReal * ·) ?_
    simp_rw [sum_mul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [sum_jumpRow_mul, one_mul]
  have hB :
      (∑ s' : MultiState L N,
        (∑ a ∈ univ.filter (fun a : Fin s.total → Option (Fin r) => isMerging a),
          jumpRow s (xiMergeMultiState s a) (xiAssignRate Ξ a) s') * multiStateH h0 s' x) =
      ∑ a ∈ univ.filter (fun a : Fin s.total → Option (Fin r) => isMerging a),
        xiAssignRate Ξ a * (multiStateH h0 (xiMergeMultiState s a) x - multiStateH h0 s x) := by
    simp_rw [sum_mul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_jumpRow_mul]
  rw [hA, hB]

private lemma poly_eq_zero_of_eval_Ioo_multi {a b : ℝ} (hab : a < b) (p : Polynomial ℝ)
    (hp : ∀ t ∈ Set.Ioo a b, p.eval t = 0) : p = 0 := by
  by_contra hne
  have hsub : Set.Ioo a b ⊆ (p.roots.toFinset : Set ℝ) := by
    intro t ht
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact hp t ht
  exact Set.Ioo_infinite hab (Set.Finite.subset (Finset.finite_toSet _) hsub)

private lemma sum_monomial_eq_zero_of_box : ∀ {k : ℕ} (S : Finset (Fin k → ℕ))
    (a : Fin k → ℝ) {r : ℝ} (_hr : 0 < r) (c : (Fin k → ℕ) → ℝ),
    (∀ z : Fin k → ℝ, (∀ j, z j ∈ Set.Ioo (a j - r) (a j + r)) →
      ∑ e ∈ S, c e * ∏ j : Fin k, (z j) ^ e j = 0) →
    ∀ e ∈ S, c e = 0
  | 0, S, _, _, _, c, h, e0, he0 => by
    have hS : S = {e0} := by
      ext e
      simp only [mem_singleton]
      exact ⟨fun _ => Subsingleton.elim e e0, fun he => he ▸ he0⟩
    have h0 := h Fin.elim0 (fun j => Fin.elim0 j)
    rw [hS, sum_singleton] at h0
    simpa using h0
  | k + 1, S, a, r, hr, c, h, e0, he0 => by
    set d0 : ℕ := e0 0
    set Sf : Finset (Fin (k + 1) → ℕ) := S.filter (fun e => e 0 = d0)
    set S' : Finset (Fin k → ℕ) := Sf.image Fin.tail
    have hred : ∀ z' : Fin k → ℝ, (∀ j, z' j ∈ Set.Ioo (a j.succ - r) (a j.succ + r)) →
        ∑ e' ∈ S', c (Fin.cons (α := fun _ => ℕ) d0 e') * ∏ j : Fin k, (z' j) ^ e' j = 0 := by
      intro z' hz'
      let p : Polynomial ℝ :=
        ∑ e ∈ S, Polynomial.C (c e * ∏ j : Fin k, (z' j) ^ e j.succ) * Polynomial.X ^ (e 0)
      have hp0 : p = 0 := by
        refine poly_eq_zero_of_eval_Ioo_multi (a := a 0 - r) (b := a 0 + r) (by linarith) p
          fun t ht => ?_
        simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        have hz : ∀ j : Fin (k + 1),
            Fin.cons (α := fun _ => ℝ) t z' j ∈ Set.Ioo (a j - r) (a j + r) := by
          intro j
          refine Fin.cases ?_ ?_ j
          · simpa using ht
          · intro j'; simpa using hz' j'
        have hval := h (Fin.cons (α := fun _ => ℝ) t z') hz
        refine (sum_congr rfl fun e _ => ?_).trans hval
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        ring
      have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff d0) hp0
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_zero, mul_ite, mul_one, mul_zero] at hcoeff
      rw [← sum_filter] at hcoeff
      have hbij : ∑ e' ∈ S', c (Fin.cons (α := fun _ => ℕ) d0 e') * ∏ j : Fin k, (z' j) ^ e' j =
          ∑ e ∈ S.filter (fun e => d0 = e 0), c e * ∏ j : Fin k, (z' j) ^ e j.succ := by
        refine Finset.sum_nbij (Fin.cons (α := fun _ => ℕ) d0) ?_ ?_ ?_ ?_
        · intro e' he'
          obtain ⟨e, he, rfl⟩ := mem_image.mp he'
          have h0 : e 0 = d0 := (mem_filter.mp he).2
          have hcons : Fin.cons (α := fun _ => ℕ) d0 (Fin.tail e) = e := by
            rw [← h0]; exact Fin.cons_self_tail e
          rw [hcons]
          exact mem_filter.mpr ⟨(mem_filter.mp he).1, h0.symm⟩
        · intro e₁ _ e₂ _ heq
          have h := congrArg Fin.tail heq
          simpa using h
        · intro e he
          have he' : e ∈ S ∧ d0 = e 0 := mem_filter.mp (Finset.mem_coe.mp he)
          refine ⟨Fin.tail e, Finset.mem_coe.mpr (mem_image.mpr
            ⟨e, mem_filter.mpr ⟨he'.1, he'.2.symm⟩, rfl⟩), ?_⟩
          rw [he'.2]; exact Fin.cons_self_tail e
        · intro e' _
          simp
      exact hbij.trans hcoeff
    have hIH := sum_monomial_eq_zero_of_box S' (fun j => a j.succ) hr
      (fun e' => c (Fin.cons (α := fun _ => ℕ) d0 e')) hred (Fin.tail e0)
      (mem_image.mpr ⟨e0, mem_filter.mpr ⟨he0, rfl⟩, rfl⟩)
    simpa [d0, Fin.cons_self_tail] using hIH

private def maskLe {L : ℕ} (m m' : ActiveMask L) : Prop :=
  ∀ i : Fin L, m.1 i = true → m'.1 i = true

private instance {L : ℕ} (m m' : ActiveMask L) : Decidable (maskLe m m') :=
  Fintype.decidableForallFintype

private def mobiusMap (L : ℕ) : (ActiveMask L → ℝ) →ₗ[ℝ] (ActiveMask L → ℝ) where
  toFun δ m := ∑ m' : ActiveMask L, if maskLe m m' then δ m' else 0
  map_add' δ₁ δ₂ := by
    funext m
    simp only [Pi.add_apply]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun m' _ => ?_
    split_ifs <;> ring
  map_smul' c δ := by
    funext m
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_sum]
    refine sum_congr rfl fun m' _ => ?_
    split_ifs <;> ring

private def maskWeight {L : ℕ} (m : ActiveMask L) : ℕ :=
  (univ.filter (fun i : Fin L => m.1 i = true)).card

private theorem mobiusMap_injective (L : ℕ) : Function.Injective (mobiusMap L) := by
  rw [injective_iff_map_eq_zero]
  intro δ hδ
  have hzero : ∀ d : ℕ, ∀ m : ActiveMask L, L - maskWeight m ≤ d → δ m = 0 := by
    intro d
    induction d with
    | zero =>
      intro m hm
      have hfull : ∀ i : Fin L, m.1 i = true := by
        have hw : maskWeight m = L := by
          have hle : maskWeight m ≤ L := by
            unfold maskWeight
            exact (card_le_univ _).trans_eq (Fintype.card_fin L)
          omega
        have heq : univ.filter (fun i : Fin L => m.1 i = true) = univ :=
          Finset.eq_univ_of_card _ (by simpa [maskWeight] using hw)
        intro i
        have hi : i ∈ univ.filter (fun i : Fin L => m.1 i = true) := by rw [heq]; exact mem_univ i
        exact (mem_filter.mp hi).2
      have hval := congrFun hδ m
      simp only [mobiusMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hval
      rw [Finset.sum_eq_single m] at hval
      · simpa [maskLe] using hval
      · intro m' _ hne
        have hnot : ¬ maskLe m m' := by
          intro hle
          apply hne
          apply Subtype.ext
          funext i
          rw [hfull i, hle i (hfull i)]
        simp [hnot]
      · intro habs; exact absurd (mem_univ m) habs
    | succ d ih =>
      intro m hm
      have hval := congrFun hδ m
      simp only [mobiusMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hval
      rw [Finset.sum_eq_single m] at hval
      · simpa [maskLe] using hval
      · intro m' _ hne
        by_cases hle : maskLe m m'
        · rw [ite_eq_left hle]
          have hssub : univ.filter (fun i : Fin L => m.1 i = true) ⊂
              univ.filter (fun i : Fin L => m'.1 i = true) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun i hi => mem_filter.mpr ⟨mem_univ i, hle i (mem_filter.mp hi).2⟩, ?_⟩
            intro heq
            apply hne
            apply Subtype.ext
            funext i
            have hi := congrArg (fun s : Finset (Fin L) => i ∈ s) heq
            simp only [mem_filter, mem_univ, true_and] at hi
            cases hm1 : m.1 i <;> cases hm2 : m'.1 i <;> simp_all
          have hlt : maskWeight m < maskWeight m' := Finset.card_lt_card hssub
          exact ih m' (by omega)
        · simp [hle]
      · intro habs; exact absurd (mem_univ m) habs
  funext m
  exact hzero (L - maskWeight m) m le_rfl

private def hOpp {L : ℕ} (h0 : Hap L) : Hap L :=
  fun i => !(h0 i)

private def hapOfMask {L : ℕ} (h0 : Hap L) (m : ActiveMask L) : Hap L :=
  fun i => if m.1 i then h0 i else !(h0 i)

private def xOfDelta {L : ℕ} (h0 : Hap L) (δ : ActiveMask L → ℝ) (h : Hap L) : ℝ :=
  (1 / 2 : ℝ) ^ L +
    if hex : ∃ i : Fin L, h i = h0 i then
      δ ⟨fun i => decide (h i = h0 i), by obtain ⟨i, hi⟩ := hex; exact ⟨i, by simp [hi]⟩⟩
    else -(∑ m' : ActiveMask L, δ m')

private theorem sum_xOfDelta {L : ℕ} (h0 : Hap L) (δ : ActiveMask L → ℝ) :
    ∑ h : Hap L, xOfDelta h0 δ h = 1 := by
  unfold xOfDelta
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  have h1 : ((2 ^ L : ℕ) : ℝ) * (1 / 2 : ℝ) ^ L = 1 := by
    push_cast
    rw [← mul_pow]
    norm_num
  rw [h1]
  have h2 : (∑ h : Hap L,
      if hex : ∃ i : Fin L, h i = h0 i then
        δ ⟨fun i => decide (h i = h0 i), by obtain ⟨i, hi⟩ := hex; exact ⟨i, by simp [hi]⟩⟩
      else -(∑ m' : ActiveMask L, δ m')) = 0 := by
    have hsplit : (univ : Finset (Hap L)) = insert (hOpp h0) (univ.erase (hOpp h0)) :=
      (insert_erase (mem_univ (hOpp h0))).symm
    conv_lhs => rw [hsplit, sum_insert (notMem_erase _ _)]
    have hnot_opp : ¬ ∃ i : Fin L, hOpp h0 i = h0 i := by
      rintro ⟨i, hi⟩
      unfold hOpp at hi
      cases h0 i <;> simp at hi
    rw [dite_eq_right hnot_opp]
    have hrest :
        (∑ h ∈ univ.erase (hOpp h0),
          if hex : ∃ i : Fin L, h i = h0 i then
            δ ⟨fun i => decide (h i = h0 i), by obtain ⟨i, hi⟩ := hex; exact ⟨i, by simp [hi]⟩⟩
          else -(∑ m' : ActiveMask L, δ m')) =
        ∑ m' : ActiveMask L, δ m' := by
      symm
      refine Finset.sum_nbij (hapOfMask h0) ?_ ?_ ?_ ?_
      · intro m' _
        rw [mem_erase]
        refine ⟨?_, mem_univ _⟩
        intro heq
        obtain ⟨i, hi⟩ := m'.2
        have h := congrFun heq i
        simp only [hapOfMask, hi, ite_true, hOpp] at h
        cases h0 i <;> simp at h
      · intro m₁ _ m₂ _ heq
        apply Subtype.ext
        funext i
        have h := congrFun heq i
        unfold hapOfMask at h
        cases hm1 : m₁.1 i <;> cases hm2 : m₂.1 i <;> cases hh : h0 i <;> simp_all
      · intro h hh
        have hne : h ≠ hOpp h0 := (mem_erase.mp (Finset.mem_coe.mp hh)).1
        have hex : ∃ i : Fin L, h i = h0 i := by
          by_contra hall
          push Not at hall
          apply hne
          funext i
          unfold hOpp
          have hi := hall i
          cases h1 : h i <;> cases h2 : h0 i <;> simp_all
        obtain ⟨i, hi⟩ := hex
        let m' : ActiveMask L := ⟨fun j => decide (h j = h0 j), ⟨i, by simp [hi]⟩⟩
        refine ⟨m', Finset.mem_coe.mpr (mem_univ m'), ?_⟩
        funext j
        unfold hapOfMask m'
        by_cases hj : h j = h0 j
        · simp [hj]
        · simp only [hj, decide_false, Bool.false_eq_true, ite_false]
          cases h1 : h j <;> cases h2 : h0 j <;> simp_all
      · intro m' _
        have hex : ∃ i : Fin L, hapOfMask h0 m' i = h0 i := by
          obtain ⟨i, hi⟩ := m'.2
          exact ⟨i, by simp [hapOfMask, hi]⟩
        rw [dite_eq_left hex]
        congr 1
        apply Subtype.ext
        funext i
        unfold hapOfMask
        cases hm : m'.1 i
        · cases hh : h0 i <;> simp [hm, hh]
        · simp [hm]
    rw [hrest, neg_add_cancel]
  rw [h2, add_zero]

private theorem eval_maskLineage_eq_ite {L : ℕ} (h0 : Hap L) (m : LocusMask L) (h : Hap L) :
    (maskLineage h0 m).eval h = if (∀ i : Fin L, m i = true → h i = h0 i) then 1 else 0 := by
  unfold maskLineage LineageMulti.eval
  dsimp only
  by_cases hall : ∀ i : Fin L, m i = true → h i = h0 i
  · rw [ite_eq_left hall]
    refine prod_eq_one fun i _ => ?_
    split_ifs with hm hh
    · rfl
    · exact absurd (hall i hm) hh
    · rfl
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨i, hmi, hne⟩ := hall
    refine Finset.prod_eq_zero (mem_univ i) ?_
    simp [hmi, hne]

private theorem linEvalMulti_xOfDelta {L : ℕ} (h0 : Hap L) (δ : ActiveMask L → ℝ)
    (m : ActiveMask L) :
    linEvalMulti (xOfDelta h0 δ) (maskLineage h0 m.1).eval =
      linEvalMulti (fun _ => (1 / 2 : ℝ) ^ L) (maskLineage h0 m.1).eval + mobiusMap L δ m := by
  unfold linEvalMulti xOfDelta
  simp_rw [add_mul, sum_add_distrib]
  congr 1
  simp_rw [eval_maskLineage_eq_ite]
  have hsplit : (univ : Finset (Hap L)) = insert (hOpp h0) (univ.erase (hOpp h0)) :=
    (insert_erase (mem_univ (hOpp h0))).symm
  conv_lhs => rw [hsplit, sum_insert (notMem_erase _ _)]
  have hnot_match : ¬ (∀ i : Fin L, m.1 i = true → hOpp h0 i = h0 i) := by
    intro hall
    obtain ⟨i, hi⟩ := m.2
    have h := hall i hi
    unfold hOpp at h
    cases h0 i <;> simp at h
  rw [ite_eq_right hnot_match, mul_zero, zero_add]
  unfold mobiusMap
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  symm
  refine Finset.sum_nbij (hapOfMask h0) ?_ ?_ ?_ ?_
  · intro m' _
    rw [mem_erase]
    refine ⟨?_, mem_univ _⟩
    intro heq
    obtain ⟨i, hi⟩ := m'.2
    have h := congrFun heq i
    simp only [hapOfMask, hi, ite_true, hOpp] at h
    cases h0 i <;> simp at h
  · intro m₁ _ m₂ _ heq
    apply Subtype.ext
    funext i
    have h := congrFun heq i
    unfold hapOfMask at h
    cases hm1 : m₁.1 i <;> cases hm2 : m₂.1 i <;> cases hh : h0 i <;> simp_all
  · intro h hh
    have hne : h ≠ hOpp h0 := (mem_erase.mp (Finset.mem_coe.mp hh)).1
    have hex : ∃ i : Fin L, h i = h0 i := by
      by_contra hall
      push Not at hall
      apply hne
      funext i
      unfold hOpp
      have hi := hall i
      cases h1 : h i <;> cases h2 : h0 i <;> simp_all
    obtain ⟨i, hi⟩ := hex
    let m' : ActiveMask L := ⟨fun j => decide (h j = h0 j), ⟨i, by simp [hi]⟩⟩
    refine ⟨m', Finset.mem_coe.mpr (mem_univ m'), ?_⟩
    funext j
    unfold hapOfMask m'
    by_cases hj : h j = h0 j
    · simp [hj]
    · simp only [hj, decide_false, Bool.false_eq_true, ite_false]
      cases h1 : h j <;> cases h2 : h0 j <;> simp_all
  · intro m' _
    have hex : ∃ i : Fin L, hapOfMask h0 m' i = h0 i := by
      obtain ⟨i, hi⟩ := m'.2
      exact ⟨i, by simp [hapOfMask, hi]⟩
    rw [dite_eq_left hex]
    have hm'_eq : (⟨fun i => decide (hapOfMask h0 m' i = h0 i),
        by obtain ⟨i, hi⟩ := hex; exact ⟨i, by simp [hi]⟩⟩ : ActiveMask L) = m' := by
      apply Subtype.ext
      funext i
      unfold hapOfMask
      cases hm : m'.1 i
      · cases hh : h0 i <;> simp [hm, hh]
      · simp [hm]
    rw [hm'_eq]
    have hiff : maskLe m m' ↔ ∀ i : Fin L, m.1 i = true → hapOfMask h0 m' i = h0 i := by
      constructor
      · intro hle i hi
        simp [hapOfMask, hle i hi]
      · intro hall i hi
        have h := hall i hi
        unfold hapOfMask at h
        cases hm : m'.1 i
        · simp only [hm, Bool.false_eq_true, ite_false] at h
          cases h0 i <;> simp at h
        · rfl
    by_cases hle : maskLe m m'
    · rw [ite_eq_left hle, ite_eq_left (hiff.mp hle), mul_one]
    · rw [ite_eq_right hle, ite_eq_right (fun h => hle (hiff.mpr h)), mul_zero]

def multiStateFun (L N : ℕ) (h0 : Hap L) (s : MultiState L N) : SimplexMulti L → ℝ :=
  fun x => multiStateH h0 s x.1

/-- Source: birkner_blath_eldon2013, sec. 2. -/
theorem multiStateFun_linearIndependent (L N : ℕ) (h0 : Hap L) :
    LinearIndependent ℝ (multiStateFun L N h0) := by
  rw [Fintype.linearIndependent_iff]
  intro coeff hsum
  have hinj : Function.Injective (mobiusMap L) := mobiusMap_injective L
  have hbij : Function.Bijective (mobiusMap L) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let eM : (ActiveMask L → ℝ) ≃ₗ[ℝ] (ActiveMask L → ℝ) := LinearEquiv.ofBijective (mobiusMap L) hbij
  let invM : (ActiveMask L → ℝ) →ₗ[ℝ] (ActiveMask L → ℝ) := eM.symm.toLinearMap
  let a0 : ActiveMask L → ℝ :=
    fun m => linEvalMulti (fun _ => (1 / 2 : ℝ) ^ L) (maskLineage h0 m.1).eval
  let C : ℝ := (∑ m : ActiveMask L, ∑ m' : ActiveMask L, |invM (Pi.single m 1) m'|) + 1
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑ m : ActiveMask L, ∑ m' : ActiveMask L, |invM (Pi.single m 1) m'| :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let r : ℝ := (1 / 2 : ℝ) ^ L / C
  have hr_pos : 0 < r := by positivity
  have hbox : ∀ z : ActiveMask L → ℝ, (∀ m, z m ∈ Set.Ioo (a0 m - r) (a0 m + r)) →
      ∑ s : MultiState L N, coeff s * ∏ m : ActiveMask L, (z m) ^ (s.counts m).val = 0 := by
    intro z hz
    let y : ActiveMask L → ℝ := fun m => z m - a0 m
    let δ : ActiveMask L → ℝ := invM y
    have hy_bound : ∀ m : ActiveMask L, |y m| ≤ r := by
      intro m
      rw [abs_le]
      have hm := hz m
      exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have hδ_sum : ∑ m' : ActiveMask L, |δ m'| ≤ (1 / 2 : ℝ) ^ L := by
      have hy_exp : y = ∑ m : ActiveMask L, y m • Pi.single m (1 : ℝ) := by
        funext m'
        simp [Finset.sum_apply, Pi.single_apply]
      have hδ_exp : ∀ m' : ActiveMask L,
          δ m' = ∑ m : ActiveMask L, y m * invM (Pi.single m 1) m' := by
        intro m'
        have h1 : δ = ∑ m : ActiveMask L, y m • invM (Pi.single m 1) := by
          dsimp only [δ]; conv_lhs => rw [hy_exp]; rw [map_sum]
          exact sum_congr rfl fun m _ => map_smul invM (y m) _
        rw [h1]
        simp [Finset.sum_apply]
      have hle1 : ∑ m' : ActiveMask L, |δ m'| ≤
          ∑ m' : ActiveMask L, ∑ m : ActiveMask L, r * |invM (Pi.single m 1) m'| := by
        refine sum_le_sum fun m' _ => ?_
        rw [hδ_exp m']
        calc |∑ m : ActiveMask L, y m * invM (Pi.single m 1) m'|
            ≤ ∑ m : ActiveMask L, |y m * invM (Pi.single m 1) m'| := abs_sum_le_sum_abs _ _
          _ = ∑ m : ActiveMask L, |y m| * |invM (Pi.single m 1) m'| := by
              refine sum_congr rfl fun m _ => abs_mul _ _
          _ ≤ ∑ m : ActiveMask L, r * |invM (Pi.single m 1) m'| :=
              sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hy_bound m) (abs_nonneg _)
      have hle2 : (∑ m' : ActiveMask L, ∑ m : ActiveMask L, r * |invM (Pi.single m 1) m'|) ≤
          r * C := by
        rw [Finset.sum_comm]
        simp_rw [← mul_sum]
        have hC_ge : (∑ m : ActiveMask L, ∑ m' : ActiveMask L, |invM (Pi.single m 1) m'|) ≤ C := by
          dsimp only [C]; linarith
        exact mul_le_mul_of_nonneg_left hC_ge hr_pos.le
      have hrC : r * C = (1 / 2 : ℝ) ^ L := by
        dsimp only [r]
        field_simp [ne_of_gt hC_pos]
      exact hle1.trans (hle2.trans_eq hrC)
    have hsimp : isSimplexMulti (xOfDelta h0 δ) := by
      refine ⟨fun h => ?_, sum_xOfDelta h0 δ⟩
      unfold xOfDelta
      split_ifs with hex
      · set m' : ActiveMask L :=
          ⟨fun i => decide (h i = h0 i), by obtain ⟨i, hi⟩ := hex; exact ⟨i, by simp [hi]⟩⟩
        have h1 : |δ m'| ≤ ∑ m'' : ActiveMask L, |δ m''| :=
          Finset.single_le_sum (f := fun m'' : ActiveMask L => |δ m''|)
            (fun _ _ => abs_nonneg _) (mem_univ m')
        have h2 : -|δ m'| ≤ δ m' := neg_abs_le (δ m')
        linarith
      · have h1 : ∑ m' : ActiveMask L, δ m' ≤ ∑ m' : ActiveMask L, |δ m'| :=
          sum_le_sum fun m' _ => le_abs_self (δ m')
        linarith
    have hpt := congrFun hsum ⟨xOfDelta h0 δ, hsimp⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      multiStateFun, multiStateH] at hpt
    have hlin : ∀ m : ActiveMask L,
        linEvalMulti (xOfDelta h0 δ) (maskLineage h0 m.1).eval = z m := by
      intro m
      rw [linEvalMulti_xOfDelta]
      have hmob : mobiusMap L δ m = y m := congrFun (eM.apply_symm_apply y) m
      rw [hmob]
      dsimp only [a0, y]
      ring
    simpa only [hlin] using hpt
  let eqF : ActiveMask L ≃ Fin (Fintype.card (ActiveMask L)) := Fintype.equivFin (ActiveMask L)
  let deg (s : MultiState L N) : Fin (Fintype.card (ActiveMask L)) → ℕ :=
    fun j => (s.counts (eqF.symm j)).val
  have hdeg_inj : Function.Injective deg := by
    intro s₁ s₂ heq
    cases s₁ with | mk c₁ b₁ =>
    cases s₂ with | mk c₂ b₂ =>
    congr 1
    funext m
    have h := congrFun heq (eqF m)
    simp only [deg, Equiv.symm_apply_apply] at h
    exact Fin.ext h
  let S : Finset (Fin (Fintype.card (ActiveMask L)) → ℕ) := univ.image deg
  let c : (Fin (Fintype.card (ActiveMask L)) → ℕ) → ℝ :=
    fun e => if he : ∃ s : MultiState L N, deg s = e then coeff (Classical.choose he) else 0
  have hc_deg : ∀ s : MultiState L N, c (deg s) = coeff s := by
    intro s
    have hex : ∃ s' : MultiState L N, deg s' = deg s := ⟨s, rfl⟩
    simp only [c, dite_eq_left hex]
    congr 1
    exact hdeg_inj (Classical.choose_spec hex)
  have hbox' : ∀ z' : Fin (Fintype.card (ActiveMask L)) → ℝ,
      (∀ j, z' j ∈ Set.Ioo (a0 (eqF.symm j) - r) (a0 (eqF.symm j) + r)) →
      ∑ e ∈ S, c e * ∏ j : Fin (Fintype.card (ActiveMask L)), (z' j) ^ e j = 0 := by
    intro z' hz'
    rw [Finset.sum_image (fun s₁ _ s₂ _ h => hdeg_inj h)]
    have hbox_z := hbox (fun m => z' (eqF m)) (fun m => by simpa using hz' (eqF m))
    refine (sum_congr rfl fun s _ => ?_).trans hbox_z
    rw [hc_deg s]
    congr 1
    exact (Fintype.prod_equiv eqF.symm _ _ (fun j => by simp [deg]))
  intro s0
  have h0 := sum_monomial_eq_zero_of_box S (fun j => a0 (eqF.symm j)) hr_pos c hbox'
    (deg s0) (mem_image.mpr ⟨s0, mem_univ s0, rfl⟩)
  rwa [hc_deg s0] at h0

def MultiMomentSpan (L N : ℕ) (h0 : Hap L) : Submodule ℝ (SimplexMulti L → ℝ) :=
  Submodule.span ℝ (Set.range (multiStateFun L N h0))

def multiStateBasis (L N : ℕ) (h0 : Hap L) :
    Module.Basis (MultiState L N) ℝ (MultiMomentSpan L N h0) :=
  Module.Basis.span (multiStateFun_linearIndependent L N h0)

def forwardMultiPolyEnd {L N : ℕ} (h0 : Hap L) (Q : Matrix (MultiState L N) (MultiState L N) ℝ) :
    Module.End ℝ (MultiMomentSpan L N h0) :=
  (multiStateBasis L N h0).constr ℝ fun s =>
    ∑ s' : MultiState L N, Q s s' • multiStateBasis L N h0 s'

def evalMultiMomentCoord {L N : ℕ} (h0 : Hap L) (x : Hap L → ℝ) (v : MultiState L N → ℝ) : ℝ :=
  dotProduct v (fun s' => multiStateH h0 s' x)

private theorem multiStateBasis_val {L N : ℕ} (h0 : Hap L) (s : MultiState L N)
    (x : SimplexMulti L) :
    (multiStateBasis L N h0 s).val x = multiStateH h0 s x.1 := by
  have h : ((Module.Basis.span (multiStateFun_linearIndependent L N h0) s :
      Submodule.span ℝ (Set.range (multiStateFun L N h0))) : SimplexMulti L → ℝ) =
      multiStateFun L N h0 s :=
    congrArg Subtype.val (Module.Basis.span_apply (multiStateFun_linearIndependent L N h0) s)
  exact congrFun h x

theorem forwardMultiPolyEnd_basis {L N : ℕ} (h0 : Hap L)
    (Q : Matrix (MultiState L N) (MultiState L N) ℝ) (s : MultiState L N) (x : SimplexMulti L) :
    (forwardMultiPolyEnd h0 Q (multiStateBasis L N h0 s)).val x =
      (Q *ᵥ fun s' => multiStateH h0 s' x.1) s := by
  unfold forwardMultiPolyEnd
  rw [Module.Basis.constr_basis]
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct]
  exact sum_congr rfl fun s' _ => by rw [multiStateBasis_val]

theorem forwardMultiPolyEnd_pow_basis {L N : ℕ} (h0 : Hap L)
    (Q : Matrix (MultiState L N) (MultiState L N) ℝ) (k : ℕ) (s : MultiState L N)
    (x : SimplexMulti L) :
    ((forwardMultiPolyEnd h0 Q ^ k) (multiStateBasis L N h0 s)).val x =
      ((Q ^ k) *ᵥ fun s' => multiStateH h0 s' x.1) s := by
  induction k generalizing s with
  | zero =>
    simp [multiStateBasis_val]
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    have hstep : forwardMultiPolyEnd h0 Q (multiStateBasis L N h0 s) =
        ∑ s' : MultiState L N, Q s s' • multiStateBasis L N h0 s' := by
      unfold forwardMultiPolyEnd
      exact Module.Basis.constr_basis (multiStateBasis L N h0) ℝ _ s
    rw [hstep, map_sum]
    simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    simp_rw [ih]
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    rfl

theorem forwardMultiPolyEnd_matrix_eq_transpose {L N : ℕ} (h0 : Hap L)
    (Q : Matrix (MultiState L N) (MultiState L N) ℝ) :
    LinearMap.toMatrix (multiStateBasis L N h0) (multiStateBasis L N h0)
      (forwardMultiPolyEnd h0 Q) = Qᵀ := by
  ext s' s
  rw [LinearMap.toMatrix_apply, forwardMultiPolyEnd, Module.Basis.constr_basis, map_sum]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero, Matrix.transpose_apply]
  rw [Finset.sum_ite_eq']
  simp

/-- Source: birkner_blath_eldon2013, sec. 2. -/
theorem lambdaMultilocusARG_iterated_duality (L N : ℕ) (Λ : Measure ℝ) [IsFiniteMeasure Λ]
    (ρ : Fin (L - 1) → ℝ) (h0 : Hap L) (k : ℕ) (s : MultiState L N) (x : SimplexMulti L) :
    (forwardMultiPolyEnd h0 (lambdaMultilocusARGMatrix L N Λ ρ)
        (multiStateBasis L N h0 s)).val x =
        forwardLambdaMultilocusARGGen Λ ρ (multiStatePoly h0 s) x.1 ∧
      ((forwardMultiPolyEnd h0 (lambdaMultilocusARGMatrix L N Λ ρ) ^ k)
          (multiStateBasis L N h0 s)).val x =
        (((lambdaMultilocusARGMatrix L N Λ ρ) ^ k) *ᵥ fun s' => multiStateH h0 s' x.1) s :=
  ⟨by rw [forwardMultiPolyEnd_basis, lambdaMultilocusARGMatrix_duality L N Λ ρ h0 s x.2.2],
    forwardMultiPolyEnd_pow_basis h0 (lambdaMultilocusARGMatrix L N Λ ρ) k s x⟩

/-- Source: birkner_blath_eldon2013, sec. 2. -/
theorem xiMultilocusARG_iterated_duality {r : ℕ} (L N : ℕ) (Ξ : Measure (Fin r → ℝ))
    [IsFiniteMeasure Ξ] (ρ : Fin (L - 1) → ℝ) (h0 : Hap L) (k : ℕ) (s : MultiState L N)
    (x : SimplexMulti L) :
    (forwardMultiPolyEnd h0 (xiMultilocusARGMatrix L N Ξ ρ)
        (multiStateBasis L N h0 s)).val x =
        forwardXiMultilocusARGGen Ξ ρ (multiStatePoly h0 s) x.1 ∧
      ((forwardMultiPolyEnd h0 (xiMultilocusARGMatrix L N Ξ ρ) ^ k)
          (multiStateBasis L N h0 s)).val x =
        (((xiMultilocusARGMatrix L N Ξ ρ) ^ k) *ᵥ fun s' => multiStateH h0 s' x.1) s :=
  ⟨by rw [forwardMultiPolyEnd_basis, xiMultilocusARGMatrix_duality L N Ξ ρ h0 s x.2.2],
    forwardMultiPolyEnd_pow_basis h0 (xiMultilocusARGMatrix L N Ξ ρ) k s x⟩

theorem matrix_exp_semigroup_duality_multi {L N : ℕ} (h0 : Hap L)
    (Q : Matrix (MultiState L N) (MultiState L N) ℝ) (t : ℝ) (s : MultiState L N)
    (x : Hap L → ℝ) :
    evalMultiMomentCoord h0 x (NormedSpace.exp (t • Qᵀ) *ᵥ Pi.single s 1) =
      (NormedSpace.exp (t • Q) *ᵥ fun s' => multiStateH h0 s' x) s := by
  unfold evalMultiMomentCoord
  rw [← Matrix.transpose_smul, Matrix.exp_transpose]
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.single_apply, mul_ite, mul_one,
    mul_zero, sum_ite_eq', mem_univ, ite_true]

/-- Source: birkner_blath_eldon2013, sec. 2. -/
theorem lambdaMultilocusARG_semigroup_duality (L N : ℕ) (Λ : Measure ℝ) [IsFiniteMeasure Λ]
    (ρ : Fin (L - 1) → ℝ) (hρ : ∀ k, 0 ≤ ρ k) (h0 : Hap L) (t : ℝ) (s : MultiState L N)
    (x : SimplexMulti L) :
    let M := LinearMap.toMatrix (multiStateBasis L N h0) (multiStateBasis L N h0)
      (forwardMultiPolyEnd h0 (lambdaMultilocusARGMatrix L N Λ ρ))
    evalMultiMomentCoord h0 x.1 (NormedSpace.exp (t • M) *ᵥ Pi.single s 1) =
      ((lambdaMultilocusARGChain L N Λ ρ hρ).semigroup t *ᵥ
        fun s' => multiStateH h0 s' x.1) s := by
  dsimp only
  rw [forwardMultiPolyEnd_matrix_eq_transpose]
  exact matrix_exp_semigroup_duality_multi h0 (lambdaMultilocusARGMatrix L N Λ ρ) t s x.1

/-- Source: birkner_blath_eldon2013, sec. 2. -/
theorem xiMultilocusARG_semigroup_duality {r : ℕ} (L N : ℕ) (Ξ : Measure (Fin r → ℝ))
    [IsFiniteMeasure Ξ] (ρ : Fin (L - 1) → ℝ) (hρ : ∀ k, 0 ≤ ρ k) (h0 : Hap L) (t : ℝ)
    (s : MultiState L N) (x : SimplexMulti L) :
    let M := LinearMap.toMatrix (multiStateBasis L N h0) (multiStateBasis L N h0)
      (forwardMultiPolyEnd h0 (xiMultilocusARGMatrix L N Ξ ρ))
    evalMultiMomentCoord h0 x.1 (NormedSpace.exp (t • M) *ᵥ Pi.single s 1) =
      ((xiMultilocusARGChain L N Ξ ρ hρ).semigroup t *ᵥ
        fun s' => multiStateH h0 s' x.1) s := by
  dsimp only
  rw [forwardMultiPolyEnd_matrix_eq_transpose]
  exact matrix_exp_semigroup_duality_multi h0 (xiMultilocusARGMatrix L N Ξ ρ) t s x.1

def fullMask3 : ActiveMask 3 :=
  ⟨fun _ => true, ⟨0, rfl⟩⟩

def threeLocusFullState : MultiState 3 1 where
  counts m := if m = fullMask3 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  locus_bound i := by
    have h : (∑ m : ActiveMask 3,
        if m.1 i then (if m = fullMask3 then (1 : ℕ) else 0) else 0) ≤ 1 := by
      rw [Finset.sum_eq_single fullMask3]
      · simp [fullMask3]
      · intro m _ hne; simp [hne]
      · intro habs; exact absurd (mem_univ fullMask3) habs
    simpa [apply_ite Fin.val] using h

theorem threeLocusFullState_canSplit (k : Fin 2) : canSplitAt k fullMask3 := by
  fin_cases k
  · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
  · exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩

theorem threeLocusFullState_count_pos : 0 < (threeLocusFullState.counts fullMask3).val := by
  simp [threeLocusFullState]

def threeLocusSplit0State : MultiState 3 1 :=
  splitMultiState threeLocusFullState fullMask3 0
    threeLocusFullState_count_pos (threeLocusFullState_canSplit 0)

def threeLocusSplit1State : MultiState 3 1 :=
  splitMultiState threeLocusFullState fullMask3 1
    threeLocusFullState_count_pos (threeLocusFullState_canSplit 1)

private theorem threeLocusFullState_total : threeLocusFullState.total = 1 := by
  unfold MultiState.total threeLocusFullState
  dsimp only
  rw [Finset.sum_eq_single fullMask3]
  · simp
  · intro m _ hne; simp [hne]
  · intro habs; exact absurd (mem_univ fullMask3) habs

private theorem threeLocusSplit0_ne_full : threeLocusSplit0State ≠ threeLocusFullState := by
  intro h
  have hc := congrArg (fun s : MultiState 3 1 => (s.counts fullMask3).val) h
  have h1 : (threeLocusFullState.counts fullMask3).val = 1 := by simp [threeLocusFullState]
  have h0 : (threeLocusSplit0State.counts fullMask3).val = 0 := by
    unfold threeLocusSplit0State splitMultiState
    dsimp only
    have hL : (⟨maskLeft 0 fullMask3.1, (threeLocusFullState_canSplit 0).1⟩ : ActiveMask 3) ≠
        fullMask3 := by
      intro heq
      have := congrArg (fun m : ActiveMask 3 => m.1 1) heq
      simp [maskLeft, fullMask3] at this
    have hR : (⟨maskRight 0 fullMask3.1, (threeLocusFullState_canSplit 0).2⟩ : ActiveMask 3) ≠
        fullMask3 := by
      intro heq
      have := congrArg (fun m : ActiveMask 3 => m.1 0) heq
      simp [maskRight, fullMask3] at this
    simp [threeLocusFullState, hL.symm, hR.symm]
  omega

private theorem threeLocusSplit1_ne_full : threeLocusSplit1State ≠ threeLocusFullState := by
  intro h
  have hc := congrArg (fun s : MultiState 3 1 => (s.counts fullMask3).val) h
  have h1 : (threeLocusFullState.counts fullMask3).val = 1 := by simp [threeLocusFullState]
  have h0 : (threeLocusSplit1State.counts fullMask3).val = 0 := by
    unfold threeLocusSplit1State splitMultiState
    dsimp only
    have hL : (⟨maskLeft 1 fullMask3.1, (threeLocusFullState_canSplit 1).1⟩ : ActiveMask 3) ≠
        fullMask3 := by
      intro heq
      have := congrArg (fun m : ActiveMask 3 => m.1 2) heq
      simp [maskLeft, fullMask3] at this
    have hR : (⟨maskRight 1 fullMask3.1, (threeLocusFullState_canSplit 1).2⟩ : ActiveMask 3) ≠
        fullMask3 := by
      intro heq
      have := congrArg (fun m : ActiveMask 3 => m.1 0) heq
      simp [maskRight, fullMask3] at this
    simp [threeLocusFullState, hL.symm, hR.symm]
  omega

private theorem threeLocusSplit0_ne_split1 : threeLocusSplit0State ≠ threeLocusSplit1State := by
  intro h
  let m0L : ActiveMask 3 := ⟨maskLeft 0 fullMask3.1, (threeLocusFullState_canSplit 0).1⟩
  have hc := congrArg (fun s : MultiState 3 1 => (s.counts m0L).val) h
  have hm0L_ne_full : m0L ≠ fullMask3 := by
    intro heq
    have := congrArg (fun m : ActiveMask 3 => m.1 1) heq
    simp [m0L, maskLeft, fullMask3] at this
  have hm0L_ne_0R : m0L ≠ ⟨maskRight 0 fullMask3.1, (threeLocusFullState_canSplit 0).2⟩ := by
    intro heq
    have := congrArg (fun m : ActiveMask 3 => m.1 0) heq
    simp [m0L, maskLeft, maskRight, fullMask3] at this
  have hm0L_ne_1L : m0L ≠ ⟨maskLeft 1 fullMask3.1, (threeLocusFullState_canSplit 1).1⟩ := by
    intro heq
    have := congrArg (fun m : ActiveMask 3 => m.1 1) heq
    simp [m0L, maskLeft, fullMask3] at this
  have hm0L_ne_1R : m0L ≠ ⟨maskRight 1 fullMask3.1, (threeLocusFullState_canSplit 1).2⟩ := by
    intro heq
    have := congrArg (fun m : ActiveMask 3 => m.1 0) heq
    simp [m0L, maskLeft, maskRight, fullMask3] at this
  have h0 : (threeLocusSplit0State.counts m0L).val = 1 := by
    unfold threeLocusSplit0State splitMultiState
    dsimp only
    simp [threeLocusFullState, hm0L_ne_full, hm0L_ne_0R, m0L]
  have h1 : (threeLocusSplit1State.counts m0L).val = 0 := by
    unfold threeLocusSplit1State splitMultiState
    dsimp only
    simp [threeLocusFullState, hm0L_ne_full, hm0L_ne_1L, hm0L_ne_1R]
  omega

private theorem recombSum_threeLocusFull (ρ : Fin 2 → ℝ) (s' : MultiState 3 1) :
    (∑ k : Fin 2, ∑ m : ActiveMask 3,
      if hm : 0 < (threeLocusFullState.counts m).val ∧ canSplitAt k m then
        jumpRow threeLocusFullState (splitMultiState threeLocusFullState m k hm.1 hm.2)
          (((threeLocusFullState.counts m).val : ℝ) * ρ k) s'
      else 0) =
    jumpRow threeLocusFullState threeLocusSplit0State (ρ 0) s' +
      jumpRow threeLocusFullState threeLocusSplit1State (ρ 1) s' := by
  rw [Fin.sum_univ_two]
  congr 1
  · rw [Finset.sum_eq_single fullMask3]
    · rw [dite_eq_left ⟨threeLocusFullState_count_pos, threeLocusFullState_canSplit 0⟩]
      simp [threeLocusSplit0State, threeLocusFullState]
    · intro m _ hne
      have h0 : ¬ (0 < (threeLocusFullState.counts m).val ∧ canSplitAt 0 m) := by
        simp [threeLocusFullState, hne]
      rw [dite_eq_right h0]
    · intro habs; exact absurd (mem_univ fullMask3) habs
  · rw [Finset.sum_eq_single fullMask3]
    · rw [dite_eq_left ⟨threeLocusFullState_count_pos, threeLocusFullState_canSplit 1⟩]
      simp [threeLocusSplit1State, threeLocusFullState]
    · intro m _ hne
      have h0 : ¬ (0 < (threeLocusFullState.counts m).val ∧ canSplitAt 1 m) := by
        simp [threeLocusFullState, hne]
      rw [dite_eq_right h0]
    · intro habs; exact absurd (mem_univ fullMask3) habs

theorem lambdaMultilocusARGMatrix_threeLocus_splits (Λ : Measure ℝ) (ρ : Fin 2 → ℝ) :
    lambdaMultilocusARGMatrix 3 1 Λ ρ threeLocusFullState threeLocusSplit0State = ρ 0 ∧
      lambdaMultilocusARGMatrix 3 1 Λ ρ threeLocusFullState threeLocusSplit1State = ρ 1 := by
  have hfilt :
      (univ.filter (fun S : Finset (Fin threeLocusFullState.total) => 2 ≤ S.card)) = ∅ := by
    ext S
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_le]
    have hcard : S.card ≤ threeLocusFullState.total :=
      (card_le_univ S).trans_eq (Fintype.card_fin _)
    have htot := threeLocusFullState_total
    omega
  constructor
  · unfold lambdaMultilocusARGMatrix
    rw [hfilt, sum_empty, zero_add, recombSum_threeLocusFull]
    unfold jumpRow
    rw [ite_eq_left rfl, ite_eq_right threeLocusSplit0_ne_full,
      ite_eq_right threeLocusSplit0_ne_split1]
    ring
  · unfold lambdaMultilocusARGMatrix
    rw [hfilt, sum_empty, zero_add, recombSum_threeLocusFull]
    unfold jumpRow
    rw [ite_eq_right threeLocusSplit0_ne_split1.symm, ite_eq_right threeLocusSplit1_ne_full,
      ite_eq_left rfl]
    ring

theorem xiMultilocusARGMatrix_threeLocus_splits {r : ℕ} (Ξ : Measure (Fin r → ℝ))
    (ρ : Fin 2 → ℝ) :
    xiMultilocusARGMatrix 3 1 Ξ ρ threeLocusFullState threeLocusSplit0State = ρ 0 ∧
      xiMultilocusARGMatrix 3 1 Ξ ρ threeLocusFullState threeLocusSplit1State = ρ 1 := by
  have hfilt2 :
      (univ.filter (fun S : Finset (Fin threeLocusFullState.total) => S.card = 2)) = ∅ := by
    ext S
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    have hcard : S.card ≤ threeLocusFullState.total :=
      (card_le_univ S).trans_eq (Fintype.card_fin _)
    have htot := threeLocusFullState_total
    omega
  have hfiltXi :
      (univ.filter
        (fun a : Fin threeLocusFullState.total → Option (Fin r) => isMerging a)) = ∅ := by
    ext a
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    rintro ⟨j, hj⟩
    have hcard : (recBlockOf a j).card ≤ threeLocusFullState.total :=
      (card_le_univ _).trans_eq (Fintype.card_fin _)
    have htot := threeLocusFullState_total
    omega
  constructor
  · unfold xiMultilocusARGMatrix
    rw [hfilt2, hfiltXi, sum_empty, sum_empty, mul_zero, zero_add, zero_add,
      recombSum_threeLocusFull]
    unfold jumpRow
    rw [ite_eq_left rfl, ite_eq_right threeLocusSplit0_ne_full,
      ite_eq_right threeLocusSplit0_ne_split1]
    ring
  · unfold xiMultilocusARGMatrix
    rw [hfilt2, hfiltXi, sum_empty, sum_empty, mul_zero, zero_add, zero_add,
      recombSum_threeLocusFull]
    unfold jumpRow
    rw [ite_eq_right threeLocusSplit0_ne_split1.symm, ite_eq_right threeLocusSplit1_ne_full,
      ite_eq_left rfl]
    ring

/-- Source: birkner_blath_eldon2013, sec. 2. -/
theorem witness_threeLocus_dirac_lambdaARG {p : ℝ} {ρ : Fin 2 → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hρ0 : 0 < ρ 0) (hρ1 : 0 < ρ 1) :
    IsFiniteMeasure (Measure.dirac p) ∧
      lambdaRate (Measure.dirac p) 3 3 = p ∧
      0 < lambdaRate (Measure.dirac p) 3 3 ∧
      lambdaRate (Measure.dirac p) 3 3 ≠ lambdaRate (Measure.dirac 0) 3 3 ∧
      (∀ {n : ℕ} (η : Fin n → LineageMulti 3) {x : Hap 3 → ℝ}, ∑ h, x h = 1 →
        forwardLambdaMultilocusARGGen (Measure.dirac p) ρ (configPolyMulti η) x =
          backwardLambdaMultilocusARGGen (Measure.dirac p) ρ η x) ∧
      lambdaMultilocusARGMatrix 3 1 (Measure.dirac p) ρ
        threeLocusFullState threeLocusSplit0State = ρ 0 ∧
      0 < lambdaMultilocusARGMatrix 3 1 (Measure.dirac p) ρ
        threeLocusFullState threeLocusSplit0State ∧
      lambdaMultilocusARGMatrix 3 1 (Measure.dirac p) ρ
        threeLocusFullState threeLocusSplit1State = ρ 1 ∧
      0 < lambdaMultilocusARGMatrix 3 1 (Measure.dirac p) ρ
        threeLocusFullState threeLocusSplit1State := by
  have hmem : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1.le⟩
  have hrate : lambdaRate (Measure.dirac p) 3 3 = p := by
    unfold lambdaRate
    rw [setIntegral_dirac]
    simp [hmem]
  have hking : lambdaRate (Measure.dirac 0) 3 3 = 0 :=
    lambdaRate_dirac_zero_of_three_le 3 (by omega)
  have ⟨hs0, hs1⟩ := lambdaMultilocusARGMatrix_threeLocus_splits (Measure.dirac p) ρ
  refine ⟨inferInstance, hrate, hrate.symm ▸ hp0, ?_, ?_, hs0, hs0.symm ▸ hρ0, hs1, hs1.symm ▸ hρ1⟩
  · rw [hrate, hking]; exact ne_of_gt hp0
  · intro n η x hx
    exact lambdaMultilocusARG_generator_duality (Measure.dirac p) ρ η hx

/-- Source: birkner_blath_eldon2013, sec. 2; bolthausen_sznitman1998, Prop. 1.3. -/
theorem witness_threeLocus_bolthausenSznitman_lambdaARG {ρ : Fin 2 → ℝ}
    (hρ0 : 0 < ρ 0) (hρ1 : 0 < ρ 1) :
    let Λ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    IsFiniteMeasure Λ ∧
      0 < Λ (Set.Ioc (0 : ℝ) 1) ∧
      lambdaRate Λ 3 3 = 1 / 2 ∧
      0 < lambdaRate Λ 3 3 ∧
      lambdaRate Λ 3 3 ≠ lambdaRate (Measure.dirac 0) 3 3 ∧
      (0 < ρ 0 ∧ 0 < ρ 1) ∧
      (∀ {n : ℕ} (η : Fin n → LineageMulti 3) {x : Hap 3 → ℝ}, ∑ h, x h = 1 →
        forwardLambdaMultilocusARGGen Λ ρ (configPolyMulti η) x =
          backwardLambdaMultilocusARGGen Λ ρ η x) ∧
      lambdaMultilocusARGMatrix 3 1 Λ ρ threeLocusFullState threeLocusSplit0State = ρ 0 ∧
      0 < lambdaMultilocusARGMatrix 3 1 Λ ρ threeLocusFullState threeLocusSplit0State ∧
      lambdaMultilocusARGMatrix 3 1 Λ ρ threeLocusFullState threeLocusSplit1State = ρ 1 ∧
      0 < lambdaMultilocusARGMatrix 3 1 Λ ρ threeLocusFullState threeLocusSplit1State := by
  dsimp only
  set Λ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hfin : IsFiniteMeasure Λ := by
    refine ⟨?_⟩
    simp [Λ, Real.volume_Icc]
  have hpos_meas : 0 < Λ (Set.Ioc (0 : ℝ) 1) := by
    rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr Set.Ioc_subset_Icc_self,
      Real.volume_Ioc]
    norm_num
  have hrate : lambdaRate Λ 3 3 = 1 / 2 := by
    rw [lambdaRate_lebesgue (by omega) (by omega)]
    norm_num [Nat.factorial]
  have hking : lambdaRate (Measure.dirac 0) 3 3 = 0 :=
    lambdaRate_dirac_zero_of_three_le 3 (by omega)
  have ⟨hs0, hs1⟩ := lambdaMultilocusARGMatrix_threeLocus_splits Λ ρ
  refine ⟨hfin, hpos_meas, hrate, by linarith, ?_, ⟨hρ0, hρ1⟩, ?_,
    hs0, hs0.symm ▸ hρ0, hs1, hs1.symm ▸ hρ1⟩
  · rw [hrate, hking]; norm_num
  · intro n η x hx
    exact @lambdaMultilocusARG_generator_duality 3 Λ hfin ρ n η x hx

/-- Source: birkner_blath_eldon2013, sec. 2. -/
theorem witness_threeLocus_simultaneous_two_two_xiARG {p₁ p₂ : ℝ} {ρ : Fin 2 → ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hsum : p₁ + p₂ ≤ 1) (hρ0 : 0 < ρ 0) (hρ1 : 0 < ρ 1) :
    let u : Fin 2 → ℝ := ![p₁, p₂]
    let a : Fin 4 → Option (Fin 2) := ![some 0, some 0, some 1, some 1]
    u ∈ PaintboxSimplexPos 2 ∧
      isMerging a ∧
      xiAssignRate (Measure.dirac u) a = p₁ ^ 2 * p₂ ^ 2 / (p₁ ^ 2 + p₂ ^ 2) ∧
      0 < xiAssignRate (Measure.dirac u) a ∧
      (0 < ρ 0 ∧ 0 < ρ 1) ∧
      (∀ {n : ℕ} (η : Fin n → LineageMulti 3) {x : Hap 3 → ℝ}, ∑ h, x h = 1 →
        forwardXiMultilocusARGGen (Measure.dirac u) ρ (configPolyMulti η) x =
          backwardXiMultilocusARGGen (Measure.dirac u) ρ η x) ∧
      xiMultilocusARGMatrix 3 1 (Measure.dirac u) ρ
        threeLocusFullState threeLocusSplit0State = ρ 0 ∧
      0 < xiMultilocusARGMatrix 3 1 (Measure.dirac u) ρ
        threeLocusFullState threeLocusSplit0State ∧
      xiMultilocusARGMatrix 3 1 (Measure.dirac u) ρ
        threeLocusFullState threeLocusSplit1State = ρ 1 ∧
      0 < xiMultilocusARGMatrix 3 1 (Measure.dirac u) ρ
        threeLocusFullState threeLocusSplit1State := by
  dsimp only
  set u : Fin 2 → ℝ := ![p₁, p₂]
  set a : Fin 4 → Option (Fin 2) := ![some 0, some 0, some 1, some 1]
  have hcm : collisionMass u = p₁ ^ 2 + p₂ ^ 2 := by
    simp [collisionMass, u, Fin.sum_univ_two]
  have hu : u ∈ PaintboxSimplexPos 2 := by
    refine ⟨fun j => ?_, ?_, ?_⟩
    · fin_cases j <;> simp [u, hp₁.le, hp₂.le]
    · simpa [u, Fin.sum_univ_two] using hsum
    · rw [hcm]; positivity
  have ha : isMerging a := by
    refine ⟨0, ?_⟩
    have h0 : (0 : Fin 4) ∈ recBlockOf a 0 := by simp [recBlockOf, a]
    have h1 : (1 : Fin 4) ∈ recBlockOf a 0 := by simp [recBlockOf, a]
    have hsub : ({0, 1} : Finset (Fin 4)) ⊆ recBlockOf a 0 := by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    exact (by decide : 2 ≤ ({0, 1} : Finset (Fin 4)).card).trans (card_le_card hsub)
  have hrate : xiAssignRate (Measure.dirac u) a = p₁ ^ 2 * p₂ ^ 2 / (p₁ ^ 2 + p₂ ^ 2) := by
    unfold xiAssignRate
    classical
    rw [setIntegral_dirac, ite_eq_left hu]
    simp only [Fin.prod_univ_four, a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      paintboxWeight, u, hcm]
    ring
  have ⟨hs0, hs1⟩ := xiMultilocusARGMatrix_threeLocus_splits (Measure.dirac u) ρ
  refine ⟨hu, ha, hrate, ?_, ⟨hρ0, hρ1⟩, ?_, hs0, hs0.symm ▸ hρ0, hs1, hs1.symm ▸ hρ1⟩
  · rw [hrate]; positivity
  · intro n η x hx
    exact xiMultilocusARG_generator_duality (Measure.dirac u) ρ η hx

end Rhone.Coalescent.LambdaXiMultilocus

end
