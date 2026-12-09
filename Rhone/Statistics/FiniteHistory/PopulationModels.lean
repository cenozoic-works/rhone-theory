/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.FiniteHistory.ScoreMartingale
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Stochastic population models instantiating the finite-history and `A3Model` frameworks -/

@[expose] public section

namespace Rhone.Statistics.FiniteHistory.PopulationModels

open Finset Rhone.Probability.FiniteDivergence Rhone.Probability.Fisher
open Rhone.Statistics.FiniteHistory
open scoped BigOperators

def countTrue {n : ℕ} (g : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => g i = true).card

noncomputable def alleleFreq {n : ℕ} (g : Fin n → Bool) : ℝ :=
  (countTrue g : ℝ) / (n : ℝ)

theorem countTrue_le {n : ℕ} (g : Fin n → Bool) : countTrue g ≤ n := by
  simpa [countTrue, Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => g i = true)

theorem countTrue_cast_eq_sum {n : ℕ} (g : Fin n → Bool) :
    (countTrue g : ℝ) = ∑ i : Fin n, if g i then (1 : ℝ) else 0 := by
  unfold countTrue
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  cases g i <;> simp

theorem alleleFreq_nonneg {n : ℕ} (g : Fin n → Bool) : 0 ≤ alleleFreq g :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem alleleFreq_le_one {n : ℕ} (hn : 0 < n) (g : Fin n → Bool) : alleleFreq g ≤ 1 := by
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact (div_le_one hnPos).mpr (Nat.cast_le.mpr (countTrue_le g))

noncomputable def bernoulliLaw (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FiniteLaw Bool where
  mass b := if b then p else 1 - p
  nonneg b := by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  total := by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    ring

noncomputable def wfSelFreq (s p : ℝ) : ℝ :=
  Real.exp s * p / (Real.exp s * p + (1 - p))

theorem wfSelDenom_pos (s : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < Real.exp s * p + (1 - p) := by
  rcases hp0.eq_or_lt with rfl | hpos
  · simp
  · have hexp : 0 < Real.exp s := Real.exp_pos s
    have h1 : 0 < Real.exp s * p := mul_pos hexp hpos
    linarith

theorem wfSelFreq_bounds (s : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ wfSelFreq s p ∧ wfSelFreq s p ≤ 1 := by
  have hden : 0 < Real.exp s * p + (1 - p) := wfSelDenom_pos s hp0 hp1
  have hnum : 0 ≤ Real.exp s * p := mul_nonneg (Real.exp_pos s).le hp0
  refine ⟨div_nonneg hnum hden.le, (div_le_one hden).mpr (by linarith)⟩

theorem one_sub_wfSelFreq (s : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - wfSelFreq s p = (1 - p) / (Real.exp s * p + (1 - p)) := by
  have hden : Real.exp s * p + (1 - p) ≠ 0 := (wfSelDenom_pos s hp0 hp1).ne'
  unfold wfSelFreq
  field_simp [hden]
  ring

noncomputable def wfSelectedStep {H : Type} [Fintype H] [DecidableEq H]
    (nPrev nNext : ℕ) (hnPrev : 0 < nPrev) (extract : H → (Fin nPrev → Bool)) :
    StepKernel ℝ H where
  Rec := Bool
  census _ := nNext
  neutralNewborn h _ := bernoulliLaw (alleleFreq (extract h))
    (alleleFreq_nonneg _) (alleleFreq_le_one hnPrev _)
  weight s _ _ b := if b then Real.exp s else 1
  weight_nonneg s _ _ b := by
    cases b
    · simp
    · simpa using (Real.exp_pos s).le
  normalizer_pos s h := by
    rw [stepNormalizer_indep_eq_prod]
    refine Finset.prod_pos fun _ _ => ?_
    simp only [Fintype.sum_bool, bernoulliLaw, ↓reduceIte, Bool.false_eq_true, one_mul]
    exact wfSelDenom_pos s (alleleFreq_nonneg _) (alleleFreq_le_one hnPrev _)

theorem wfSelectedStep_isSmoothPosAt {H : Type} [Fintype H] [DecidableEq H]
    (nPrev nNext : ℕ) (hnPrev : 0 < nPrev) (extract : H → (Fin nPrev → Bool)) (s : ℝ) :
    (wfSelectedStep nPrev nNext hnPrev extract).IsSmoothPosAt s := by
  intro _ _ b
  cases b
  · exact ⟨zero_lt_one, differentiableAt_const (1 : ℝ)⟩
  · exact ⟨Real.exp_pos s, Real.differentiableAt_exp⟩

theorem wfSelectedStep_tiltedMarginal_true {H : Type} [Fintype H] [DecidableEq H]
    (nPrev nNext : ℕ) (hnPrev : 0 < nPrev) (extract : H → (Fin nPrev → Bool))
    (s : ℝ) (h : H) (i : Fin nNext) :
    ((wfSelectedStep nPrev nNext hnPrev extract).tiltedMarginal s h i).mass true =
      wfSelFreq s (alleleFreq (extract h)) := by
  change (Real.exp s * alleleFreq (extract h)) /
      (∑ b : Bool, (if b then Real.exp s else 1) *
        (if b then alleleFreq (extract h) else 1 - alleleFreq (extract h))) =
    wfSelFreq s (alleleFreq (extract h))
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul]
  rfl

theorem wfSelectedStep_tiltedMarginal_false {H : Type} [Fintype H] [DecidableEq H]
    (nPrev nNext : ℕ) (hnPrev : 0 < nPrev) (extract : H → (Fin nPrev → Bool))
    (s : ℝ) (h : H) (i : Fin nNext) :
    ((wfSelectedStep nPrev nNext hnPrev extract).tiltedMarginal s h i).mass false =
      1 - wfSelFreq s (alleleFreq (extract h)) := by
  change (1 * (1 - alleleFreq (extract h))) /
      (∑ b : Bool, (if b then Real.exp s else 1) *
        (if b then alleleFreq (extract h) else 1 - alleleFreq (extract h))) =
    1 - wfSelFreq s (alleleFreq (extract h))
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul]
  exact (one_sub_wfSelFreq s (alleleFreq_nonneg _) (alleleFreq_le_one hnPrev _)).symm

theorem wfSelectedStep_newbornScore {H : Type} [Fintype H] [DecidableEq H]
    (nPrev nNext : ℕ) (hnPrev : 0 < nPrev) (extract : H → (Fin nPrev → Bool))
    (s : ℝ) (h : H) (i : Fin nNext) (b : Bool) :
    (wfSelectedStep nPrev nNext hnPrev extract).newbornScore s h i b =
      if b then 1 else 0 := by
  unfold StepKernel.newbornScore wfSelectedStep
  cases b
  · have hfun : (fun u : ℝ => Real.log (if false = true then Real.exp u else 1)) =
        fun _ => (0 : ℝ) := by
      funext u; simp
    rw [hfun, deriv_const]
    rfl
  · have hfun : (fun u : ℝ => Real.log (if true = true then Real.exp u else 1)) =
        fun u => u := by
      funext u; simp
    rw [hfun, deriv_id'']
    rfl

theorem wfSelectedStep_stepScoreIncrement {H : Type} [Fintype H] [DecidableEq H]
    (nPrev nNext : ℕ) (hnPrev : 0 < nPrev) (extract : H → (Fin nPrev → Bool))
    (s : ℝ) (h : H) (g : Fin nNext → Bool) :
    (wfSelectedStep nPrev nNext hnPrev extract).stepScoreIncrement s h g =
      (countTrue g : ℝ) - (nNext : ℝ) * wfSelFreq s (alleleFreq (extract h)) := by
  change ∑ i : Fin nNext,
      ((wfSelectedStep nPrev nNext hnPrev extract).newbornScore s h i (g i) -
        ∑ c : Bool, ((wfSelectedStep nPrev nNext hnPrev extract).tiltedMarginal s h i).mass c *
          (wfSelectedStep nPrev nNext hnPrev extract).newbornScore s h i c) = _
  have hterm : ∀ i : Fin nNext,
      (wfSelectedStep nPrev nNext hnPrev extract).newbornScore s h i (g i) -
        ∑ c : Bool, ((wfSelectedStep nPrev nNext hnPrev extract).tiltedMarginal s h i).mass c *
          (wfSelectedStep nPrev nNext hnPrev extract).newbornScore s h i c =
      (if g i then (1 : ℝ) else 0) - wfSelFreq s (alleleFreq (extract h)) := by
    intro i
    simp_rw [wfSelectedStep_newbornScore, Fintype.sum_bool]
    rw [wfSelectedStep_tiltedMarginal_true]
    simp
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← countTrue_cast_eq_sum]

theorem wfSelectedStep_stepCondVar {H : Type} [Fintype H] [DecidableEq H]
    (nPrev nNext : ℕ) (hnPrev : 0 < nPrev) (extract : H → (Fin nPrev → Bool))
    (s : ℝ) (h : H) :
    (wfSelectedStep nPrev nNext hnPrev extract).stepCondVar s h =
      (nNext : ℝ) * wfSelFreq s (alleleFreq (extract h)) *
        (1 - wfSelFreq s (alleleFreq (extract h))) := by
  change ∑ i : Fin nNext,
      (∑ c : Bool, ((wfSelectedStep nPrev nNext hnPrev extract).tiltedMarginal s h i).mass c *
        ((wfSelectedStep nPrev nNext hnPrev extract).newbornScore s h i c -
          ∑ c' : Bool,
            ((wfSelectedStep nPrev nNext hnPrev extract).tiltedMarginal s h i).mass c' *
              (wfSelectedStep nPrev nNext hnPrev extract).newbornScore s h i c') ^ 2) = _
  have hterm : ∀ i : Fin nNext,
      (∑ c : Bool, ((wfSelectedStep nPrev nNext hnPrev extract).tiltedMarginal s h i).mass c *
        ((wfSelectedStep nPrev nNext hnPrev extract).newbornScore s h i c -
          ∑ c' : Bool,
            ((wfSelectedStep nPrev nNext hnPrev extract).tiltedMarginal s h i).mass c' *
              (wfSelectedStep nPrev nNext hnPrev extract).newbornScore s h i c') ^ 2) =
      wfSelFreq s (alleleFreq (extract h)) * (1 - wfSelFreq s (alleleFreq (extract h))) := by
    intro i
    simp_rw [wfSelectedStep_newbornScore, Fintype.sum_bool]
    rw [wfSelectedStep_tiltedMarginal_true, wfSelectedStep_tiltedMarginal_false]
    simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero]
    ring
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem countTrue_cast {m n : ℕ} (h : m = n) (g : Fin n → Bool) :
    countTrue (fun i : Fin m => g (i.cast h)) = countTrue g := by
  subst h
  rfl

theorem alleleFreq_cast {m n : ℕ} (h : m = n) (g : Fin n → Bool) :
    alleleFreq (fun i : Fin m => g (i.cast h)) = alleleFreq g := by
  subst h
  rfl

def censusAt (N0 : ℕ) (Nnext : ℕ → ℕ) : ℕ → ℕ
  | 0 => N0
  | k + 1 => Nnext k

theorem censusAt_pos {N0 : ℕ} {Nnext : ℕ → ℕ}
    (hN0 : 0 < N0) (hNnext : ∀ k, 0 < Nnext k) (k : ℕ) : 0 < censusAt N0 Nnext k := by
  cases k with
  | zero => exact hN0
  | succ m => exact hNnext m

def padTail {T : ℕ} (N : Fin (T + 1) → ℕ) (k : ℕ) : ℕ :=
  if h : k + 1 < T + 1 then N ⟨k + 1, h⟩ else 1

theorem padTail_pos {T : ℕ} {N : Fin (T + 1) → ℕ} (hN : ∀ t, 0 < N t) (k : ℕ) :
    0 < padTail N k := by
  unfold padTail
  split_ifs with h
  · exact hN ⟨k + 1, h⟩
  · exact Nat.zero_lt_one

theorem censusAt_padTail_eq {T : ℕ} (N : Fin (T + 1) → ℕ) (t : Fin (T + 1)) :
    censusAt (N 0) (padTail N) t.val = N t := by
  rcases t with ⟨k, hk⟩
  cases k with
  | zero => rfl
  | succ m => simp [censusAt, padTail, hk]

noncomputable def wfSelectedBundleNat (N0 : ℕ) (hN0 : 0 < N0)
    (Nnext : ℕ → ℕ) (hNnext : ∀ k, 0 < Nnext k)
    (μ0 : FiniteLaw (Fin N0 → Bool)) :
    ∀ T : ℕ, Σ' (M : FiniteHistoryModel ℝ T), Hist M → (Fin (censusAt N0 Nnext T) → Bool)
  | 0 => ⟨{ X0 := Fin N0 → Bool, μ0 := μ0 }, id⟩
  | T + 1 =>
    let bPrev := wfSelectedBundleNat N0 hN0 Nnext hNnext μ0 T
    let step := wfSelectedStep (censusAt N0 Nnext T) (Nnext T)
      (censusAt_pos hN0 hNnext T) bPrev.2
    ⟨bPrev.1.snoc step, fun ω => ω.2⟩

noncomputable def wfGenAtNat (N0 : ℕ) (hN0 : 0 < N0)
    (Nnext : ℕ → ℕ) (hNnext : ∀ k, 0 < Nnext k)
    (μ0 : FiniteLaw (Fin N0 → Bool)) :
    ∀ (T : ℕ) (t : Fin (T + 1)),
      Hist (wfSelectedBundleNat N0 hN0 Nnext hNnext μ0 T).1 →
        (Fin (censusAt N0 Nnext t.val) → Bool)
  | 0, t, ω => by
    have ht : t = 0 := Fin.eq_zero t
    subst ht
    exact ω
  | T + 1, t, ω =>
    if ht : t.val = T + 1 then
      fun i => ω.2 (i.cast (congrArg (censusAt N0 Nnext) ht))
    else
      wfGenAtNat N0 hN0 Nnext hNnext μ0 T ⟨t.val, by omega⟩ ω.1

theorem wfGenAtNat_last (N0 : ℕ) (hN0 : 0 < N0)
    (Nnext : ℕ → ℕ) (hNnext : ∀ k, 0 < Nnext k)
    (μ0 : FiniteLaw (Fin N0 → Bool)) :
    ∀ (T : ℕ) (ω : Hist (wfSelectedBundleNat N0 hN0 Nnext hNnext μ0 T).1),
      wfGenAtNat N0 hN0 Nnext hNnext μ0 T (Fin.last T) ω =
        (wfSelectedBundleNat N0 hN0 Nnext hNnext μ0 T).2 ω
  | 0, _ => rfl
  | _ + 1, _ => by
    unfold wfGenAtNat
    simp only [Fin.val_last, ↓reduceDIte, wfSelectedBundleNat]
    funext i
    rfl

theorem wfSelectedBundleNat_isSmoothPosAt (N0 : ℕ) (hN0 : 0 < N0)
    (Nnext : ℕ → ℕ) (hNnext : ∀ k, 0 < Nnext k)
    (μ0 : FiniteLaw (Fin N0 → Bool)) (s : ℝ) :
    ∀ T : ℕ, IsSmoothPosAt s (wfSelectedBundleNat N0 hN0 Nnext hNnext μ0 T).1
  | 0 => trivial
  | T + 1 =>
    ⟨wfSelectedBundleNat_isSmoothPosAt N0 hN0 Nnext hNnext μ0 s T,
      wfSelectedStep_isSmoothPosAt _ _ _ _ s⟩

theorem wfSelectedBundleNat_stepScoreAt_eq (N0 : ℕ) (hN0 : 0 < N0)
    (Nnext : ℕ → ℕ) (hNnext : ∀ k, 0 < Nnext k)
    (μ0 : FiniteLaw (Fin N0 → Bool)) (s : ℝ) :
    ∀ (T : ℕ) (t : Fin T) (ω : Hist (wfSelectedBundleNat N0 hN0 Nnext hNnext μ0 T).1),
      stepScoreAt (wfSelectedBundleNat N0 hN0 Nnext hNnext μ0 T).1 t s ω =
        (countTrue (wfGenAtNat N0 hN0 Nnext hNnext μ0 T t.succ ω) : ℝ) -
          (censusAt N0 Nnext t.succ.val : ℝ) *
            wfSelFreq s (alleleFreq (wfGenAtNat N0 hN0 Nnext hNnext μ0 T t.castSucc ω))
  | 0, t, _ => Fin.elim0 t
  | T + 1, t, ω => by
    refine Fin.lastCases ?_ ?_ t
    · have hl : stepScoreAt (wfSelectedBundleNat N0 hN0 Nnext hNnext μ0 (T + 1)).1
            (Fin.last T) s ω =
          (wfSelectedStep (censusAt N0 Nnext T) (Nnext T)
            (censusAt_pos hN0 hNnext T)
            (wfSelectedBundleNat N0 hN0 Nnext hNnext μ0 T).2).stepScoreIncrement
            s ω.1 ω.2 := by
        rcases ω with ⟨h, g⟩
        simp [wfSelectedBundleNat, FiniteHistoryModel.snoc, stepScoreAt]
      have hinc := wfSelectedStep_stepScoreIncrement (censusAt N0 Nnext T) (Nnext T)
        (censusAt_pos hN0 hNnext T)
        (wfSelectedBundleNat N0 hN0 Nnext hNnext μ0 T).2 s ω.1 ω.2
      have hsucc : countTrue (wfGenAtNat N0 hN0 Nnext hNnext μ0 (T + 1) (Fin.last T).succ ω) =
          countTrue ω.2 := by
        have hval : ((Fin.last T).succ : Fin (T + 2)).val = T + 1 := by simp
        conv_lhs => rw [wfGenAtNat.eq_2]
        simp only [hval, ↓reduceDIte]
        exact countTrue_cast _ ω.2
      have hcast : wfGenAtNat N0 hN0 Nnext hNnext μ0 (T + 1) (Fin.last T).castSucc ω =
          (wfSelectedBundleNat N0 hN0 Nnext hNnext μ0 T).2 ω.1 := by
        have hne : ((Fin.last T).castSucc : Fin (T + 2)).val ≠ T + 1 := by simp
        conv_lhs => rw [wfGenAtNat.eq_2]
        simp only [hne, ↓reduceDIte]
        exact wfGenAtNat_last N0 hN0 Nnext hNnext μ0 T ω.1
      have hval : censusAt N0 Nnext ((Fin.last T).succ : Fin (T + 2)).val = Nnext T := by
        simp [censusAt]
      rw [hl, hinc, hsucc, hcast, hval]
      rfl
    · intro r
      have hl : stepScoreAt (wfSelectedBundleNat N0 hN0 Nnext hNnext μ0 (T + 1)).1
            r.castSucc s ω =
          stepScoreAt (wfSelectedBundleNat N0 hN0 Nnext hNnext μ0 T).1 r s ω.1 := by
        rcases ω with ⟨h, g⟩
        simp [wfSelectedBundleNat, FiniteHistoryModel.snoc, stepScoreAt]
      have hne1 : (r.castSucc.succ : Fin (T + 2)).val ≠ T + 1 := by
        have := r.isLt; simp; omega
      have hne2 : (r.castSucc.castSucc : Fin (T + 2)).val ≠ T + 1 := by
        have := r.isLt; simp; omega
      have hsucc : wfGenAtNat N0 hN0 Nnext hNnext μ0 (T + 1) r.castSucc.succ ω =
          wfGenAtNat N0 hN0 Nnext hNnext μ0 T r.succ ω.1 := by
        conv_lhs => rw [wfGenAtNat.eq_2]
        simp only [hne1, ↓reduceDIte]
        rfl
      have hcast : wfGenAtNat N0 hN0 Nnext hNnext μ0 (T + 1) r.castSucc.castSucc ω =
          wfGenAtNat N0 hN0 Nnext hNnext μ0 T r.castSucc ω.1 := by
        conv_lhs => rw [wfGenAtNat.eq_2]
        simp only [hne2, ↓reduceDIte]
        rfl
      rw [hl, hsucc, hcast]
      exact wfSelectedBundleNat_stepScoreAt_eq N0 hN0 Nnext hNnext μ0 s T r ω.1

theorem wfSelectedBundleNat_stepCondVarAt_eq (N0 : ℕ) (hN0 : 0 < N0)
    (Nnext : ℕ → ℕ) (hNnext : ∀ k, 0 < Nnext k)
    (μ0 : FiniteLaw (Fin N0 → Bool)) (s : ℝ) :
    ∀ (T : ℕ) (t : Fin T) (ω : Hist (wfSelectedBundleNat N0 hN0 Nnext hNnext μ0 T).1),
      stepCondVarAt (wfSelectedBundleNat N0 hN0 Nnext hNnext μ0 T).1 t s ω =
        (censusAt N0 Nnext t.succ.val : ℝ) *
          wfSelFreq s (alleleFreq (wfGenAtNat N0 hN0 Nnext hNnext μ0 T t.castSucc ω)) *
          (1 - wfSelFreq s (alleleFreq (wfGenAtNat N0 hN0 Nnext hNnext μ0 T t.castSucc ω)))
  | 0, t, _ => Fin.elim0 t
  | T + 1, t, ω => by
    refine Fin.lastCases ?_ ?_ t
    · have hl : stepCondVarAt (wfSelectedBundleNat N0 hN0 Nnext hNnext μ0 (T + 1)).1
            (Fin.last T) s ω =
          (wfSelectedStep (censusAt N0 Nnext T) (Nnext T)
            (censusAt_pos hN0 hNnext T)
            (wfSelectedBundleNat N0 hN0 Nnext hNnext μ0 T).2).stepCondVar s ω.1 := by
        rcases ω with ⟨h, g⟩
        simp [wfSelectedBundleNat, FiniteHistoryModel.snoc, stepCondVarAt]
      have hcv := wfSelectedStep_stepCondVar (censusAt N0 Nnext T) (Nnext T)
        (censusAt_pos hN0 hNnext T)
        (wfSelectedBundleNat N0 hN0 Nnext hNnext μ0 T).2 s ω.1
      have hcast : wfGenAtNat N0 hN0 Nnext hNnext μ0 (T + 1) (Fin.last T).castSucc ω =
          (wfSelectedBundleNat N0 hN0 Nnext hNnext μ0 T).2 ω.1 := by
        have hne : ((Fin.last T).castSucc : Fin (T + 2)).val ≠ T + 1 := by simp
        conv_lhs => rw [wfGenAtNat.eq_2]
        simp only [hne, ↓reduceDIte]
        exact wfGenAtNat_last N0 hN0 Nnext hNnext μ0 T ω.1
      have hval : censusAt N0 Nnext ((Fin.last T).succ : Fin (T + 2)).val = Nnext T := by
        simp [censusAt]
      rw [hl, hcv, hcast, hval]
    · intro r
      have hl : stepCondVarAt (wfSelectedBundleNat N0 hN0 Nnext hNnext μ0 (T + 1)).1
            r.castSucc s ω =
          stepCondVarAt (wfSelectedBundleNat N0 hN0 Nnext hNnext μ0 T).1 r s ω.1 := by
        rcases ω with ⟨h, g⟩
        simp [wfSelectedBundleNat, FiniteHistoryModel.snoc, stepCondVarAt]
      have hne2 : (r.castSucc.castSucc : Fin (T + 2)).val ≠ T + 1 := by
        have := r.isLt; simp; omega
      have hcast : wfGenAtNat N0 hN0 Nnext hNnext μ0 (T + 1) r.castSucc.castSucc ω =
          wfGenAtNat N0 hN0 Nnext hNnext μ0 T r.castSucc ω.1 := by
        conv_lhs => rw [wfGenAtNat.eq_2]
        simp only [hne2, ↓reduceDIte]
        rfl
      rw [hl, hcast]
      exact wfSelectedBundleNat_stepCondVarAt_eq N0 hN0 Nnext hNnext μ0 s T r ω.1

noncomputable def wfSelectedHistoryModel (T : ℕ) (N : Fin (T + 1) → ℕ)
    (hN : ∀ t, 0 < N t) (μ0 : FiniteLaw (Fin (N 0) → Bool)) : FiniteHistoryModel ℝ T :=
  (wfSelectedBundleNat (N 0) (hN 0) (padTail N) (padTail_pos hN) μ0 T).1

noncomputable def wfGenAt (T : ℕ) (N : Fin (T + 1) → ℕ) (hN : ∀ t, 0 < N t)
    (μ0 : FiniteLaw (Fin (N 0) → Bool)) (t : Fin (T + 1))
    (ω : Hist (wfSelectedHistoryModel T N hN μ0)) : Fin (N t) → Bool :=
  fun i => wfGenAtNat (N 0) (hN 0) (padTail N) (padTail_pos hN) μ0 T t ω
    (i.cast (censusAt_padTail_eq N t).symm)

theorem wfSelectedHistoryModel_isSmoothPosAt (T : ℕ) (N : Fin (T + 1) → ℕ)
    (hN : ∀ t, 0 < N t) (μ0 : FiniteLaw (Fin (N 0) → Bool)) (s : ℝ) :
    IsSmoothPosAt s (wfSelectedHistoryModel T N hN μ0) :=
  wfSelectedBundleNat_isSmoothPosAt (N 0) (hN 0) (padTail N) (padTail_pos hN) μ0 s T

theorem wfSelected_stepScoreAt_eq (T : ℕ) (N : Fin (T + 1) → ℕ) (hN : ∀ t, 0 < N t)
    (μ0 : FiniteLaw (Fin (N 0) → Bool)) (t : Fin T) (s : ℝ)
    (ω : Hist (wfSelectedHistoryModel T N hN μ0)) :
    stepScoreAt (wfSelectedHistoryModel T N hN μ0) t s ω =
      (countTrue (wfGenAt T N hN μ0 t.succ ω) : ℝ) -
        (N t.succ : ℝ) * wfSelFreq s (alleleFreq (wfGenAt T N hN μ0 t.castSucc ω)) := by
  have h0 := wfSelectedBundleNat_stepScoreAt_eq (N 0) (hN 0) (padTail N) (padTail_pos hN)
    μ0 s T t ω
  unfold wfGenAt
  rw [countTrue_cast, alleleFreq_cast, ← censusAt_padTail_eq N t.succ]
  exact h0

theorem wfSelected_totalScore_eq (T : ℕ) (N : Fin (T + 1) → ℕ)
    (hN : ∀ t, 0 < N t) (μ0 : FiniteLaw (Fin (N 0) → Bool)) (s : ℝ)
    (ω : Hist (wfSelectedHistoryModel T N hN μ0)) :
    totalScore (wfSelectedHistoryModel T N hN μ0) s ω =
      ∑ t : Fin T,
        ((countTrue (wfGenAt T N hN μ0 t.succ ω) : ℝ) -
          (N t.succ : ℝ) * wfSelFreq s (alleleFreq (wfGenAt T N hN μ0 t.castSucc ω))) := by
  rw [totalScore_eq_sum_steps]
  exact Finset.sum_congr rfl fun t _ => wfSelected_stepScoreAt_eq T N hN μ0 t s ω

theorem wfSelected_stepCondVarAt_eq (T : ℕ) (N : Fin (T + 1) → ℕ) (hN : ∀ t, 0 < N t)
    (μ0 : FiniteLaw (Fin (N 0) → Bool)) (t : Fin T) (s : ℝ)
    (ω : Hist (wfSelectedHistoryModel T N hN μ0)) :
    stepCondVarAt (wfSelectedHistoryModel T N hN μ0) t s ω =
      (N t.succ : ℝ) * wfSelFreq s (alleleFreq (wfGenAt T N hN μ0 t.castSucc ω)) *
        (1 - wfSelFreq s (alleleFreq (wfGenAt T N hN μ0 t.castSucc ω))) := by
  have h0 := wfSelectedBundleNat_stepCondVarAt_eq (N 0) (hN 0) (padTail N) (padTail_pos hN)
    μ0 s T t ω
  unfold wfGenAt
  rw [alleleFreq_cast]
  rw [censusAt_padTail_eq] at h0
  exact h0

theorem wfSelected_likelihoodRatio_deriv (T : ℕ) (N : Fin (T + 1) → ℕ)
    (hN : ∀ t, 0 < N t) (μ0 : FiniteLaw (Fin (N 0) → Bool)) (s : ℝ)
    (ω : Hist (wfSelectedHistoryModel T N hN μ0)) :
    HasDerivAt (fun u => likelihoodRatio (wfSelectedHistoryModel T N hN μ0) u ω)
      (likelihoodRatio (wfSelectedHistoryModel T N hN μ0) s ω *
        totalScore (wfSelectedHistoryModel T N hN μ0) s ω) s :=
  hasDerivAt_likelihoodRatio (wfSelectedHistoryModel T N hN μ0) s
    (wfSelectedHistoryModel_isSmoothPosAt T N hN μ0 s) ω

theorem wfSelected_totalScore_mean_zero (T : ℕ) (N : Fin (T + 1) → ℕ)
    (hN : ∀ t, 0 < N t) (μ0 : FiniteLaw (Fin (N 0) → Bool)) (s : ℝ) :
    ∑ ω : Hist (wfSelectedHistoryModel T N hN μ0),
      (pathLawθ (wfSelectedHistoryModel T N hN μ0) s).mass ω *
        totalScore (wfSelectedHistoryModel T N hN μ0) s ω = 0 := by
  cases T with
  | zero => simp [wfSelectedHistoryModel, wfSelectedBundleNat, totalScore]
  | succ k =>
    exact (score_martingale_mean_zero
      (wfSelectedBundleNat (N 0) (hN 0) (padTail N) (padTail_pos hN) μ0 k).1
      (wfSelectedStep (censusAt (N 0) (padTail N) k) (padTail N k)
        (censusAt_pos (hN 0) (padTail_pos hN) k)
        (wfSelectedBundleNat (N 0) (hN 0) (padTail N) (padTail_pos hN) μ0 k).2)
      s (fun _ => 1)).2

theorem wfSelected_fisherScore_eq_sum_condVar (T : ℕ) (N : Fin (T + 1) → ℕ)
    (hN : ∀ t, 0 < N t) (μ0 : FiniteLaw (Fin (N 0) → Bool)) (s : ℝ) :
    fisherScore (fun u ω => (pathLawθ (wfSelectedHistoryModel T N hN μ0) u).mass ω) s =
      ∑ t : Fin T, ∑ ω : Hist (wfSelectedHistoryModel T N hN μ0),
        (pathLawθ (wfSelectedHistoryModel T N hN μ0) s).mass ω *
          ((N t.succ : ℝ) * wfSelFreq s (alleleFreq (wfGenAt T N hN μ0 t.castSucc ω)) *
            (1 - wfSelFreq s (alleleFreq (wfGenAt T N hN μ0 t.castSucc ω)))) := by
  have h := fisher_info_additive_over_generations_and_newborns
    (wfSelectedHistoryModel T N hN μ0) s
    (wfSelectedHistoryModel_isSmoothPosAt T N hN μ0 s)
  rw [h.1, h.2]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun ω _ => ?_
  rw [wfSelected_stepCondVarAt_eq]

noncomputable def wfSelectedA3Model (T : ℕ) (N : Fin (T + 1) → ℕ)
    (hN : ∀ t, 0 < N t) (μ0 : FiniteLaw (Fin (N 0) → Bool)) (s : ℝ) : A3Model Bool T where
  N := N
  N_pos := hN
  μ0 := μ0
  K _ x y := if y = x then (if x then Real.exp s else 1) else 0
  K_nonneg _ x y := by
    split_ifs
    · exact (Real.exp_pos s).le
    · exact zero_le_one
    · exact le_rfl
  K_sum_pos _ x := by
    cases x
    · simp
    · simpa using Real.exp_pos s

theorem wfSelectedA3Model_childAlleleFreq (T : ℕ) (N : Fin (T + 1) → ℕ)
    (hN : ∀ t, 0 < N t) (μ0 : FiniteLaw (Fin (N 0) → Bool)) (s : ℝ)
    (t : Fin T) (x : Fin (N t.castSucc) → Bool) :
    ∑ j : Fin (N t.castSucc),
        a3StepMass (wfSelectedA3Model T N hN μ0 s) t x (j, true) =
      wfSelFreq s (alleleFreq x) := by
  unfold a3StepMass wfSelectedA3Model
  dsimp only
  rw [← Finset.sum_div]
  have hnum : (∑ j : Fin (N t.castSucc),
      if true = x j then (if x j = true then Real.exp s else 1) else 0) =
      Real.exp s * (countTrue x : ℝ) := by
    rw [countTrue_cast_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases x j <;> simp
  have hden : (∑ j : Fin (N t.castSucc), ∑ y : Bool,
      if y = x j then (if x j = true then Real.exp s else 1) else 0) =
      Real.exp s * (countTrue x : ℝ) + ((N t.castSucc : ℝ) - (countTrue x : ℝ)) := by
    have hpt : ∀ j : Fin (N t.castSucc),
        (∑ y : Bool, if y = x j then (if x j = true then Real.exp s else 1) else 0) =
        Real.exp s * (if x j then (1 : ℝ) else 0) + (1 - if x j then (1 : ℝ) else 0) := by
      intro j
      cases x j <;> simp
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← countTrue_cast_eq_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  rw [hnum, hden]
  have hN0 : (N t.castSucc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN t.castSucc).ne'
  have hden0 : Real.exp s * alleleFreq x + (1 - alleleFreq x) ≠ 0 :=
    (wfSelDenom_pos s (alleleFreq_nonneg x) (alleleFreq_le_one (hN t.castSucc) x)).ne'
  unfold wfSelFreq alleleFreq
  field_simp [hN0, hden0]

def otherDeme (d : Fin 2) : Fin 2 :=
  if d = 0 then 1 else 0

def demeOf (Nd : ℕ) (i : Fin (2 * Nd)) : Fin 2 :=
  if i.val < Nd then 0 else 1

def islandIdx (Nd : ℕ) (d : Fin 2) (k : Fin Nd) : Fin (2 * Nd) :=
  if d = 0 then ⟨k.val, by omega⟩ else ⟨Nd + k.val, by omega⟩

def demeRoster (Nd : ℕ) (g : Fin (2 * Nd) → Bool) (d : Fin 2) : Fin Nd → Bool :=
  fun k => g (islandIdx Nd d k)

noncomputable def islandParentFreq (Nd : ℕ) (m : ℝ)
    (g : Fin (2 * Nd) → Bool) (d : Fin 2) : ℝ :=
  (1 - m) * alleleFreq (demeRoster Nd g d) + m * alleleFreq (demeRoster Nd g (otherDeme d))

theorem islandParentFreq_nonneg {Nd : ℕ} {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (g : Fin (2 * Nd) → Bool) (d : Fin 2) :
    0 ≤ islandParentFreq Nd m g d :=
  add_nonneg (mul_nonneg (by linarith) (alleleFreq_nonneg _))
    (mul_nonneg hm0 (alleleFreq_nonneg _))

theorem islandParentFreq_le_one {Nd : ℕ} (hNd : 0 < Nd) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (g : Fin (2 * Nd) → Bool) (d : Fin 2) :
    islandParentFreq Nd m g d ≤ 1 := by
  have h1 : alleleFreq (demeRoster Nd g d) ≤ 1 := alleleFreq_le_one hNd _
  have h2 : alleleFreq (demeRoster Nd g (otherDeme d)) ≤ 1 := alleleFreq_le_one hNd _
  have hm1' : 0 ≤ 1 - m := by linarith
  unfold islandParentFreq
  nlinarith

noncomputable def islandWFStep {H : Type} [Fintype H] [DecidableEq H]
    (Nd : ℕ) (hNd : 0 < Nd) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (extract : H → (Fin (2 * Nd) → Bool)) : StepKernel ℝ H where
  Rec := Bool
  census _ := 2 * Nd
  neutralNewborn h i :=
    bernoulliLaw (islandParentFreq Nd m (extract h) (demeOf Nd i))
      (islandParentFreq_nonneg hm0 hm1 _ _) (islandParentFreq_le_one hNd hm0 hm1 _ _)
  weight s _ _ b := if b then Real.exp s else 1
  weight_nonneg s _ _ b := by
    cases b
    · simp
    · simpa using (Real.exp_pos s).le
  normalizer_pos s h := by
    rw [stepNormalizer_indep_eq_prod]
    refine Finset.prod_pos fun i _ => ?_
    simp only [Fintype.sum_bool, bernoulliLaw, ↓reduceIte, Bool.false_eq_true, one_mul]
    exact wfSelDenom_pos s (islandParentFreq_nonneg hm0 hm1 _ _)
      (islandParentFreq_le_one hNd hm0 hm1 _ _)

theorem islandWFStep_isSmoothPosAt {H : Type} [Fintype H] [DecidableEq H]
    (Nd : ℕ) (hNd : 0 < Nd) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (extract : H → (Fin (2 * Nd) → Bool)) (s : ℝ) :
    (islandWFStep Nd hNd m hm0 hm1 extract).IsSmoothPosAt s := by
  intro _ _ b
  cases b
  · exact ⟨zero_lt_one, differentiableAt_const (1 : ℝ)⟩
  · exact ⟨Real.exp_pos s, Real.differentiableAt_exp⟩

theorem islandWFStep_tiltedMarginal_true {H : Type} [Fintype H] [DecidableEq H]
    (Nd : ℕ) (hNd : 0 < Nd) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (extract : H → (Fin (2 * Nd) → Bool)) (s : ℝ) (h : H) (i : Fin (2 * Nd)) :
    ((islandWFStep Nd hNd m hm0 hm1 extract).tiltedMarginal s h i).mass true =
      wfSelFreq s (islandParentFreq Nd m (extract h) (demeOf Nd i)) := by
  change (Real.exp s * islandParentFreq Nd m (extract h) (demeOf Nd i)) /
      (∑ b : Bool, (if b then Real.exp s else 1) *
        (if b then islandParentFreq Nd m (extract h) (demeOf Nd i)
         else 1 - islandParentFreq Nd m (extract h) (demeOf Nd i))) =
    wfSelFreq s (islandParentFreq Nd m (extract h) (demeOf Nd i))
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul]
  rfl

noncomputable def islandWFBundle (Nd : ℕ) (hNd : 0 < Nd) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (μ0 : FiniteLaw (Fin (2 * Nd) → Bool)) :
    ∀ (T : ℕ), Σ' (M : FiniteHistoryModel ℝ T), Hist M → (Fin (2 * Nd) → Bool)
  | 0 => ⟨{ X0 := Fin (2 * Nd) → Bool, μ0 := μ0 }, id⟩
  | T + 1 =>
    let bPrev := islandWFBundle Nd hNd m hm0 hm1 μ0 T
    ⟨bPrev.1.snoc (islandWFStep Nd hNd m hm0 hm1 bPrev.2), fun ω => ω.2⟩

noncomputable def islandWFHistoryModel (T : ℕ) (Nd : ℕ) (hNd : 0 < Nd)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (μ0 : FiniteLaw (Fin (2 * Nd) → Bool)) : FiniteHistoryModel ℝ T :=
  (islandWFBundle Nd hNd m hm0 hm1 μ0 T).1

theorem islandWFHistoryModel_isSmoothPosAt (T : ℕ) (Nd : ℕ) (hNd : 0 < Nd)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (μ0 : FiniteLaw (Fin (2 * Nd) → Bool)) (s : ℝ) :
    IsSmoothPosAt s (islandWFHistoryModel T Nd hNd m hm0 hm1 μ0) := by
  induction T with
  | zero => trivial
  | succ k ih =>
    exact ⟨ih, islandWFStep_isSmoothPosAt Nd hNd m hm0 hm1 _ s⟩

noncomputable def islandWFA3Model (T : ℕ) (Nd : ℕ) (hNd : 0 < Nd)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (μ0 : FiniteLaw (Fin (2 * Nd) → Fin 2 × Bool)) : A3Model (Fin 2 × Bool) T where
  N _ := 2 * Nd
  N_pos _ := by omega
  μ0 := μ0
  K _ x y := (if y.2 = x.2 then (1 : ℝ) else 0) * (if y.1 = x.1 then 1 - m else m)
  K_nonneg _ x y := by
    refine mul_nonneg (by split_ifs <;> norm_num) ?_
    split_ifs <;> linarith
  K_sum_pos _ x := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ d : Fin 2,
        (∑ a : Bool, (if a = x.2 then (1 : ℝ) else 0) * (if d = x.1 then 1 - m else m)) =
        if d = x.1 then 1 - m else m := fun d => by
      cases x.2 <;> simp
    simp_rw [hinner]
    rcases x with ⟨dx, ax⟩
    fin_cases dx <;> simp [Fin.sum_univ_two]

theorem islandWFA3Model_kernel_stochastic (T : ℕ) (Nd : ℕ) (hNd : 0 < Nd)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (μ0 : FiniteLaw (Fin (2 * Nd) → Fin 2 × Bool)) (t : Fin T) (x : Fin 2 × Bool) :
    ∑ y : Fin 2 × Bool, (islandWFA3Model T Nd hNd m hm0 hm1 μ0).K t x y = 1 := by
  unfold islandWFA3Model
  dsimp only
  rw [Fintype.sum_prod_type]
  have hinner : ∀ d : Fin 2,
      (∑ a : Bool, (if a = x.2 then (1 : ℝ) else 0) * (if d = x.1 then 1 - m else m)) =
      if d = x.1 then 1 - m else m := fun d => by
    cases x.2 <;> simp
  simp_rw [hinner]
  rcases x with ⟨dx, ax⟩
  fin_cases dx <;> simp [Fin.sum_univ_two]

theorem islandWFA3Model_zStep_eq_one (T : ℕ) (Nd : ℕ) (hNd : 0 < Nd)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (μ0 : FiniteLaw (Fin (2 * Nd) → Fin 2 × Bool)) (t : Fin T)
    (ω : GenHistory (Fin 2 × Bool) T (islandWFA3Model T Nd hNd m hm0 hm1 μ0).N) :
    zStep (islandWFA3Model T Nd hNd m hm0 hm1 μ0) t ω = 1 := by
  unfold zStep
  simp_rw [islandWFA3Model_kernel_stochastic]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hN0 : ((islandWFA3Model T Nd hNd m hm0 hm1 μ0).N t.castSucc : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by simp [islandWFA3Model]; omega)
  field_simp [hN0]

structure PopSampleOutcome where
  g1Coal : Bool
  g2Coal : Bool
  betweenCoal : Bool
  alleleNext : Bool
  loc1Coal : Bool
  loc2Coal : Bool
  deriving DecidableEq

def popSampleEquiv : PopSampleOutcome ≃ ((Bool × Bool) × Bool × Bool × (Bool × Bool)) where
  toFun o := ((o.g1Coal, o.g2Coal), o.betweenCoal, o.alleleNext, (o.loc1Coal, o.loc2Coal))
  invFun x :=
    { g1Coal := x.1.1
      g2Coal := x.1.2
      betweenCoal := x.2.1
      alleleNext := x.2.2.1
      loc1Coal := x.2.2.2.1
      loc2Coal := x.2.2.2.2 }
  left_inv o := by cases o; rfl
  right_inv x := by rcases x with ⟨⟨_, _⟩, _, _, ⟨_, _⟩⟩; rfl

instance : Fintype PopSampleOutcome :=
  Fintype.ofEquiv _ popSampleEquiv.symm

noncomputable def prodLaw {α β : Type*} [Fintype α] [Fintype β]
    (p : FiniteLaw α) (q : FiniteLaw β) : FiniteLaw (α × β) where
  mass x := p.mass x.1 * q.mass x.2
  nonneg x := mul_nonneg (p.nonneg x.1) (q.nonneg x.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, q.total, mul_one]
    exact p.total

noncomputable def islandParentLaw (N : ℕ) (hN : 0 < N) (m : ℝ)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (d : Fin 2) : FiniteLaw (Fin 2 × Fin N) where
  mass p := (if p.1 = d then 1 - m else m) / (N : ℝ)
  nonneg p := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    split_ifs <;> exact div_nonneg (by linarith) hNpos.le
  total := by
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [Fintype.sum_prod_type]
    fin_cases d <;> simp [Fin.sum_univ_two] <;> field_simp [hNne] <;> ring

noncomputable def twoGenParentsLaw (N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    FiniteLaw (((Fin 2 × Fin N₁) × (Fin 2 × Fin N₁)) ×
      ((Fin 2 × Fin N₂) × (Fin 2 × Fin N₂))) where
  mass x :=
    (islandParentLaw N₁ hN₁ m hm0 hm1 0).mass x.1.1 *
    (islandParentLaw N₁ hN₁ m hm0 hm1 0).mass x.1.2 *
    ((islandParentLaw N₂ hN₂ m hm0 hm1 x.1.1.1).mass x.2.1 *
     (islandParentLaw N₂ hN₂ m hm0 hm1 x.1.2.1).mass x.2.2)
  nonneg x := mul_nonneg
    (mul_nonneg ((islandParentLaw N₁ hN₁ m hm0 hm1 0).nonneg _)
      ((islandParentLaw N₁ hN₁ m hm0 hm1 0).nonneg _))
    (mul_nonneg ((islandParentLaw N₂ hN₂ m hm0 hm1 _).nonneg _)
      ((islandParentLaw N₂ hN₂ m hm0 hm1 _).nonneg _))
  total := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ p : (Fin 2 × Fin N₁) × (Fin 2 × Fin N₁),
        (∑ q : (Fin 2 × Fin N₂) × (Fin 2 × Fin N₂),
          (islandParentLaw N₁ hN₁ m hm0 hm1 0).mass p.1 *
          (islandParentLaw N₁ hN₁ m hm0 hm1 0).mass p.2 *
          ((islandParentLaw N₂ hN₂ m hm0 hm1 p.1.1).mass q.1 *
           (islandParentLaw N₂ hN₂ m hm0 hm1 p.2.1).mass q.2)) =
        (islandParentLaw N₁ hN₁ m hm0 hm1 0).mass p.1 *
        (islandParentLaw N₁ hN₁ m hm0 hm1 0).mass p.2 := fun p => by
      rw [← Finset.mul_sum]
      have hq : (∑ q : (Fin 2 × Fin N₂) × (Fin 2 × Fin N₂),
          (islandParentLaw N₂ hN₂ m hm0 hm1 p.1.1).mass q.1 *
          (islandParentLaw N₂ hN₂ m hm0 hm1 p.2.1).mass q.2) = 1 :=
        (prodLaw (islandParentLaw N₂ hN₂ m hm0 hm1 p.1.1)
          (islandParentLaw N₂ hN₂ m hm0 hm1 p.2.1)).total
      rw [hq, mul_one]
    simp_rw [hinner]
    exact (prodLaw (islandParentLaw N₁ hN₁ m hm0 hm1 0)
      (islandParentLaw N₁ hN₁ m hm0 hm1 0)).total

noncomputable def withinTwoGenLaw (N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) : FiniteLaw (Bool × Bool) :=
  push (fun x : ((Fin 2 × Fin N₁) × (Fin 2 × Fin N₁)) ×
      ((Fin 2 × Fin N₂) × (Fin 2 × Fin N₂)) =>
    (decide (x.1.1 = x.1.2), decide (x.1.1 ≠ x.1.2 ∧ x.2.1 = x.2.2)))
    (twoGenParentsLaw N₁ N₂ hN₁ hN₂ m hm0 hm1)

noncomputable def betweenOneGenLaw (N₁ : ℕ) (hN₁ : 0 < N₁)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) : FiniteLaw Bool :=
  push (fun x : (Fin 2 × Fin N₁) × (Fin 2 × Fin N₁) => decide (x.1 = x.2))
    (prodLaw (islandParentLaw N₁ hN₁ m hm0 hm1 0) (islandParentLaw N₁ hN₁ m hm0 hm1 1))

def balancedFounder : Fin 2 → Bool := fun i => decide (i = 0)

theorem balancedFounder_freq : alleleFreq balancedFounder = 1 / 2 := by
  unfold alleleFreq countTrue balancedFounder
  have hcard : (Finset.univ.filter fun i : Fin 2 => decide (i = 0) = true).card = 1 := by
    decide
  rw [hcard]
  norm_num

noncomputable def alleleOneGenLaw (s : ℝ) : FiniteLaw Bool :=
  (wfSelectedStep 2 1 (by omega) (fun _ : Unit => balancedFounder)).tiltedMarginal s ()
    (⟨0, Nat.zero_lt_one⟩ : Fin 1)

theorem alleleOneGenLaw_true (s : ℝ) :
    (alleleOneGenLaw s).mass true = Real.exp s / (Real.exp s + 1) := by
  unfold alleleOneGenLaw
  rw [wfSelectedStep_tiltedMarginal_true, balancedFounder_freq]
  unfold wfSelFreq
  have hden : Real.exp s + 1 ≠ 0 := by linarith [Real.exp_pos s]
  have hden2 : Real.exp s * (1 / 2) + (1 - 1 / 2) ≠ 0 := by linarith [Real.exp_pos s]
  field_simp [hden, hden2]
  ring

theorem within_pair_coal_sum (N : ℕ) (hN : 0 < N) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    (∑ p : (Fin 2 × Fin N) × (Fin 2 × Fin N),
      if p.1 = p.2 then
        (islandParentLaw N hN m hm0 hm1 0).mass p.1 *
        (islandParentLaw N hN m hm0 hm1 0).mass p.2
      else 0) = ((1 - m) ^ 2 + m ^ 2) / (N : ℝ) := by
  rw [Fintype.sum_prod_type]
  have hdiag : ∀ a : Fin 2 × Fin N,
      (∑ b : Fin 2 × Fin N, if a = b then
          (islandParentLaw N hN m hm0 hm1 0).mass a *
          (islandParentLaw N hN m hm0 hm1 0).mass b else 0) =
      ((islandParentLaw N hN m hm0 hm1 0).mass a) ^ 2 := fun a => by
    rw [Finset.sum_eq_single a]
    · simp [sq]
    · intro b _ hne; simp [Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_univ a) hmem
  simp_rw [hdiag]
  rw [Fintype.sum_prod_type]
  simp only [islandParentLaw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hNne]

theorem betweenOneGenLaw_true (N₁ : ℕ) (hN₁ : 0 < N₁)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    (betweenOneGenLaw N₁ hN₁ m hm0 hm1).mass true = 2 * m * (1 - m) / (N₁ : ℝ) := by
  change (∑ p : (Fin 2 × Fin N₁) × (Fin 2 × Fin N₁),
      if decide (p.1 = p.2) = true then
        (islandParentLaw N₁ hN₁ m hm0 hm1 0).mass p.1 *
        (islandParentLaw N₁ hN₁ m hm0 hm1 1).mass p.2
      else 0) = _
  rw [Fintype.sum_prod_type]
  have hdiag : ∀ a : Fin 2 × Fin N₁,
      (∑ b : Fin 2 × Fin N₁, if decide (a = b) = true then
          (islandParentLaw N₁ hN₁ m hm0 hm1 0).mass a *
          (islandParentLaw N₁ hN₁ m hm0 hm1 1).mass b else 0) =
      (islandParentLaw N₁ hN₁ m hm0 hm1 0).mass a *
      (islandParentLaw N₁ hN₁ m hm0 hm1 1).mass a := fun a => by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hne; simp [Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_univ a) hmem
  simp_rw [hdiag]
  rw [Fintype.sum_prod_type]
  simp only [islandParentLaw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fin.sum_univ_two, ↓reduceIte, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
  have hNne : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁.ne'
  field_simp [hNne]
  ring

theorem withinTwoGenLaw_coal1 (N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    (withinTwoGenLaw N₁ N₂ hN₁ hN₂ m hm0 hm1).mass (true, false) +
      (withinTwoGenLaw N₁ N₂ hN₁ hN₂ m hm0 hm1).mass (true, true) =
      ((1 - m) ^ 2 + m ^ 2) / (N₁ : ℝ) := by
  have htr : (withinTwoGenLaw N₁ N₂ hN₁ hN₂ m hm0 hm1).mass (true, true) = 0 := by
    change (∑ x, if (decide (x.1.1 = x.1.2), decide (x.1.1 ≠ x.1.2 ∧ x.2.1 = x.2.2)) =
        (true, true) then (twoGenParentsLaw N₁ N₂ hN₁ hN₂ m hm0 hm1).mass x else 0) = 0
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h : x.1.1 = x.1.2 <;> simp [h]
  rw [htr, add_zero]
  change (∑ x : ((Fin 2 × Fin N₁) × (Fin 2 × Fin N₁)) ×
      ((Fin 2 × Fin N₂) × (Fin 2 × Fin N₂)),
      if (decide (x.1.1 = x.1.2), decide (x.1.1 ≠ x.1.2 ∧ x.2.1 = x.2.2)) = (true, false) then
        (twoGenParentsLaw N₁ N₂ hN₁ hN₂ m hm0 hm1).mass x else 0) = _
  rw [Fintype.sum_prod_type]
  have hinner : ∀ p : (Fin 2 × Fin N₁) × (Fin 2 × Fin N₁),
      (∑ q : (Fin 2 × Fin N₂) × (Fin 2 × Fin N₂),
        if (decide (p.1 = p.2), decide (p.1 ≠ p.2 ∧ q.1 = q.2)) = (true, false) then
          (twoGenParentsLaw N₁ N₂ hN₁ hN₂ m hm0 hm1).mass (p, q) else 0) =
      if p.1 = p.2 then
        (islandParentLaw N₁ hN₁ m hm0 hm1 0).mass p.1 *
        (islandParentLaw N₁ hN₁ m hm0 hm1 0).mass p.2
      else 0 := fun p => by
    by_cases hp : p.1 = p.2
    · simp only [hp, decide_true, ne_eq, not_true_eq_false, false_and, decide_false, ↓reduceIte]
      unfold twoGenParentsLaw
      dsimp only
      rw [← Finset.mul_sum]
      have hq : (∑ q : (Fin 2 × Fin N₂) × (Fin 2 × Fin N₂),
          (islandParentLaw N₂ hN₂ m hm0 hm1 p.1.1).mass q.1 *
          (islandParentLaw N₂ hN₂ m hm0 hm1 p.2.1).mass q.2) = 1 :=
        (prodLaw (islandParentLaw N₂ hN₂ m hm0 hm1 p.1.1)
          (islandParentLaw N₂ hN₂ m hm0 hm1 p.2.1)).total
      rw [hq, mul_one, hp]
    · simp [hp]
  simp_rw [hinner]
  exact within_pair_coal_sum N₁ hN₁ m hm0 hm1

theorem withinTwoGenLaw_surv1 (N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    (withinTwoGenLaw N₁ N₂ hN₁ hN₂ m hm0 hm1).mass (false, false) +
      (withinTwoGenLaw N₁ N₂ hN₁ hN₂ m hm0 hm1).mass (false, true) =
      1 - ((1 - m) ^ 2 + m ^ 2) / (N₁ : ℝ) := by
  have htot := (withinTwoGenLaw N₁ N₂ hN₁ hN₂ m hm0 hm1).total
  rw [Fintype.sum_prod_type] at htot
  simp only [Fintype.sum_bool] at htot
  have hc := withinTwoGenLaw_coal1 N₁ N₂ hN₁ hN₂ m hm0 hm1
  linarith

theorem withinTwoGenLaw_surv2_panmictic (N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    (withinTwoGenLaw N₁ N₂ hN₁ hN₂ (1 / 2) (by norm_num) (by norm_num)).mass (false, false) =
      (1 - 1 / (2 * (N₁ : ℝ))) * (1 - 1 / (2 * (N₂ : ℝ))) := by
  have hmass_eq : ∀ (N : ℕ) (hN : 0 < N) (d : Fin 2) (p : Fin 2 × Fin N),
      (islandParentLaw N hN (1 / 2) (by norm_num) (by norm_num) d).mass p =
        1 / (2 * (N : ℝ)) := by
    intro N hN d p
    unfold islandParentLaw
    dsimp only
    split_ifs <;> ring
  have hneq_sum : ∀ (N : ℕ) (hN : 0 < N) (d1 d2 : Fin 2),
      (∑ q : (Fin 2 × Fin N) × (Fin 2 × Fin N),
        if q.1 ≠ q.2 then
          (islandParentLaw N hN (1 / 2) (by norm_num) (by norm_num) d1).mass q.1 *
          (islandParentLaw N hN (1 / 2) (by norm_num) (by norm_num) d2).mass q.2
        else 0) = 1 - 1 / (2 * (N : ℝ)) := by
    intro N hN d1 d2
    have hsplit : ∀ q : (Fin 2 × Fin N) × (Fin 2 × Fin N),
        (if q.1 ≠ q.2 then
          (islandParentLaw N hN (1 / 2) (by norm_num) (by norm_num) d1).mass q.1 *
          (islandParentLaw N hN (1 / 2) (by norm_num) (by norm_num) d2).mass q.2
        else 0) =
        (islandParentLaw N hN (1 / 2) (by norm_num) (by norm_num) d1).mass q.1 *
        (islandParentLaw N hN (1 / 2) (by norm_num) (by norm_num) d2).mass q.2 -
        (if q.1 = q.2 then (1 / (2 * (N : ℝ))) ^ 2 else 0) := fun q => by
      rw [hmass_eq N hN d1 q.1, hmass_eq N hN d2 q.2]
      by_cases h : q.1 = q.2 <;> simp [h, sq]
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib]
    have htot := (prodLaw
      (islandParentLaw N hN (1 / 2) (by norm_num) (by norm_num) d1)
      (islandParentLaw N hN (1 / 2) (by norm_num) (by norm_num) d2)).total
    change _ - _ = _
    rw [show (∑ q : (Fin 2 × Fin N) × (Fin 2 × Fin N),
        (islandParentLaw N hN (1 / 2) (by norm_num) (by norm_num) d1).mass q.1 *
        (islandParentLaw N hN (1 / 2) (by norm_num) (by norm_num) d2).mass q.2) = 1 from htot]
    rw [Fintype.sum_prod_type]
    have hdiag : ∀ a : Fin 2 × Fin N,
        (∑ b : Fin 2 × Fin N, if a = b then (1 / (2 * (N : ℝ))) ^ 2 else 0) =
        (1 / (2 * (N : ℝ))) ^ 2 := fun a => by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hne; simp [Ne.symm hne]
      · intro hmem; exact absurd (Finset.mem_univ a) hmem
    simp_rw [hdiag]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    push_cast
    field_simp [hNne]
  change (∑ x : ((Fin 2 × Fin N₁) × (Fin 2 × Fin N₁)) ×
      ((Fin 2 × Fin N₂) × (Fin 2 × Fin N₂)),
      if (decide (x.1.1 = x.1.2), decide (x.1.1 ≠ x.1.2 ∧ x.2.1 = x.2.2)) = (false, false) then
        (twoGenParentsLaw N₁ N₂ hN₁ hN₂ (1 / 2) (by norm_num) (by norm_num)).mass x
      else 0) = _
  rw [Fintype.sum_prod_type]
  have hinner : ∀ p : (Fin 2 × Fin N₁) × (Fin 2 × Fin N₁),
      (∑ q : (Fin 2 × Fin N₂) × (Fin 2 × Fin N₂),
        if (decide (p.1 = p.2), decide (p.1 ≠ p.2 ∧ q.1 = q.2)) = (false, false) then
          (twoGenParentsLaw N₁ N₂ hN₁ hN₂ (1 / 2) (by norm_num) (by norm_num)).mass (p, q)
        else 0) =
      (if p.1 ≠ p.2 then
        (islandParentLaw N₁ hN₁ (1 / 2) (by norm_num) (by norm_num) 0).mass p.1 *
        (islandParentLaw N₁ hN₁ (1 / 2) (by norm_num) (by norm_num) 0).mass p.2
      else 0) * (1 - 1 / (2 * (N₂ : ℝ))) := fun p => by
    by_cases hp : p.1 = p.2
    · simp [hp]
    · simp only [hp, decide_false, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
      have hcond : ∀ q : (Fin 2 × Fin N₂) × (Fin 2 × Fin N₂),
          (if (false, decide (q.1 = q.2)) = (false, false) then
            (twoGenParentsLaw N₁ N₂ hN₁ hN₂ (1 / 2) (by norm_num) (by norm_num)).mass (p, q)
          else 0) =
          ((islandParentLaw N₁ hN₁ (1 / 2) (by norm_num) (by norm_num) 0).mass p.1 *
           (islandParentLaw N₁ hN₁ (1 / 2) (by norm_num) (by norm_num) 0).mass p.2) *
          (if q.1 ≠ q.2 then
            (islandParentLaw N₂ hN₂ (1 / 2) (by norm_num) (by norm_num) p.1.1).mass q.1 *
            (islandParentLaw N₂ hN₂ (1 / 2) (by norm_num) (by norm_num) p.2.1).mass q.2
          else 0) := fun q => by
        by_cases hq : q.1 = q.2
        · simp [hq]
        · simp [hq, twoGenParentsLaw]
      simp_rw [hcond, ← Finset.mul_sum, hneq_sum N₂ hN₂ p.1.1 p.2.1]
  simp_rw [hinner, ← Finset.sum_mul, hneq_sum N₁ hN₁ 0 0]

def offspringCount {M N : ℕ} (ped : Fin M → Fin N) (j : Fin N) : ℕ :=
  (Finset.univ.filter fun i : Fin M => ped i = j).card

noncomputable def pedigreePairCoalProb {N : ℕ} (ν : Fin N → ℕ) (M : ℕ) : ℝ :=
  (∑ j : Fin N, (ν j * (ν j - 1) : ℕ) : ℝ) / ((M * (M - 1) : ℕ) : ℝ)

noncomputable def twoLociPedigreeLaw {K : ℕ} (π : FiniteLaw (Fin K))
    (c : Fin K → ℝ) (hc0 : ∀ k, 0 ≤ c k) (hc1 : ∀ k, c k ≤ 1) : FiniteLaw (Bool × Bool) :=
  mixture π (fun k =>
    prodLaw (bernoulliLaw (c k) (hc0 k) (hc1 k)) (bernoulliLaw (c k) (hc0 k) (hc1 k)))

theorem twoLociPedigreeLaw_both {K : ℕ} (π : FiniteLaw (Fin K))
    (c : Fin K → ℝ) (hc0 : ∀ k, 0 ≤ c k) (hc1 : ∀ k, c k ≤ 1) :
    (twoLociPedigreeLaw π c hc0 hc1).mass (true, true) = ∑ k : Fin K, π.mass k * (c k) ^ 2 := by
  change ∑ k : Fin K, π.mass k * (c k * c k) = _
  refine Finset.sum_congr rfl fun k _ => by ring

theorem twoLociPedigreeLaw_loc1 {K : ℕ} (π : FiniteLaw (Fin K))
    (c : Fin K → ℝ) (hc0 : ∀ k, 0 ≤ c k) (hc1 : ∀ k, c k ≤ 1) :
    (twoLociPedigreeLaw π c hc0 hc1).mass (true, true) +
      (twoLociPedigreeLaw π c hc0 hc1).mass (true, false) = ∑ k : Fin K, π.mass k * c k := by
  change (∑ k : Fin K, π.mass k * (c k * c k)) +
      (∑ k : Fin K, π.mass k * (c k * (1 - c k))) = _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem twoLociPedigreeLaw_loc2 {K : ℕ} (π : FiniteLaw (Fin K))
    (c : Fin K → ℝ) (hc0 : ∀ k, 0 ≤ c k) (hc1 : ∀ k, c k ≤ 1) :
    (twoLociPedigreeLaw π c hc0 hc1).mass (true, true) +
      (twoLociPedigreeLaw π c hc0 hc1).mass (false, true) = ∑ k : Fin K, π.mass k * c k := by
  change (∑ k : Fin K, π.mass k * (c k * c k)) +
      (∑ k : Fin K, π.mass k * ((1 - c k) * c k)) = _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

noncomputable def buildSampleLaw (Lwithin : FiniteLaw (Bool × Bool))
    (Lbetween : FiniteLaw Bool) (Lallele : FiniteLaw Bool)
    (Lloci : FiniteLaw (Bool × Bool)) : FiniteLaw PopSampleOutcome where
  mass o :=
    Lwithin.mass (o.g1Coal, o.g2Coal) *
    Lbetween.mass o.betweenCoal *
    Lallele.mass o.alleleNext *
    Lloci.mass (o.loc1Coal, o.loc2Coal)
  nonneg o := mul_nonneg (mul_nonneg (mul_nonneg (Lwithin.nonneg _) (Lbetween.nonneg _))
    (Lallele.nonneg _)) (Lloci.nonneg _)
  total := by
    have hcomp := Equiv.sum_comp popSampleEquiv.symm (fun o =>
      Lwithin.mass (o.g1Coal, o.g2Coal) *
      Lbetween.mass o.betweenCoal *
      Lallele.mass o.alleleNext *
      Lloci.mass (o.loc1Coal, o.loc2Coal))
    rw [← hcomp]
    simp only [popSampleEquiv, Equiv.coe_fn_symm_mk]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ w : Bool × Bool,
        (∑ r : Bool × Bool × (Bool × Bool),
          Lwithin.mass w * Lbetween.mass r.1 * Lallele.mass r.2.1 * Lloci.mass r.2.2) =
        Lwithin.mass w := fun w => by
      rw [Fintype.sum_prod_type]
      have h2 : ∀ b : Bool,
          (∑ s : Bool × (Bool × Bool),
            Lwithin.mass w * Lbetween.mass b * Lallele.mass s.1 * Lloci.mass s.2) =
          Lwithin.mass w * Lbetween.mass b := fun b => by
        rw [Fintype.sum_prod_type]
        have h3 : ∀ a : Bool,
            (∑ l : Bool × Bool,
              Lwithin.mass w * Lbetween.mass b * Lallele.mass a * Lloci.mass l) =
            Lwithin.mass w * Lbetween.mass b * Lallele.mass a := fun a => by
          rw [← Finset.mul_sum, Lloci.total, mul_one]
        simp_rw [h3, ← Finset.mul_sum, Lallele.total, mul_one]
      simp_rw [h2, ← Finset.mul_sum, Lbetween.total, mul_one]
    simp_rw [h1]
    exact Lwithin.total

noncomputable def probSurv1 (law : FiniteLaw PopSampleOutcome) : ℝ :=
  ∑ o : PopSampleOutcome, if o.g1Coal = false then law.mass o else 0

noncomputable def probSurv2 (law : FiniteLaw PopSampleOutcome) : ℝ :=
  ∑ o : PopSampleOutcome, if o.g1Coal = false ∧ o.g2Coal = false then law.mass o else 0

noncomputable def probWithinCoal (law : FiniteLaw PopSampleOutcome) : ℝ :=
  ∑ o : PopSampleOutcome, if o.g1Coal = true then law.mass o else 0

noncomputable def probBetweenCoal (law : FiniteLaw PopSampleOutcome) : ℝ :=
  ∑ o : PopSampleOutcome, if o.betweenCoal = true then law.mass o else 0

noncomputable def meanAlleleNext (law : FiniteLaw PopSampleOutcome) : ℝ :=
  ∑ o : PopSampleOutcome, if o.alleleNext = true then law.mass o else 0

noncomputable def probLoc1Coal (law : FiniteLaw PopSampleOutcome) : ℝ :=
  ∑ o : PopSampleOutcome, if o.loc1Coal = true then law.mass o else 0

noncomputable def probLoc2Coal (law : FiniteLaw PopSampleOutcome) : ℝ :=
  ∑ o : PopSampleOutcome, if o.loc2Coal = true then law.mass o else 0

noncomputable def probBothLociCoal (law : FiniteLaw PopSampleOutcome) : ℝ :=
  ∑ o : PopSampleOutcome, if o.loc1Coal = true ∧ o.loc2Coal = true then law.mass o else 0

private theorem sum_buildSampleLaw_within (Lwithin : FiniteLaw (Bool × Bool))
    (Lbetween Lallele : FiniteLaw Bool) (Lloci : FiniteLaw (Bool × Bool))
    (f : Bool × Bool → ℝ) :
    (∑ o : PopSampleOutcome, f (o.g1Coal, o.g2Coal) *
        (buildSampleLaw Lwithin Lbetween Lallele Lloci).mass o) =
      ∑ w : Bool × Bool, f w * Lwithin.mass w := by
  rw [← Equiv.sum_comp popSampleEquiv.symm]
  simp only [popSampleEquiv, Equiv.coe_fn_symm_mk, buildSampleLaw]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_prod_type]
  have h1 : ∀ b : Bool,
      (∑ s : Bool × (Bool × Bool), f w *
        (Lwithin.mass w * Lbetween.mass b * Lallele.mass s.1 * Lloci.mass s.2)) =
      (f w * Lwithin.mass w) * Lbetween.mass b := fun b => by
    rw [Fintype.sum_prod_type]
    have h2 : ∀ a : Bool,
        (∑ l : Bool × Bool, f w *
          (Lwithin.mass w * Lbetween.mass b * Lallele.mass a * Lloci.mass l)) =
        (f w * Lwithin.mass w * Lbetween.mass b) * Lallele.mass a := fun a => by
      have hrew : ∀ l : Bool × Bool,
          f w * (Lwithin.mass w * Lbetween.mass b * Lallele.mass a * Lloci.mass l) =
          (f w * Lwithin.mass w * Lbetween.mass b * Lallele.mass a) * Lloci.mass l :=
        fun _ => by ring
      simp_rw [hrew, ← Finset.mul_sum, Lloci.total, mul_one]
    simp_rw [h2, ← Finset.mul_sum, Lallele.total, mul_one]
  simp_rw [h1, ← Finset.mul_sum, Lbetween.total, mul_one]

private theorem sum_buildSampleLaw_between (Lwithin : FiniteLaw (Bool × Bool))
    (Lbetween Lallele : FiniteLaw Bool) (Lloci : FiniteLaw (Bool × Bool))
    (f : Bool → ℝ) :
    (∑ o : PopSampleOutcome, f o.betweenCoal *
        (buildSampleLaw Lwithin Lbetween Lallele Lloci).mass o) =
      ∑ b : Bool, f b * Lbetween.mass b := by
  rw [← Equiv.sum_comp popSampleEquiv.symm]
  simp only [popSampleEquiv, Equiv.coe_fn_symm_mk, buildSampleLaw]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ w : Bool × Bool,
      (∑ r : Bool × Bool × (Bool × Bool), f r.1 *
        (Lwithin.mass w * Lbetween.mass r.1 * Lallele.mass r.2.1 * Lloci.mass r.2.2)) =
      Lwithin.mass w * ∑ b : Bool, f b * Lbetween.mass b := fun w => by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_prod_type]
    have h2 : ∀ a : Bool,
        (∑ l : Bool × Bool, f b *
          (Lwithin.mass w * Lbetween.mass b * Lallele.mass a * Lloci.mass l)) =
        (Lwithin.mass w * (f b * Lbetween.mass b)) * Lallele.mass a := fun a => by
      have hrew : ∀ l : Bool × Bool,
          f b * (Lwithin.mass w * Lbetween.mass b * Lallele.mass a * Lloci.mass l) =
          (Lwithin.mass w * (f b * Lbetween.mass b) * Lallele.mass a) * Lloci.mass l :=
        fun _ => by ring
      simp_rw [hrew, ← Finset.mul_sum, Lloci.total, mul_one]
    simp_rw [h2, ← Finset.mul_sum, Lallele.total, mul_one]
  simp_rw [h1, ← Finset.sum_mul, Lwithin.total, one_mul]

private theorem sum_buildSampleLaw_allele (Lwithin : FiniteLaw (Bool × Bool))
    (Lbetween Lallele : FiniteLaw Bool) (Lloci : FiniteLaw (Bool × Bool))
    (f : Bool → ℝ) :
    (∑ o : PopSampleOutcome, f o.alleleNext *
        (buildSampleLaw Lwithin Lbetween Lallele Lloci).mass o) =
      ∑ a : Bool, f a * Lallele.mass a := by
  rw [← Equiv.sum_comp popSampleEquiv.symm]
  simp only [popSampleEquiv, Equiv.coe_fn_symm_mk, buildSampleLaw]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ w : Bool × Bool,
      (∑ r : Bool × Bool × (Bool × Bool), f r.2.1 *
        (Lwithin.mass w * Lbetween.mass r.1 * Lallele.mass r.2.1 * Lloci.mass r.2.2)) =
      Lwithin.mass w * ∑ a : Bool, f a * Lallele.mass a := fun w => by
    rw [Fintype.sum_prod_type]
    have h2 : ∀ b : Bool,
        (∑ s : Bool × (Bool × Bool), f s.1 *
          (Lwithin.mass w * Lbetween.mass b * Lallele.mass s.1 * Lloci.mass s.2)) =
        Lbetween.mass b * (Lwithin.mass w * ∑ a : Bool, f a * Lallele.mass a) := fun b => by
      rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hrew : ∀ l : Bool × Bool,
          f a * (Lwithin.mass w * Lbetween.mass b * Lallele.mass a * Lloci.mass l) =
          (Lbetween.mass b * (Lwithin.mass w * (f a * Lallele.mass a))) * Lloci.mass l :=
        fun _ => by ring
      simp_rw [hrew, ← Finset.mul_sum, Lloci.total, mul_one]
    simp_rw [h2, ← Finset.sum_mul, Lbetween.total, one_mul]
  simp_rw [h1, ← Finset.sum_mul, Lwithin.total, one_mul]

private theorem sum_buildSampleLaw_loci (Lwithin : FiniteLaw (Bool × Bool))
    (Lbetween Lallele : FiniteLaw Bool) (Lloci : FiniteLaw (Bool × Bool))
    (f : Bool × Bool → ℝ) :
    (∑ o : PopSampleOutcome, f (o.loc1Coal, o.loc2Coal) *
        (buildSampleLaw Lwithin Lbetween Lallele Lloci).mass o) =
      ∑ l : Bool × Bool, f l * Lloci.mass l := by
  rw [← Equiv.sum_comp popSampleEquiv.symm]
  simp only [popSampleEquiv, Equiv.coe_fn_symm_mk, buildSampleLaw]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ w : Bool × Bool,
      (∑ r : Bool × Bool × (Bool × Bool), f r.2.2 *
        (Lwithin.mass w * Lbetween.mass r.1 * Lallele.mass r.2.1 * Lloci.mass r.2.2)) =
      Lwithin.mass w * ∑ l : Bool × Bool, f l * Lloci.mass l := fun w => by
    rw [Fintype.sum_prod_type]
    have h2 : ∀ b : Bool,
        (∑ s : Bool × (Bool × Bool), f s.2 *
          (Lwithin.mass w * Lbetween.mass b * Lallele.mass s.1 * Lloci.mass s.2)) =
        Lbetween.mass b * (Lwithin.mass w * ∑ l : Bool × Bool, f l * Lloci.mass l) := fun b => by
      rw [Fintype.sum_prod_type]
      have h3 : ∀ a : Bool,
          (∑ l : Bool × Bool, f l *
            (Lwithin.mass w * Lbetween.mass b * Lallele.mass a * Lloci.mass l)) =
          Lallele.mass a *
            (Lbetween.mass b * (Lwithin.mass w * ∑ l : Bool × Bool, f l * Lloci.mass l)) :=
        fun a => by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
      simp_rw [h3, ← Finset.sum_mul, Lallele.total, one_mul]
    simp_rw [h2, ← Finset.sum_mul, Lbetween.total, one_mul]
  simp_rw [h1, ← Finset.sum_mul, Lwithin.total, one_mul]

theorem probSurv1_buildSampleLaw (Lwithin : FiniteLaw (Bool × Bool))
    (Lbetween Lallele : FiniteLaw Bool) (Lloci : FiniteLaw (Bool × Bool)) :
    probSurv1 (buildSampleLaw Lwithin Lbetween Lallele Lloci) =
      Lwithin.mass (false, false) + Lwithin.mass (false, true) := by
  have h := sum_buildSampleLaw_within Lwithin Lbetween Lallele Lloci
    (fun w => if w.1 = false then (1 : ℝ) else 0)
  have hrew : probSurv1 (buildSampleLaw Lwithin Lbetween Lallele Lloci) =
      ∑ o : PopSampleOutcome, (if o.g1Coal = false then (1 : ℝ) else 0) *
        (buildSampleLaw Lwithin Lbetween Lallele Lloci).mass o := by
    unfold probSurv1
    refine Finset.sum_congr rfl fun o _ => by split_ifs <;> ring
  rw [hrew, h, Fintype.sum_prod_type]
  simp [add_comm]

theorem probSurv2_buildSampleLaw (Lwithin : FiniteLaw (Bool × Bool))
    (Lbetween Lallele : FiniteLaw Bool) (Lloci : FiniteLaw (Bool × Bool)) :
    probSurv2 (buildSampleLaw Lwithin Lbetween Lallele Lloci) =
      Lwithin.mass (false, false) := by
  have h := sum_buildSampleLaw_within Lwithin Lbetween Lallele Lloci
    (fun w => if w.1 = false ∧ w.2 = false then (1 : ℝ) else 0)
  have hrew : probSurv2 (buildSampleLaw Lwithin Lbetween Lallele Lloci) =
      ∑ o : PopSampleOutcome, (if o.g1Coal = false ∧ o.g2Coal = false then (1 : ℝ) else 0) *
        (buildSampleLaw Lwithin Lbetween Lallele Lloci).mass o := by
    unfold probSurv2
    refine Finset.sum_congr rfl fun o _ => by split_ifs <;> ring
  rw [hrew, h, Fintype.sum_prod_type]
  simp

theorem probWithinCoal_buildSampleLaw (Lwithin : FiniteLaw (Bool × Bool))
    (Lbetween Lallele : FiniteLaw Bool) (Lloci : FiniteLaw (Bool × Bool)) :
    probWithinCoal (buildSampleLaw Lwithin Lbetween Lallele Lloci) =
      Lwithin.mass (true, false) + Lwithin.mass (true, true) := by
  have h := sum_buildSampleLaw_within Lwithin Lbetween Lallele Lloci
    (fun w => if w.1 = true then (1 : ℝ) else 0)
  have hrew : probWithinCoal (buildSampleLaw Lwithin Lbetween Lallele Lloci) =
      ∑ o : PopSampleOutcome, (if o.g1Coal = true then (1 : ℝ) else 0) *
        (buildSampleLaw Lwithin Lbetween Lallele Lloci).mass o := by
    unfold probWithinCoal
    refine Finset.sum_congr rfl fun o _ => by split_ifs <;> ring
  rw [hrew, h, Fintype.sum_prod_type]
  simp [add_comm]

theorem probBetweenCoal_buildSampleLaw (Lwithin : FiniteLaw (Bool × Bool))
    (Lbetween Lallele : FiniteLaw Bool) (Lloci : FiniteLaw (Bool × Bool)) :
    probBetweenCoal (buildSampleLaw Lwithin Lbetween Lallele Lloci) = Lbetween.mass true := by
  have h := sum_buildSampleLaw_between Lwithin Lbetween Lallele Lloci
    (fun b => if b = true then (1 : ℝ) else 0)
  have hrew : probBetweenCoal (buildSampleLaw Lwithin Lbetween Lallele Lloci) =
      ∑ o : PopSampleOutcome, (if o.betweenCoal = true then (1 : ℝ) else 0) *
        (buildSampleLaw Lwithin Lbetween Lallele Lloci).mass o := by
    unfold probBetweenCoal
    refine Finset.sum_congr rfl fun o _ => by split_ifs <;> ring
  rw [hrew, h]
  simp

theorem meanAlleleNext_buildSampleLaw (Lwithin : FiniteLaw (Bool × Bool))
    (Lbetween Lallele : FiniteLaw Bool) (Lloci : FiniteLaw (Bool × Bool)) :
    meanAlleleNext (buildSampleLaw Lwithin Lbetween Lallele Lloci) = Lallele.mass true := by
  have h := sum_buildSampleLaw_allele Lwithin Lbetween Lallele Lloci
    (fun a => if a = true then (1 : ℝ) else 0)
  have hrew : meanAlleleNext (buildSampleLaw Lwithin Lbetween Lallele Lloci) =
      ∑ o : PopSampleOutcome, (if o.alleleNext = true then (1 : ℝ) else 0) *
        (buildSampleLaw Lwithin Lbetween Lallele Lloci).mass o := by
    unfold meanAlleleNext
    refine Finset.sum_congr rfl fun o _ => by split_ifs <;> ring
  rw [hrew, h]
  simp

theorem probLoc1Coal_buildSampleLaw (Lwithin : FiniteLaw (Bool × Bool))
    (Lbetween Lallele : FiniteLaw Bool) (Lloci : FiniteLaw (Bool × Bool)) :
    probLoc1Coal (buildSampleLaw Lwithin Lbetween Lallele Lloci) =
      Lloci.mass (true, true) + Lloci.mass (true, false) := by
  have h := sum_buildSampleLaw_loci Lwithin Lbetween Lallele Lloci
    (fun l => if l.1 = true then (1 : ℝ) else 0)
  have hrew : probLoc1Coal (buildSampleLaw Lwithin Lbetween Lallele Lloci) =
      ∑ o : PopSampleOutcome, (if o.loc1Coal = true then (1 : ℝ) else 0) *
        (buildSampleLaw Lwithin Lbetween Lallele Lloci).mass o := by
    unfold probLoc1Coal
    refine Finset.sum_congr rfl fun o _ => by split_ifs <;> ring
  rw [hrew, h, Fintype.sum_prod_type]
  simp

theorem probLoc2Coal_buildSampleLaw (Lwithin : FiniteLaw (Bool × Bool))
    (Lbetween Lallele : FiniteLaw Bool) (Lloci : FiniteLaw (Bool × Bool)) :
    probLoc2Coal (buildSampleLaw Lwithin Lbetween Lallele Lloci) =
      Lloci.mass (true, true) + Lloci.mass (false, true) := by
  have h := sum_buildSampleLaw_loci Lwithin Lbetween Lallele Lloci
    (fun l => if l.2 = true then (1 : ℝ) else 0)
  have hrew : probLoc2Coal (buildSampleLaw Lwithin Lbetween Lallele Lloci) =
      ∑ o : PopSampleOutcome, (if o.loc2Coal = true then (1 : ℝ) else 0) *
        (buildSampleLaw Lwithin Lbetween Lallele Lloci).mass o := by
    unfold probLoc2Coal
    refine Finset.sum_congr rfl fun o _ => by split_ifs <;> ring
  rw [hrew, h, Fintype.sum_prod_type]
  simp

theorem probBothLociCoal_buildSampleLaw (Lwithin : FiniteLaw (Bool × Bool))
    (Lbetween Lallele : FiniteLaw Bool) (Lloci : FiniteLaw (Bool × Bool)) :
    probBothLociCoal (buildSampleLaw Lwithin Lbetween Lallele Lloci) =
      Lloci.mass (true, true) := by
  have h := sum_buildSampleLaw_loci Lwithin Lbetween Lallele Lloci
    (fun l => if l.1 = true ∧ l.2 = true then (1 : ℝ) else 0)
  have hrew : probBothLociCoal (buildSampleLaw Lwithin Lbetween Lallele Lloci) =
      ∑ o : PopSampleOutcome, (if o.loc1Coal = true ∧ o.loc2Coal = true then (1 : ℝ) else 0) *
        (buildSampleLaw Lwithin Lbetween Lallele Lloci).mass o := by
    unfold probBothLociCoal
    refine Finset.sum_congr rfl fun o _ => by split_ifs <;> ring
  rw [hrew, h, Fintype.sum_prod_type]
  simp

noncomputable def pointLaw1 : FiniteLaw (Fin 1) where
  mass _ := 1
  nonneg _ := zero_le_one
  total := by simp

noncomputable def uniformLaw2 : FiniteLaw (Fin 2) where
  mass _ := 1 / 2
  nonneg _ := by norm_num
  total := by simp

theorem withinCoalProb_bounds {N : ℕ} (hN : 0 < N) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / 2) :
    0 ≤ ((1 - m) ^ 2 + m ^ 2) / (N : ℝ) ∧ ((1 - m) ^ 2 + m ^ 2) / (N : ℝ) ≤ 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNge : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hnum_nn : 0 ≤ (1 - m) ^ 2 + m ^ 2 := by positivity
  have hnum_le : (1 - m) ^ 2 + m ^ 2 ≤ 1 := by nlinarith
  exact ⟨div_nonneg hnum_nn hNpos.le, (div_le_one hNpos).mpr (by linarith)⟩

noncomputable def sharedPedigreeSampleLaw (N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / 2) (s : ℝ)
    {K : ℕ} (π : FiniteLaw (Fin K)) (c : Fin K → ℝ)
    (hc0 : ∀ k, 0 ≤ c k) (hc1 : ∀ k, c k ≤ 1) : FiniteLaw PopSampleOutcome :=
  buildSampleLaw
    (withinTwoGenLaw N₁ N₂ hN₁ hN₂ m hm0 (by linarith))
    (betweenOneGenLaw N₁ hN₁ m hm0 (by linarith))
    (alleleOneGenLaw s)
    (twoLociPedigreeLaw π c hc0 hc1)

noncomputable def indepLociSampleLaw (N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / 2) (s : ℝ) : FiniteLaw PopSampleOutcome :=
  sharedPedigreeSampleLaw N₁ N₂ hN₁ hN₂ m hm0 hm1 s
    pointLaw1 (fun _ => ((1 - m) ^ 2 + m ^ 2) / (N₁ : ℝ))
    (fun _ => (withinCoalProb_bounds hN₁ hm0 hm1).1)
    (fun _ => (withinCoalProb_bounds hN₁ hm0 hm1).2)

structure RealPopLawModel where
  sampleLaw : FiniteLaw PopSampleOutcome

def RealNeutConst : Set RealPopLawModel :=
  {M | ∃ (N : ℕ) (hN : 0 < N),
    M.sampleLaw = indepLociSampleLaw N N hN hN (1 / 2) (by norm_num) (by norm_num) 0}

def RealNeutDemog : Set RealPopLawModel :=
  {M | ∃ (N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂),
    M.sampleLaw = indepLociSampleLaw N₁ N₂ hN₁ hN₂ (1 / 2) (by norm_num) (by norm_num) 0}

def RealStruct : Set RealPopLawModel :=
  {M | ∃ (N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
      (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / 2),
    M.sampleLaw = indepLociSampleLaw N₁ N₂ hN₁ hN₂ m hm0 hm1 0}

def RealSelDemog : Set RealPopLawModel :=
  {M | ∃ (N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
      (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / 2) (s : ℝ),
    M.sampleLaw = indepLociSampleLaw N₁ N₂ hN₁ hN₂ m hm0 hm1 s}

def RealPedigree : Set RealPopLawModel :=
  {M | ∃ (N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
      (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / 2) (s : ℝ)
      (K : ℕ) (π : FiniteLaw (Fin K)) (c : Fin K → ℝ)
      (hc0 : ∀ k, 0 ≤ c k) (hc1 : ∀ k, c k ≤ 1),
    M.sampleLaw = sharedPedigreeSampleLaw N₁ N₂ hN₁ hN₂ m hm0 hm1 s π c hc0 hc1}

theorem realLadder_chain :
    RealNeutConst ⊆ RealNeutDemog ∧
    RealNeutDemog ⊆ RealStruct ∧
    RealStruct ⊆ RealSelDemog ∧
    RealSelDemog ⊆ RealPedigree := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro M ⟨N, hN, hlaw⟩
    exact ⟨N, N, hN, hN, hlaw⟩
  · rintro M ⟨N₁, N₂, hN₁, hN₂, hlaw⟩
    exact ⟨N₁, N₂, hN₁, hN₂, 1 / 2, by norm_num, by norm_num, hlaw⟩
  · rintro M ⟨N₁, N₂, hN₁, hN₂, m, hm0, hm1, hlaw⟩
    exact ⟨N₁, N₂, hN₁, hN₂, m, hm0, hm1, 0, hlaw⟩
  · rintro M ⟨N₁, N₂, hN₁, hN₂, m, hm0, hm1, s, hlaw⟩
    exact ⟨N₁, N₂, hN₁, hN₂, m, hm0, hm1, s, 1, pointLaw1,
      fun _ => ((1 - m) ^ 2 + m ^ 2) / (N₁ : ℝ),
      fun _ => (withinCoalProb_bounds hN₁ hm0 hm1).1,
      fun _ => (withinCoalProb_bounds hN₁ hm0 hm1).2, hlaw⟩

theorem realNeutConst_surv2_eq_sq {M : RealPopLawModel} (hM : M ∈ RealNeutConst) :
    probSurv2 M.sampleLaw = (probSurv1 M.sampleLaw) ^ 2 := by
  rcases hM with ⟨N, hN, hlaw⟩
  rw [hlaw]
  unfold indepLociSampleLaw sharedPedigreeSampleLaw
  rw [probSurv2_buildSampleLaw, probSurv1_buildSampleLaw,
    withinTwoGenLaw_surv1, withinTwoGenLaw_surv2_panmictic]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hNne]
  ring

theorem realNeutDemog_within_eq_between {M : RealPopLawModel} (hM : M ∈ RealNeutDemog) :
    probWithinCoal M.sampleLaw = probBetweenCoal M.sampleLaw := by
  rcases hM with ⟨N₁, N₂, hN₁, hN₂, hlaw⟩
  rw [hlaw]
  unfold indepLociSampleLaw sharedPedigreeSampleLaw
  rw [probWithinCoal_buildSampleLaw, probBetweenCoal_buildSampleLaw,
    withinTwoGenLaw_coal1, betweenOneGenLaw_true]
  ring

theorem realStruct_meanAllele_eq_half {M : RealPopLawModel} (hM : M ∈ RealStruct) :
    meanAlleleNext M.sampleLaw = 1 / 2 := by
  rcases hM with ⟨N₁, N₂, hN₁, hN₂, m, hm0, hm1, hlaw⟩
  rw [hlaw]
  unfold indepLociSampleLaw sharedPedigreeSampleLaw
  rw [meanAlleleNext_buildSampleLaw, alleleOneGenLaw_true]
  norm_num

theorem realSelDemog_loci_indep {M : RealPopLawModel} (hM : M ∈ RealSelDemog) :
    probBothLociCoal M.sampleLaw = probLoc1Coal M.sampleLaw * probLoc2Coal M.sampleLaw := by
  rcases hM with ⟨N₁, N₂, hN₁, hN₂, m, hm0, hm1, s, hlaw⟩
  rw [hlaw]
  unfold indepLociSampleLaw sharedPedigreeSampleLaw
  rw [probBothLociCoal_buildSampleLaw, probLoc1Coal_buildSampleLaw, probLoc2Coal_buildSampleLaw,
    twoLociPedigreeLaw_loc1, twoLociPedigreeLaw_loc2, twoLociPedigreeLaw_both]
  simp [pointLaw1, sq]

noncomputable def bottleneckWitness : RealPopLawModel where
  sampleLaw := indepLociSampleLaw 2 4 (by omega) (by omega) (1 / 2) (by norm_num) (by norm_num) 0

noncomputable def islandWitness : RealPopLawModel where
  sampleLaw := indepLociSampleLaw 2 2 (by omega) (by omega) 0 (by norm_num) (by norm_num) 0

noncomputable def selectionWitness : RealPopLawModel where
  sampleLaw := indepLociSampleLaw 2 2 (by omega) (by omega) (1 / 2) (by norm_num) (by norm_num) 1

def pedSweep2 : Fin 2 → Fin 2 := fun _ => 0

def pedUnif2 : Fin 2 → Fin 2 := id

theorem pedSweep2_coalProb : pedigreePairCoalProb (offspringCount pedSweep2) 2 = 1 := by
  unfold pedigreePairCoalProb offspringCount pedSweep2
  simp [Fin.sum_univ_two]

theorem pedUnif2_coalProb : pedigreePairCoalProb (offspringCount pedUnif2) 2 = 0 := by
  unfold pedigreePairCoalProb offspringCount pedUnif2
  have h0 : (Finset.univ.filter fun i : Fin 2 => i = 0).card = 1 := by decide
  have h1 : (Finset.univ.filter fun i : Fin 2 => i = 1).card = 1 := by decide
  simp [Fin.sum_univ_two, h0, h1]

noncomputable def pedMixCoalProb (k : Fin 2) : ℝ :=
  if k = 0 then pedigreePairCoalProb (offspringCount pedSweep2) 2
  else pedigreePairCoalProb (offspringCount pedUnif2) 2

theorem pedMixCoalProb_bounds (k : Fin 2) : 0 ≤ pedMixCoalProb k ∧ pedMixCoalProb k ≤ 1 := by
  fin_cases k
  · simp [pedMixCoalProb, pedSweep2_coalProb]
  · simp [pedMixCoalProb, pedUnif2_coalProb]

noncomputable def pedigreeWitness : RealPopLawModel where
  sampleLaw := sharedPedigreeSampleLaw 2 2 (by omega) (by omega)
    (1 / 2) (by norm_num) (by norm_num) 0 uniformLaw2 pedMixCoalProb
    (fun k => (pedMixCoalProb_bounds k).1) (fun k => (pedMixCoalProb_bounds k).2)

theorem bottleneckWitness_mem_and_sep :
    bottleneckWitness ∈ RealNeutDemog ∧
    ∀ M ∈ RealNeutConst, bottleneckWitness.sampleLaw ≠ M.sampleLaw := by
  refine ⟨⟨2, 4, by omega, by omega, rfl⟩, fun M hM heq => ?_⟩
  have hinv := realNeutConst_surv2_eq_sq hM
  rw [← heq] at hinv
  unfold bottleneckWitness indepLociSampleLaw sharedPedigreeSampleLaw at hinv
  rw [probSurv2_buildSampleLaw, probSurv1_buildSampleLaw,
    withinTwoGenLaw_surv1, withinTwoGenLaw_surv2_panmictic] at hinv
  norm_num at hinv

theorem islandWitness_mem_and_sep :
    islandWitness ∈ RealStruct ∧
    ∀ M ∈ RealNeutDemog, islandWitness.sampleLaw ≠ M.sampleLaw := by
  refine ⟨⟨2, 2, by omega, by omega, 0, by norm_num, by norm_num, rfl⟩, fun M hM heq => ?_⟩
  have hinv := realNeutDemog_within_eq_between hM
  rw [← heq] at hinv
  unfold islandWitness indepLociSampleLaw sharedPedigreeSampleLaw at hinv
  rw [probWithinCoal_buildSampleLaw, probBetweenCoal_buildSampleLaw,
    withinTwoGenLaw_coal1, betweenOneGenLaw_true] at hinv
  norm_num at hinv

theorem selectionWitness_mem_and_sep :
    selectionWitness ∈ RealSelDemog ∧
    ∀ M ∈ RealStruct, selectionWitness.sampleLaw ≠ M.sampleLaw := by
  refine ⟨⟨2, 2, by omega, by omega, 1 / 2, by norm_num, by norm_num, 1, rfl⟩,
    fun M hM heq => ?_⟩
  have hinv := realStruct_meanAllele_eq_half hM
  rw [← heq] at hinv
  unfold selectionWitness indepLociSampleLaw sharedPedigreeSampleLaw at hinv
  rw [meanAlleleNext_buildSampleLaw, alleleOneGenLaw_true] at hinv
  have hexp : (1 : ℝ) < Real.exp 1 := by simp
  have hden : 0 < Real.exp 1 + 1 := by linarith
  have hgt : 1 / 2 < Real.exp 1 / (Real.exp 1 + 1) := by
    rw [div_lt_div_iff₀ (by norm_num) hden]
    linarith
  linarith

theorem pedigreeWitness_mem_and_sep :
    pedigreeWitness ∈ RealPedigree ∧
    ∀ M ∈ RealSelDemog, pedigreeWitness.sampleLaw ≠ M.sampleLaw := by
  refine ⟨⟨2, 2, by omega, by omega, 1 / 2, by norm_num, by norm_num, 0,
      2, uniformLaw2, pedMixCoalProb,
      fun k => (pedMixCoalProb_bounds k).1, fun k => (pedMixCoalProb_bounds k).2, rfl⟩,
    fun M hM heq => ?_⟩
  have hinv := realSelDemog_loci_indep hM
  rw [← heq] at hinv
  unfold pedigreeWitness sharedPedigreeSampleLaw at hinv
  rw [probBothLociCoal_buildSampleLaw, probLoc1Coal_buildSampleLaw, probLoc2Coal_buildSampleLaw,
    twoLociPedigreeLaw_loc1, twoLociPedigreeLaw_loc2, twoLociPedigreeLaw_both] at hinv
  simp [uniformLaw2, pedMixCoalProb, pedSweep2_coalProb, pedUnif2_coalProb] at hinv

theorem realLadder_strict_law_level :
    (RealNeutConst ⊂ RealNeutDemog ∧
      ∃ w ∈ RealNeutDemog, ∀ M ∈ RealNeutConst, w.sampleLaw ≠ M.sampleLaw) ∧
    (RealNeutDemog ⊂ RealStruct ∧
      ∃ w ∈ RealStruct, ∀ M ∈ RealNeutDemog, w.sampleLaw ≠ M.sampleLaw) ∧
    (RealStruct ⊂ RealSelDemog ∧
      ∃ w ∈ RealSelDemog, ∀ M ∈ RealStruct, w.sampleLaw ≠ M.sampleLaw) ∧
    (RealSelDemog ⊂ RealPedigree ∧
      ∃ w ∈ RealPedigree, ∀ M ∈ RealSelDemog, w.sampleLaw ≠ M.sampleLaw) := by
  obtain ⟨h1, h2, h3, h4⟩ := realLadder_chain
  obtain ⟨hw1, hs1⟩ := bottleneckWitness_mem_and_sep
  obtain ⟨hw2, hs2⟩ := islandWitness_mem_and_sep
  obtain ⟨hw3, hs3⟩ := selectionWitness_mem_and_sep
  obtain ⟨hw4, hs4⟩ := pedigreeWitness_mem_and_sep
  refine ⟨⟨⟨h1, fun hsub => hs1 bottleneckWitness (hsub hw1) rfl⟩,
      ⟨bottleneckWitness, hw1, hs1⟩⟩,
    ⟨⟨h2, fun hsub => hs2 islandWitness (hsub hw2) rfl⟩,
      ⟨islandWitness, hw2, hs2⟩⟩,
    ⟨⟨h3, fun hsub => hs3 selectionWitness (hsub hw3) rfl⟩,
      ⟨selectionWitness, hw3, hs3⟩⟩,
    ⟨⟨h4, fun hsub => hs4 pedigreeWitness (hsub hw4) rfl⟩,
      ⟨pedigreeWitness, hw4, hs4⟩⟩⟩

end Rhone.Statistics.FiniteHistory.PopulationModels
