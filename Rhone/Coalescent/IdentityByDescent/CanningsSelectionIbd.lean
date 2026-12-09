/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Structured.StructuredCanningsPairIbd

/-! # Founder identity by descent for non-exchangeable selected Cannings offspring laws -/

@[expose] public section
noncomputable section

namespace Rhone.Coalescent.CanningsSelectionIbd

open Finset Rhone.MarkovChain.EffectiveSize
open VariableCanningsIbd (OffspringLaw pairCount pairDen)
open StructuredCanningsPairIbd (AssignmentLaw familyCount parentPairMass parentPairMass_nonneg
  sum_parentPairMass meanIbd sameParent expected_ibd_recursion)

/-- A finite offspring-count law from census `P` to census `C`, without exchangeability. -/
structure SelectedOffspringLaw (P C : ℕ) (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  ν : Ω → Fin P → ℕ
  w_nonneg : ∀ ω, 0 ≤ w ω
  sum_w : ∑ ω, w ω = 1
  sum_ν : ∀ ω, ∑ a, ν ω a = C

variable {P C : ℕ} {Ω : Type*} [Fintype Ω]

def SelectedOffspringLaw.childEquiv (W : SelectedOffspringLaw P C Ω) (ω : Ω) :
    (Σ a : Fin P, Fin (W.ν ω a)) ≃ Fin C :=
  Fintype.equivFinOfCardEq
    (by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact W.sum_ν ω)

def SelectedOffspringLaw.toAssignmentLaw (W : SelectedOffspringLaw P C Ω) :
    AssignmentLaw P C Ω where
  weight := W.w
  parent ω j := ((W.childEquiv ω).symm j).1
  weight_nonneg := W.w_nonneg
  sum_weight := W.sum_w

theorem familyCount_toAssignmentLaw (W : SelectedOffspringLaw P C Ω) (ω : Ω) (a : Fin P) :
    familyCount (W.toAssignmentLaw.parent ω) a = W.ν ω a := by
  unfold familyCount SelectedOffspringLaw.toAssignmentLaw
  rw [Finset.card_filter]
  have h1 : (∑ j : Fin C, if ((W.childEquiv ω).symm j).1 = a then (1 : ℕ) else 0) =
      ∑ s : (Σ b : Fin P, Fin (W.ν ω b)), if s.1 = a then (1 : ℕ) else 0 :=
    Fintype.sum_equiv (W.childEquiv ω).symm _ _ (fun _ => rfl)
  rw [h1, Fintype.sum_sigma]
  have hinner (b : Fin P) :
      (∑ _k : Fin (W.ν ω b), if b = a then (1 : ℕ) else 0) =
        if b = a then W.ν ω b else 0 := by
    by_cases hb : b = a <;> simp [hb]
  simp_rw [hinner]
  simp

def SelectedOffspringLaw.pairParentLaw (W : SelectedOffspringLaw P C Ω) (a b : Fin P) : ℝ :=
  (∑ ω, W.w ω * pairCount (W.ν ω) a b) / pairDen C

def SelectedOffspringLaw.shareProb (W : SelectedOffspringLaw P C Ω) : ℝ :=
  ∑ a : Fin P, W.pairParentLaw a a

def SelectedOffspringLaw.childIbd {A : Type*} [DecidableEq A]
    (W : SelectedOffspringLaw P C Ω) (g : Fin P → A) : ℝ :=
  meanIbd W.toAssignmentLaw g

theorem pairParentLaw_eq_parentPairMass (W : SelectedOffspringLaw P C Ω) (a b : Fin P) :
    W.pairParentLaw a b = parentPairMass W.toAssignmentLaw a b := by
  have hf (ω : Ω) : familyCount (W.toAssignmentLaw.parent ω) = W.ν ω :=
    funext (familyCount_toAssignmentLaw W ω)
  unfold SelectedOffspringLaw.pairParentLaw parentPairMass
  simp_rw [hf]
  rfl

theorem shareProb_eq_sameParent (W : SelectedOffspringLaw P C Ω) :
    W.shareProb = sameParent W.toAssignmentLaw := by
  unfold SelectedOffspringLaw.shareProb sameParent
  simp_rw [pairParentLaw_eq_parentPairMass]

theorem pairParentLaw_nonneg (W : SelectedOffspringLaw P C Ω) (a b : Fin P) :
    0 ≤ W.pairParentLaw a b := by
  rw [pairParentLaw_eq_parentPairMass]
  exact parentPairMass_nonneg W.toAssignmentLaw a b

theorem pairParentLaw_symm (W : SelectedOffspringLaw P C Ω) (a b : Fin P) :
    W.pairParentLaw a b = W.pairParentLaw b a := by
  unfold SelectedOffspringLaw.pairParentLaw
  congr 1
  apply sum_congr rfl
  intro ω _
  by_cases h : a = b
  · subst h; rfl
  · simp [pairCount, h, Ne.symm h, mul_comm (W.ν ω a : ℝ) (W.ν ω b : ℝ)]

theorem sum_pairParentLaw (W : SelectedOffspringLaw P C Ω) (hC : 2 ≤ C) :
    ∑ a : Fin P, ∑ b : Fin P, W.pairParentLaw a b = 1 := by
  simp_rw [pairParentLaw_eq_parentPairMass]
  exact sum_parentPairMass W.toAssignmentLaw hC

/-- Source: durrett2008, sec. 1.2, proof of Thm. 1.3, p. 7; sec. 5.2, pp. 165–166. -/
theorem selected_cannings_ibd_recursion {A : Type*} [DecidableEq A]
    (W : SelectedOffspringLaw P C Ω) (g : Fin P → A) :
    W.childIbd g = W.shareProb +
      ∑ a : Fin P, ∑ b : Fin P,
        if a ≠ b ∧ g a = g b then W.pairParentLaw a b else 0 := by
  rw [SelectedOffspringLaw.childIbd, expected_ibd_recursion, ← shareProb_eq_sameParent]
  congr 1
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  simp_rw [pairParentLaw_eq_parentPairMass]

def ofExchangeable (W : OffspringLaw P C Ω) : SelectedOffspringLaw P C Ω where
  w := W.w
  ν := W.ν
  w_nonneg := W.w_nonneg
  sum_w := W.sum_w
  sum_ν := W.sum_ν

theorem exchangeable_recovers_scalar {A : Type*} [DecidableEq A]
    (W : OffspringLaw P C Ω) (hP : 2 ≤ P) (hC : 2 ≤ C) (g : Fin P → A) :
    (ofExchangeable W).childIbd g =
      W.pairCoal + (1 - W.pairCoal) * distinctCopyIbd P g := by
  rw [← VariableCanningsIbd.childIbd_recursion W hP hC g, selected_cannings_ibd_recursion]
  unfold OffspringLaw.childIbd SelectedOffspringLaw.shareProb
    SelectedOffspringLaw.pairParentLaw OffspringLaw.meanCount ofExchangeable
  have hrhs :
      (∑ a : Fin P, ∑ b : Fin P,
          if g a = g b then ∑ ω, W.w ω * pairCount (W.ν ω) a b else 0) / pairDen C =
        ∑ a : Fin P, ∑ b : Fin P,
          (if g a = g b then ∑ ω, W.w ω * pairCount (W.ν ω) a b else 0) / pairDen C := by
    rw [sum_div]
    apply sum_congr rfl
    intro a _
    exact sum_div _ _ _
  rw [hrhs]
  have hsplit (a b : Fin P) :
      (if g a = g b then ∑ ω, W.w ω * pairCount (W.ν ω) a b else 0) / pairDen C =
        (if b = a then (∑ ω, W.w ω * pairCount (W.ν ω) a a) / pairDen C else 0) +
          (if a ≠ b ∧ g a = g b
            then (∑ ω, W.w ω * pairCount (W.ν ω) a b) / pairDen C else 0) := by
    by_cases hab : a = b
    · subst hab; simp
    · by_cases hg : g a = g b <;> simp [hab, Ne.symm hab, hg]
  simp_rw [hsplit, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

def threeParentSelWeights : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]

def threeParentSelNu : Fin 3 → Fin 3 → ℕ := ![![2, 1, 0], ![1, 1, 1], ![0, 1, 2]]

def threeParentSelLaw : SelectedOffspringLaw 3 3 (Fin 3) where
  w := threeParentSelWeights
  ν := threeParentSelNu
  w_nonneg ω := by fin_cases ω <;> norm_num [threeParentSelWeights]
  sum_w := by norm_num [threeParentSelWeights, Fin.sum_univ_three]
  sum_ν ω := by fin_cases ω <;> decide

theorem threeParentSelLaw_pairParentLaw :
    threeParentSelLaw.pairParentLaw 0 0 = 1 / 6 ∧
      threeParentSelLaw.pairParentLaw 0 1 = 5 / 24 ∧
      threeParentSelLaw.pairParentLaw 0 2 = 1 / 24 ∧
      threeParentSelLaw.pairParentLaw 1 0 = 5 / 24 ∧
      threeParentSelLaw.pairParentLaw 1 1 = 0 ∧
      threeParentSelLaw.pairParentLaw 1 2 = 1 / 8 ∧
      threeParentSelLaw.pairParentLaw 2 0 = 1 / 24 ∧
      threeParentSelLaw.pairParentLaw 2 1 = 1 / 8 ∧
      threeParentSelLaw.pairParentLaw 2 2 = 1 / 12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [SelectedOffspringLaw.pairParentLaw, threeParentSelLaw, threeParentSelWeights, threeParentSelNu,
      pairCount, pairDen, Fin.sum_univ_three]

theorem threeParentSelLaw_shareProb : threeParentSelLaw.shareProb = 1 / 4 := by
  have h := threeParentSelLaw_pairParentLaw
  unfold SelectedOffspringLaw.shareProb
  rw [Fin.sum_univ_three, h.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2]
  norm_num

theorem threeParentSelLaw_ibd_recursion {A : Type*} [DecidableEq A] (g : Fin 3 → A) :
    threeParentSelLaw.childIbd g = 1 / 4 +
      ∑ a : Fin 3, ∑ b : Fin 3,
        if a ≠ b ∧ g a = g b then threeParentSelLaw.pairParentLaw a b else 0 := by
  rw [selected_cannings_ibd_recursion, threeParentSelLaw_shareProb]

def firstTwoLabel (a : Fin 3) : Bool := decide (a.val < 2)

theorem firstTwoLabel_distinctCopyIbd :
    distinctCopyIbd 3 firstTwoLabel = 1 / 3 := by
  norm_num [distinctCopyIbd, firstTwoLabel, Fintype.sum_prod_type, Fin.sum_univ_three]

theorem threeParentSelLaw_scalar_fails :
    threeParentSelLaw.childIbd firstTwoLabel = 2 / 3 ∧
      threeParentSelLaw.shareProb + (1 - threeParentSelLaw.shareProb) *
          distinctCopyIbd 3 firstTwoLabel = 1 / 2 ∧
      threeParentSelLaw.childIbd firstTwoLabel ≠
        threeParentSelLaw.shareProb + (1 - threeParentSelLaw.shareProb) *
          distinctCopyIbd 3 firstTwoLabel := by
  have hq := threeParentSelLaw_pairParentLaw
  have hexact : threeParentSelLaw.childIbd firstTwoLabel = 2 / 3 := by
    rw [threeParentSelLaw_ibd_recursion]
    norm_num [Fin.sum_univ_three, firstTwoLabel, hq.2.1, hq.2.2.2.1]
  have hscal :
      threeParentSelLaw.shareProb + (1 - threeParentSelLaw.shareProb) *
          distinctCopyIbd 3 firstTwoLabel = 1 / 2 := by
    rw [threeParentSelLaw_shareProb, firstTwoLabel_distinctCopyIbd]
    norm_num
  refine ⟨hexact, hscal, ?_⟩
  rw [hexact, hscal]
  norm_num

end Rhone.Coalescent.CanningsSelectionIbd
