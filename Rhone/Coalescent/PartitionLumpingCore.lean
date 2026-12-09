/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.Duality
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Setoid.Basic
public import Mathlib.Data.Fintype.Perm

/-! # Lumping of labelled owner maps to set partitions -/

@[expose] public section

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

namespace Rhone.Coalescent

open Finset Matrix
open scoped Classical

noncomputable section

variable {S : Type*} [Fintype S] {M : ℕ}

def partSet (S : Type*) (M : ℕ) : Set (Setoid S) :=
  Set.range (fun o : S → Fin M => (Setoid.ker o : Setoid S))

abbrev PartM (S : Type*) (M : ℕ) := ↥(partSet S M)

instance : Fintype (PartM S M) :=
  Set.Finite.fintype (s := partSet S M) (Set.finite_range _)

def cls (o : S → Fin M) : PartM S M := ⟨Setoid.ker o, o, rfl⟩

def permAct (σ : Equiv.Perm (Fin M)) : Equiv (S → Fin M) (S → Fin M) where
  toFun o := σ ∘ o
  invFun o := σ.symm ∘ o
  left_inv o := by ext s; simp
  right_inv o := by ext s; simp

theorem cls_comp (σ : Equiv.Perm (Fin M)) (o : S → Fin M) : cls (σ ∘ o) = cls o := by
  apply Subtype.ext
  ext a b
  exact σ.injective.eq_iff

theorem cls_eq_iff {o₁ o₂ : S → Fin M} : cls o₁ = cls o₂ ↔ ∀ a b, o₁ a = o₁ b ↔ o₂ a = o₂ b := by
  constructor
  · intro h a b
    exact Iff.of_eq (congrArg (fun C : PartM S M => C.1 a b) h)
  · intro h
    apply Subtype.ext
    ext a b
    exact h a b

theorem exists_perm_of_cls_eq {o₁ o₂ : S → Fin M} (h : cls o₁ = cls o₂) :
    ∃ σ : Equiv.Perm (Fin M), σ ∘ o₁ = o₂ := by
  have hk := cls_eq_iff.1 h
  let c : {x // x ∈ Set.range o₁} → S := fun x => Classical.choose x.2
  have hc : ∀ x, o₁ (c x) = x.1 := fun x => Classical.choose_spec x.2
  let f : {x // x ∈ Set.range o₁} → {x // x ∈ Set.range o₂} := fun x => ⟨o₂ (c x), c x, rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      have h1 : o₂ (c x) = o₂ (c y) := congrArg Subtype.val hxy
      have h2 := (hk _ _).2 h1
      exact Subtype.ext (by rw [← hc x, ← hc y, h2])
    · rintro ⟨y, s, rfl⟩
      refine ⟨⟨o₁ s, s, rfl⟩, Subtype.ext ?_⟩
      have h1 : o₁ (c ⟨o₁ s, s, rfl⟩) = o₁ s := hc ⟨o₁ s, s, rfl⟩
      exact ((hk _ _).1 h1)
  refine ⟨Equiv.extendSubtype (Equiv.ofBijective f hf), ?_⟩
  funext s
  have := Equiv.extendSubtype_apply_of_mem (Equiv.ofBijective f hf) (o₁ s) ⟨s, rfl⟩
  simp only [Function.comp]
  rw [this]
  have h1 : o₁ (c ⟨o₁ s, s, rfl⟩) = o₁ s := hc ⟨o₁ s, s, rfl⟩
  exact ((hk _ _).1 h1)

section Lump

variable (K : Matrix (S → Fin M) (S → Fin M) ℝ)

def Equivar : Prop :=
  ∀ (σ : Equiv.Perm (Fin M)) (o o' : S → Fin M), K (σ ∘ o) (σ ∘ o') = K o o'

def classSize (C : PartM S M) : ℝ := ((univ : Finset (S → Fin M)).filter (fun o => cls o = C)).card

def rep (C : PartM S M) : S → Fin M := Classical.choose (C.2)

theorem cls_rep (C : PartM S M) : cls (rep C) = C :=
  Subtype.ext (Classical.choose_spec C.2)

theorem classSize_pos (C : PartM S M) : 0 < classSize C := by
  unfold classSize
  exact_mod_cast Finset.card_pos.2 ⟨rep C, by simp [cls_rep]⟩

def lumpRate (C C' : PartM S M) : ℝ := ∑ o', if cls o' = C' then K (rep C) o' else 0

def colSum (C : PartM S M) (o' : S → Fin M) : ℝ := ∑ o, if cls o = C then K o o' else 0

variable {K}

theorem rowSum_class (hK : Equivar K) {C : PartM S M} {o : S → Fin M} (ho : cls o = C)
    (C' : PartM S M) :
    (∑ o', if cls o' = C' then K o o' else 0) = lumpRate K C C' := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_cls_eq ((cls_rep C).trans ho.symm)
  unfold lumpRate
  rw [← hσ]
  rw [← (permAct σ).sum_comp]
  refine Finset.sum_congr rfl fun o'' _ => ?_
  have h1 : (permAct σ) o'' = σ ∘ o'' := rfl
  rw [h1, cls_comp, hK]

theorem colSum_class (hK : Equivar K) (C : PartM S M) {o₁ o₂ : S → Fin M}
    (h : cls o₁ = cls o₂) : colSum K C o₁ = colSum K C o₂ := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_cls_eq h
  unfold colSum
  symm
  rw [← hσ, ← (permAct σ).sum_comp]
  refine Finset.sum_congr rfl fun o'' _ => ?_
  have h1 : (permAct σ) o'' = σ ∘ o'' := rfl
  rw [h1, cls_comp, hK]

theorem sum_cls_fiber (f : PartM S M → ℝ) (g : (S → Fin M) → ℝ) :
    ∑ o, f (cls o) * g o = ∑ C, f C * ∑ o, if cls o = C then g o else 0 := by
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_ite_eq]
  simp

theorem classSize_mul_lump (hK : Equivar K) (C C' : PartM S M) :
    classSize C * lumpRate K C C' = classSize C' * colSum K C (rep C') := by
  have h1 : ∑ o, (if cls o = C then ∑ o', if cls o' = C' then K o o' else 0 else 0)
      = classSize C * lumpRate K C C' := by
    have : ∀ o, (if cls o = C then ∑ o', if cls o' = C' then K o o' else 0 else 0)
        = if cls o = C then lumpRate K C C' else 0 := by
      intro o
      by_cases ho : cls o = C
      · simp [ho, rowSum_class hK ho]
      · simp [ho]
    simp only [this]
    rw [← Finset.sum_filter]
    simp [classSize]
  have h2 : ∑ o, (if cls o = C then ∑ o', if cls o' = C' then K o o' else 0 else 0)
      = classSize C' * colSum K C (rep C') := by
    have : ∀ o, (if cls o = C then ∑ o', if cls o' = C' then K o o' else 0 else 0)
        = ∑ o', if cls o' = C' then (if cls o = C then K o o' else 0) else 0 := by
      intro o
      by_cases ho : cls o = C <;> simp [ho]
    simp only [this]
    rw [Finset.sum_comm]
    have : ∀ o', (∑ o, if cls o' = C' then (if cls o = C then K o o' else 0) else 0)
        = if cls o' = C' then colSum K C (rep C') else 0 := by
      intro o'
      by_cases ho : cls o' = C'
      · simp only [ho, ite_true]
        have := colSum_class hK C (ho.trans (cls_rep C').symm)
        rw [← this]; rfl
      · simp [ho]
    simp only [this]
    rw [← Finset.sum_filter]
    simp [classSize]
  rw [← h1, h2]

noncomputable def avgC (C : PartM S M) (h : (S → Fin M) → ℝ) : ℝ :=
  (classSize C)⁻¹ * ∑ o, if cls o = C then h o else 0

theorem lump_avg (hK : Equivar K) (C : PartM S M) (h : (S → Fin M) → ℝ) :
    avgC C (fun o => ∑ o', K o o' * h o') = ∑ C', lumpRate K C C' * avgC C' h := by
  have hn := (classSize_pos C).ne'
  have hL : (∑ o, if cls o = C then ∑ o', K o o' * h o' else 0)
      = ∑ C', (classSize C * lumpRate K C C' / classSize C') *
          ∑ o', if cls o' = C' then h o' else 0 := by
    have e1 : (∑ o, if cls o = C then ∑ o', K o o' * h o' else 0)
        = ∑ o', colSum K C o' * h o' := by
      unfold colSum
      simp only [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun o _ => ?_
      by_cases ho : cls o = C <;> simp [ho]
    rw [e1]
    have e2 : ∀ o', colSum K C o' = (fun C' => colSum K C (rep C')) (cls o') :=
      fun o' => colSum_class hK C (cls_rep (cls o')).symm
    rw [Finset.sum_congr rfl fun o' _ => congrArg (· * h o') (e2 o')]
    rw [sum_cls_fiber (fun C' => colSum K C (rep C')) h]
    refine Finset.sum_congr rfl fun C' _ => ?_
    have := classSize_mul_lump hK C C'
    have hp := (classSize_pos C').ne'
    congr 1
    field_simp
    linarith
  unfold avgC
  rw [hL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C' _ => ?_
  have hp := (classSize_pos C').ne'
  field_simp

end Lump

section Events

variable {X : Type*} [Fintype X] {E : Type*} [Fintype E] {α : Type*}

def genMat (w : E → ℝ) (step : E → X → X) : Matrix X X ℝ := fun x y =>
  ∑ e, w e * ((if y = step e x then 1 else 0) - (if y = x then 1 else 0))

theorem genMat_mulVec (w : E → ℝ) (step : E → X → X) (f : X → ℝ) (x : X) :
    (genMat w step).mulVec f x = ∑ e, w e * (f (step e x) - f x) := by
  simp only [Matrix.mulVec, dotProduct, genMat, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem genMat_row_sum (w : E → ℝ) (step : E → X → X) (x : X) : ∑ y, genMat w step x y = 0 := by
  have := genMat_mulVec w step (fun _ => 1) x
  simp only [Matrix.mulVec, dotProduct, mul_one, sub_self, mul_zero, Finset.sum_const_zero] at this
  exact this

theorem genMat_offDiag (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (step : E → X → X) {x y : X}
    (h : x ≠ y) : 0 ≤ genMat w step x y := by
  unfold genMat
  refine Finset.sum_nonneg fun e _ => mul_nonneg (hw e) ?_
  have : ¬ y = x := fun h' => h h'.symm
  simp only [this, ite_false, sub_zero]
  exact ite_nonneg zero_le_one le_rfl

def kerMat (w : E → ℝ) (step : E → X → X) : Matrix X X ℝ := fun x y =>
  ∑ e, w e * (if y = step e x then 1 else 0)

theorem kerMat_mulVec (w : E → ℝ) (step : E → X → X) (f : X → ℝ) (x : X) :
    (kerMat w step).mulVec f x = ∑ e, w e * f (step e x) := by
  simp only [Matrix.mulVec, dotProduct, kerMat, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

theorem kerMat_sub_one_eq_genMat [DecidableEq X] (w : E → ℝ) (hsum : ∑ e, w e = 1)
    (step : E → X → X) :
    kerMat w step - 1 = genMat w step := by
  ext x y
  simp only [Matrix.sub_apply, Matrix.one_apply, kerMat, genMat, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, hsum, one_mul]
  by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h]

def genRateChain (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (step : E → X → X) : MarkovChain.RateChain X where
  Q := genMat w step
  off_diag_nonneg _ _ h := genMat_offDiag w hw step h
  row_sum := genMat_row_sum w step

def kerChain (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1) (step : E → X → X) :
    MarkovChain.FinChain X where
  P := kerMat w step
  nonneg x y := Finset.sum_nonneg fun e _ => mul_nonneg (hw e) (ite_nonneg zero_le_one le_rfl)
  row_sum x := by
    have := kerMat_mulVec w step (fun _ => 1) x
    simp only [Matrix.mulVec, dotProduct, mul_one] at this
    rw [this, hsum]

def ownStep (π : Fin M → S → Fin M) (o : S → Fin M) : S → Fin M := fun s => π (o s) s

def popStep (π : Fin M → S → Fin M) (z : Fin M → S → α) : Fin M → S → α := fun i s => z (π i s) s

def ownH (u : (S → α) → ℝ) (o : S → Fin M) (z : Fin M → S → α) : ℝ := u (fun s => z (o s) s)

theorem ownH_popStep (u : (S → α) → ℝ) (π : Fin M → S → Fin M) (o : S → Fin M)
    (z : Fin M → S → α) : ownH u o (popStep π z) = ownH u (ownStep π o) z := rfl

def EventEquivar (w : E → ℝ) (π : E → Fin M → S → Fin M) : Prop :=
  ∀ σ : Equiv.Perm (Fin M), ∃ τ : E ≃ E, ∀ e, w (τ e) = w e ∧
    ∀ o, ownStep (π (τ e)) (σ ∘ o) = σ ∘ ownStep (π e) o

theorem comp_inj (σ : Equiv.Perm (Fin M)) {a b : S → Fin M} : σ ∘ a = σ ∘ b ↔ a = b :=
  (σ.injective.comp_left).eq_iff

theorem equivar_genMat {w : E → ℝ} {π : E → Fin M → S → Fin M} (h : EventEquivar w π) :
    Equivar (genMat w (fun e => ownStep (π e))) := by
  intro σ o o'
  obtain ⟨τ, hτ⟩ := h σ
  unfold genMat
  rw [← τ.sum_comp]
  refine Finset.sum_congr rfl fun e _ => ?_
  beta_reduce
  rw [(hτ e).1, (hτ e).2 o]
  simp only [comp_inj]
  congr

theorem equivar_kerMat {w : E → ℝ} {π : E → Fin M → S → Fin M} (h : EventEquivar w π) :
    Equivar (kerMat w (fun e => ownStep (π e))) := by
  intro σ o o'
  obtain ⟨τ, hτ⟩ := h σ
  unfold kerMat
  rw [← τ.sum_comp]
  refine Finset.sum_congr rfl fun e _ => ?_
  beta_reduce
  rw [(hτ e).1, (hτ e).2 o]
  simp only [comp_inj]
  congr

end Events

section Duality

variable {E : Type*} [Fintype E] {α : Type*}

theorem avgC_sum (C : PartM S M) (c : E → ℝ) (a : E → (S → Fin M) → ℝ) (b : (S → Fin M) → ℝ) :
    avgC C (fun o => ∑ e, c e * (a e o - b o)) =
      ∑ e, c e * (avgC C (a e) - avgC C b) := by
  unfold avgC
  have : ∀ o, (if cls o = C then ∑ e, c e * (a e o - b o) else 0) =
      ∑ e, c e * ((if cls o = C then a e o else 0) - (if cls o = C then b o else 0)) := by
    intro o
    by_cases ho : cls o = C <;> simp [ho]
  simp only [this]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [← Finset.mul_sum, ← mul_sub, Finset.sum_sub_distrib]
  ring

def samplingH (u : (S → α) → ℝ) (C : PartM S M) (z : Fin M → S → α) : ℝ :=
  avgC C (fun o => ownH u o z)

def popChain [Fintype (Fin M → S → α)] (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (π : E → Fin M → S → Fin M) :
    MarkovChain.RateChain (Fin M → S → α) :=
  genRateChain w hw (fun e => popStep (π e))

def partChain (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (π : E → Fin M → S → Fin M) :
    MarkovChain.RateChain (PartM S M) where
  Q C C' := lumpRate (genMat w (fun e => ownStep (π e))) C C'
  off_diag_nonneg C C' h := by
    unfold lumpRate
    refine Finset.sum_nonneg fun o' _ => ?_
    by_cases ho : cls o' = C'
    · simp only [ho, ite_true]
      refine genMat_offDiag w hw _ ?_
      intro h2
      apply h
      rw [← cls_rep C, h2, ho]
    · simp [ho]
  row_sum C := by
    unfold lumpRate
    rw [Finset.sum_comm]
    have : ∀ o' : S → Fin M, (∑ C' : PartM S M, if cls o' = C' then
        genMat w (fun e => ownStep (π e)) (rep C) o' else 0) =
        genMat w (fun e => ownStep (π e)) (rep C) o' := by
      intro o'
      simp
    simp only [this]
    exact genMat_row_sum w _ _

theorem partChain_Q (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (π : E → Fin M → S → Fin M)
    (hEq : EventEquivar w π) {C : PartM S M} {o : S → Fin M} (ho : cls o = C) (C' : PartM S M) :
    (partChain w hw π).Q C C' = ∑ o', if cls o' = C' then
      genMat w (fun e => ownStep (π e)) o o' else 0 :=
  (rowSum_class (equivar_genMat hEq) ho C').symm

theorem popChain_samplingH [Fintype (Fin M → S → α)] (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (π : E → Fin M → S → Fin M)
    (hEq : EventEquivar w π) (u : (S → α) → ℝ) (C : PartM S M) (z : Fin M → S → α) :
    (popChain w hw π).Q.mulVec (fun z' => samplingH u C z') z =
      ∑ C', (partChain w hw π).Q C C' * samplingH u C' z := by
  have h1 : (popChain w hw π).Q.mulVec (fun z' => samplingH u C z') z =
      ∑ e, w e * (avgC C (fun o => ownH u (ownStep (π e) o) z) - avgC C (fun o => ownH u o z)) := by
    change (genMat w (fun e => popStep (π e))).mulVec _ z = _
    rw [genMat_mulVec]
    rfl
  rw [h1, ← avgC_sum]
  have h2 := lump_avg (equivar_genMat hEq) C (fun o' => ownH u o' z)
  have h3 : (fun o => ∑ o', genMat w (fun e => ownStep (π e)) o o' * ownH u o' z) =
      fun o => ∑ e, w e * (ownH u (ownStep (π e) o) z - ownH u o z) := by
    funext o
    exact genMat_mulVec w (fun e => ownStep (π e)) (fun o' => ownH u o' z) o
  rw [h3] at h2
  rw [h2]
  rfl

theorem popPart_intertwine [Fintype (Fin M → S → α)] (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (π : E → Fin M → S → Fin M) (hEq : EventEquivar w π) (u : (S → α) → ℝ) :
    (popChain w hw π).Q * Matrix.of (fun (z : Fin M → S → α) (C : PartM S M) => samplingH u C z) =
      Matrix.of (fun (z : Fin M → S → α) (C : PartM S M) => samplingH u C z) *
        (partChain w hw π).Qᵀ := by
  ext z C
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have := popChain_samplingH w hw π hEq u C z
  simp only [Matrix.mulVec, dotProduct] at this
  refine this.trans (Finset.sum_congr rfl fun C' _ => ?_)
  rw [Matrix.transpose_apply, mul_comm]
  rfl

theorem partition_semigroup_duality [Fintype (Fin M → S → α)] [DecidableEq (Fin M → S → α)]
    [DecidableEq (PartM S M)] (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (π : E → Fin M → S → Fin M) (hEq : EventEquivar w π) (u : (S → α) → ℝ) (t : ℝ)
    (C : PartM S M) (z : Fin M → S → α) :
    ∑ z', (popChain w hw π).semigroup t z z' * samplingH u C z' =
      ∑ C', (partChain w hw π).semigroup t C C' * samplingH u C' z := by
  have hM : (popChain w hw π).MomentDuality (partChain w hw π)
      (Matrix.of fun z C => samplingH u C z) :=
    MarkovChain.RateChain.MomentDuality.of_generator (popPart_intertwine w hw π hEq u)
  exact hM.semigroup_apply t z C

theorem avgC_wsum (C : PartM S M) (c : E → ℝ) (a : E → (S → Fin M) → ℝ) :
    avgC C (fun o => ∑ e, c e * a e o) = ∑ e, c e * avgC C (a e) := by
  unfold avgC
  have : ∀ o, (if cls o = C then ∑ e, c e * a e o else 0) =
      ∑ e, c e * (if cls o = C then a e o else 0) := by
    intro o
    by_cases ho : cls o = C <;> simp [ho]
  simp only [this]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.mul_sum]
  ring

theorem popKer_samplingH [Fintype (Fin M → S → α)] (w : E → ℝ) (π : E → Fin M → S → Fin M)
    (hEq : EventEquivar w π) (u : (S → α) → ℝ) (C : PartM S M) (z : Fin M → S → α) :
    (kerMat w (fun e => popStep (π e))).mulVec (fun z' => samplingH u C z') z =
      ∑ C', lumpRate (kerMat w (fun e => ownStep (π e))) C C' * samplingH u C' z := by
  rw [kerMat_mulVec]
  have h1 : ∑ e, w e * samplingH u C (popStep (π e) z) =
      ∑ e, w e * avgC C (fun o => ownH u (ownStep (π e) o) z) := rfl
  rw [h1, ← avgC_wsum]
  have h2 := lump_avg (equivar_kerMat hEq) C (fun o' => ownH u o' z)
  have h3 : (fun o => ∑ o', kerMat w (fun e => ownStep (π e)) o o' * ownH u o' z) =
      fun o => ∑ e, w e * ownH u (ownStep (π e) o) z := by
    funext o
    exact kerMat_mulVec w (fun e => ownStep (π e)) (fun o' => ownH u o' z) o
  rw [h3] at h2
  rw [h2]
  rfl

def partKer (w : E → ℝ) (π : E → Fin M → S → Fin M) : Matrix (PartM S M) (PartM S M) ℝ :=
  Matrix.of fun C C' => lumpRate (kerMat w (fun e => ownStep (π e))) C C'

def partKerChain (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1)
    (π : E → Fin M → S → Fin M) : MarkovChain.FinChain (PartM S M) where
  P := partKer w π
  nonneg C C' := by
    unfold partKer lumpRate
    refine Finset.sum_nonneg fun o' _ => ?_
    by_cases h : cls o' = C'
    · simp only [h, ite_true]
      exact (kerChain w hw hsum (fun e => ownStep (π e))).nonneg _ _
    · simp [h]
  row_sum C := by
    simp only [partKer, lumpRate, Matrix.of_apply]
    rw [Finset.sum_comm]
    have : ∀ o' : S → Fin M, (∑ C' : PartM S M, if cls o' = C' then
        kerMat w (fun e => ownStep (π e)) (rep C) o' else 0) =
        kerMat w (fun e => ownStep (π e)) (rep C) o' := by
      intro o'
      simp
    simp only [this]
    exact (kerChain w hw hsum (fun e => ownStep (π e))).row_sum (rep C)

theorem popKer_intertwine [Fintype (Fin M → S → α)] (w : E → ℝ) (π : E → Fin M → S → Fin M)
    (hEq : EventEquivar w π) (u : (S → α) → ℝ) :
    kerMat w (fun e => popStep (π e)) *
        Matrix.of (fun (z : Fin M → S → α) (C : PartM S M) => samplingH u C z) =
      Matrix.of (fun (z : Fin M → S → α) (C : PartM S M) => samplingH u C z) *
        (partKer w π)ᵀ := by
  ext z C
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have := popKer_samplingH w π hEq u C z
  simp only [Matrix.mulVec, dotProduct] at this
  refine this.trans (Finset.sum_congr rfl fun C' _ => ?_)
  rw [Matrix.transpose_apply, mul_comm]
  rfl

theorem popKer_pow_samplingH [Fintype (Fin M → S → α)] [DecidableEq (Fin M → S → α)]
    [DecidableEq (PartM S M)] (w : E → ℝ) (π : E → Fin M → S → Fin M)
    (hEq : EventEquivar w π) (u : (S → α) → ℝ) (n : ℕ) (C : PartM S M) (z : Fin M → S → α) :
    ∑ z', (kerMat w (fun e => popStep (π e)) ^ n) z z' * samplingH u C z' =
      ∑ C', (partKer w π ^ n) C C' * samplingH u C' z := by
  have h := popKer_intertwine w π hEq u
  have hpow : ∀ n : ℕ, kerMat w (fun e => popStep (π e)) ^ n *
      Matrix.of (fun (z : Fin M → S → α) (C : PartM S M) => samplingH u C z) =
      Matrix.of (fun (z : Fin M → S → α) (C : PartM S M) => samplingH u C z) *
        (partKer w π)ᵀ ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
        ← pow_succ]
  have := congrFun (congrFun (hpow n) z) C
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Matrix.transpose_pow] at this
  refine this.trans (Finset.sum_congr rfl fun C' _ => ?_)
  rw [Matrix.transpose_apply, mul_comm]
  rfl

theorem partition_discrete_duality [Fintype (Fin M → S → α)] [DecidableEq (Fin M → S → α)]
    [DecidableEq (PartM S M)] (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1)
    (π : E → Fin M → S → Fin M) (hEq : EventEquivar w π) (u : (S → α) → ℝ) (n : ℕ)
    (C : PartM S M) (z : Fin M → S → α) :
    ∑ z', ((kerChain w hw hsum (fun e => popStep (π e))).stepN n) z z' * samplingH u C z' =
      ∑ C', ((partKerChain w hw hsum π).stepN n) C C' * samplingH u C' z :=
  popKer_pow_samplingH w π hEq u n C z

end Duality

end

end Rhone.Coalescent
