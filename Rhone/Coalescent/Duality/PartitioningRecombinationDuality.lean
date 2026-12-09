/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.Duality
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Setoid.Basic
public import Mathlib.Logic.Equiv.Fintype

/-!
# Partitioning-process duality for finite Moran recombination, isolated demes, and overlap

Proves exact finite-state lumping and sampling duality on an arbitrary finite site set `S`
and finite allele alphabet `α`:
- Continuous-time Moran model with general recombination partition rates `ρ : Setoid S → ℝ`
  (`recombination_moran_duality`),
- Two isolated demes with independent recombining Moran dynamics
  (`recombination_two_isolated_demes_duality`), plus a link to `IsolatedRecombiningMoranDuality`,
- Discrete partial-replacement overlap kernel (`B` uniformly chosen deaths, each offspring
  drawing a recombination partition from `p` and iid uniform pre-event parents;
  `recombination_partial_replacement_duality` and `recombination_one_replacement_overlap_duality` at `B = 1`).

Source: esser_probst_baake2016, Thm 1 Eq. (27) p. 21, sampling function Eq. (18) pp. 16–17. -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.PartitioningDuality

open Finset Matrix Rhone.MarkovChain

/-! ### Lumping of equivariant owner-map kernels to set partitions -/

/-- Set of setoids on `S` realizable as the kernel of an owner map `S → Fin M`. -/
def partSet (S : Type*) (M : ℕ) : Set (Setoid S) :=
  Set.range (fun o : S → Fin M => (Setoid.ker o : Setoid S))

/-- Unlabelled site-partition state space with at most `M` blocks. -/
abbrev PartM (S : Type*) (M : ℕ) := ↥(partSet S M)

open Classical in
instance partMFintype (S : Type*) [Fintype S] (M : ℕ) : Fintype (PartM S M) :=
  Set.Finite.fintype (s := partSet S M) (Set.finite_range _)

/-- Equivalence class (site partition) of an owner map `o : S → Fin M`. -/
def cls {S : Type*} {M : ℕ} (o : S → Fin M) : PartM S M :=
  ⟨Setoid.ker o, o, rfl⟩

/-- Permutation action on owner maps `S → Fin M`. -/
def permAct {S : Type*} {M : ℕ} (σ : Equiv.Perm (Fin M)) : (S → Fin M) ≃ (S → Fin M) where
  toFun o := σ ∘ o
  invFun o := σ.symm ∘ o
  left_inv o := by funext s; simp
  right_inv o := by funext s; simp

theorem cls_comp {S : Type*} {M : ℕ} (σ : Equiv.Perm (Fin M)) (o : S → Fin M) :
    cls (σ ∘ o) = cls o := by
  apply Subtype.ext
  ext a b
  exact σ.injective.eq_iff

theorem cls_eq_iff {S : Type*} {M : ℕ} {o₁ o₂ : S → Fin M} :
    cls o₁ = cls o₂ ↔ ∀ a b, o₁ a = o₁ b ↔ o₂ a = o₂ b := by
  constructor
  · intro h a b
    exact Iff.of_eq (congrArg (fun C : PartM S M => C.1 a b) h)
  · intro h
    apply Subtype.ext
    ext a b
    exact h a b

theorem exists_perm_of_cls_eq {S : Type*} {M : ℕ} {o₁ o₂ : S → Fin M} (h : cls o₁ = cls o₂) :
    ∃ σ : Equiv.Perm (Fin M), σ ∘ o₁ = o₂ := by
  classical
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
      exact (hk _ _).1 h1
  refine ⟨Equiv.extendSubtype (Equiv.ofBijective f hf), ?_⟩
  funext s
  have he := Equiv.extendSubtype_apply_of_mem (Equiv.ofBijective f hf) (o₁ s) ⟨s, rfl⟩
  simp only [Function.comp]
  rw [he]
  have h1 : o₁ (c ⟨o₁ s, s, rfl⟩) = o₁ s := hc ⟨o₁ s, s, rfl⟩
  exact (hk _ _).1 h1

/-- Equivariance of a matrix on owner maps under relabelling of `Fin M`. -/
def Equivar {S : Type*} {M : ℕ} (K : Matrix (S → Fin M) (S → Fin M) ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin M)) (o o' : S → Fin M), K (σ ∘ o) (σ ∘ o') = K o o'

/-- Representative owner map of a site partition `C : PartM S M`. -/
def rep {S : Type*} {M : ℕ} (C : PartM S M) : S → Fin M :=
  Classical.choose C.2

theorem cls_rep {S : Type*} {M : ℕ} (C : PartM S M) : cls (rep C) = C :=
  Subtype.ext (Classical.choose_spec C.2)

open Classical in
/-- Number of owner maps realizing partition `C`. -/
def classSize {S : Type*} [Fintype S] {M : ℕ} (C : PartM S M) : ℝ :=
  ((univ : Finset (S → Fin M)).filter (fun o => cls o = C)).card

open Classical in
theorem classSize_pos {S : Type*} [Fintype S] {M : ℕ} (C : PartM S M) :
    0 < classSize C := by
  unfold classSize
  exact_mod_cast Finset.card_pos.2 ⟨rep C, by simp [cls_rep]⟩

open Classical in
/-- Lumped transition rate/probability between unlabelled partitions. -/
def lumpRate {S : Type*} [Fintype S] {M : ℕ}
    (K : Matrix (S → Fin M) (S → Fin M) ℝ) (C C' : PartM S M) : ℝ :=
  ∑ o' : S → Fin M, if cls o' = C' then K (rep C) o' else 0

open Classical in
/-- Column sum of `K` over the fiber of partition `C`. -/
def colSum {S : Type*} [Fintype S] {M : ℕ}
    (K : Matrix (S → Fin M) (S → Fin M) ℝ) (C : PartM S M) (o' : S → Fin M) : ℝ :=
  ∑ o : S → Fin M, if cls o = C then K o o' else 0

open Classical in
/-- Uniform average of a function on owner maps over the fiber of partition `C`. -/
def avgC {S : Type*} [Fintype S] {M : ℕ} (C : PartM S M) (h : (S → Fin M) → ℝ) : ℝ :=
  (classSize C)⁻¹ * ∑ o : S → Fin M, if cls o = C then h o else 0

open Classical in
theorem rowSum_class {S : Type*} [Fintype S] {M : ℕ}
    {K : Matrix (S → Fin M) (S → Fin M) ℝ} (hK : Equivar K)
    {C : PartM S M} {o : S → Fin M} (ho : cls o = C) (C' : PartM S M) :
    (∑ o' : S → Fin M, if cls o' = C' then K o o' else 0) = lumpRate K C C' := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_cls_eq ((cls_rep C).trans ho.symm)
  unfold lumpRate
  rw [← hσ, ← (permAct σ).sum_comp]
  refine sum_congr rfl fun o'' _ => ?_
  have h1 : permAct σ o'' = σ ∘ o'' := rfl
  rw [h1, cls_comp, hK]

open Classical in
theorem colSum_class {S : Type*} [Fintype S] {M : ℕ}
    {K : Matrix (S → Fin M) (S → Fin M) ℝ} (hK : Equivar K) (C : PartM S M)
    {o₁ o₂ : S → Fin M} (h : cls o₁ = cls o₂) :
    colSum K C o₁ = colSum K C o₂ := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_cls_eq h
  unfold colSum
  symm
  rw [← hσ, ← (permAct σ).sum_comp]
  refine sum_congr rfl fun o'' _ => ?_
  have h1 : permAct σ o'' = σ ∘ o'' := rfl
  rw [h1, cls_comp, hK]

open Classical in
private theorem sum_cls_fiber {S : Type*} [Fintype S] {M : ℕ}
    (f : PartM S M → ℝ) (g : (S → Fin M) → ℝ) :
    (∑ o : S → Fin M, f (cls o) * g o) =
      ∑ C : PartM S M, f C * ∑ o : S → Fin M, if cls o = C then g o else 0 := by
  symm
  trans (∑ C : PartM S M, ∑ o : S → Fin M, if cls o = C then f C * g o else 0)
  · refine sum_congr rfl fun C _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun o _ => ?_
    by_cases ho : cls o = C
    · rw [ite_eq_left ho, ite_eq_left ho]
    · rw [ite_eq_right ho, ite_eq_right ho, mul_zero]
  · rw [sum_comm]
    refine sum_congr rfl fun o _ => ?_
    rw [sum_ite_eq, ite_eq_left (mem_univ (cls o))]

open Classical in
theorem classSize_mul_lump {S : Type*} [Fintype S] {M : ℕ}
    {K : Matrix (S → Fin M) (S → Fin M) ℝ} (hK : Equivar K) (C C' : PartM S M) :
    classSize C * lumpRate K C C' = classSize C' * colSum K C (rep C') := by
  have h1 : (∑ o : S → Fin M,
        if cls o = C then ∑ o' : S → Fin M, if cls o' = C' then K o o' else 0 else 0) =
      classSize C * lumpRate K C C' := by
    have heq : ∀ o : S → Fin M,
        (if cls o = C then ∑ o' : S → Fin M, if cls o' = C' then K o o' else 0 else 0) =
        if cls o = C then lumpRate K C C' else 0 := by
      intro o
      by_cases ho : cls o = C
      · rw [ite_eq_left ho, ite_eq_left ho, rowSum_class hK ho]
      · rw [ite_eq_right ho, ite_eq_right ho]
    rw [sum_congr rfl fun o _ => heq o, ← sum_filter, sum_const, nsmul_eq_mul, classSize]
  have h2 : (∑ o : S → Fin M,
        if cls o = C then ∑ o' : S → Fin M, if cls o' = C' then K o o' else 0 else 0) =
      classSize C' * colSum K C (rep C') := by
    have heq : ∀ o : S → Fin M,
        (if cls o = C then ∑ o' : S → Fin M, if cls o' = C' then K o o' else 0 else 0) =
        ∑ o' : S → Fin M, if cls o' = C' then (if cls o = C then K o o' else 0) else 0 := by
      intro o
      by_cases ho : cls o = C
      · rw [ite_eq_left ho]
        refine sum_congr rfl fun o' _ => ?_
        rw [ite_eq_left ho]
      · rw [ite_eq_right ho]
        symm
        refine sum_eq_zero fun o' _ => ?_
        rw [ite_eq_right ho, ite_self]
    rw [sum_congr rfl fun o _ => heq o, sum_comm]
    have heq2 : ∀ o' : S → Fin M,
        (∑ o : S → Fin M, if cls o' = C' then (if cls o = C then K o o' else 0) else 0) =
        if cls o' = C' then colSum K C (rep C') else 0 := by
      intro o'
      by_cases ho : cls o' = C'
      · rw [ite_eq_left ho]
        have hsum : (∑ o : S → Fin M,
            if cls o' = C' then (if cls o = C then K o o' else 0) else 0) =
            colSum K C o' := by
          unfold colSum
          refine sum_congr rfl fun o _ => ?_
          rw [ite_eq_left ho]
        rw [hsum]
        exact colSum_class hK C (ho.trans (cls_rep C').symm)
      · rw [ite_eq_right ho]
        refine sum_eq_zero fun o _ => ?_
        rw [ite_eq_right ho]
    rw [sum_congr rfl fun o' _ => heq2 o', ← sum_filter, sum_const, nsmul_eq_mul, classSize]
  rw [← h1, h2]

open Classical in
theorem lump_avg {S : Type*} [Fintype S] {M : ℕ}
    {K : Matrix (S → Fin M) (S → Fin M) ℝ} (hK : Equivar K)
    (C : PartM S M) (h : (S → Fin M) → ℝ) :
    avgC C (fun o => ∑ o' : S → Fin M, K o o' * h o') =
      ∑ C' : PartM S M, lumpRate K C C' * avgC C' h := by
  have hn := (classSize_pos C).ne'
  have hL : (∑ o : S → Fin M, if cls o = C then ∑ o' : S → Fin M, K o o' * h o' else 0) =
      ∑ C' : PartM S M, (classSize C * lumpRate K C C' / classSize C') *
        ∑ o' : S → Fin M, if cls o' = C' then h o' else 0 := by
    have e1 : (∑ o : S → Fin M, if cls o = C then ∑ o' : S → Fin M, K o o' * h o' else 0) =
        ∑ o' : S → Fin M, colSum K C o' * h o' := by
      unfold colSum
      simp only [sum_mul, ite_mul, zero_mul]
      rw [sum_comm]
      refine sum_congr rfl fun o _ => ?_
      by_cases ho : cls o = C <;> simp [ho]
    rw [e1]
    have e2 : ∀ o' : S → Fin M, colSum K C o' = (fun C' => colSum K C (rep C')) (cls o') :=
      fun o' => colSum_class hK C (cls_rep (cls o')).symm
    rw [sum_congr rfl fun o' _ => congrArg (· * h o') (e2 o'),
      sum_cls_fiber (fun C' => colSum K C (rep C')) h]
    refine sum_congr rfl fun C' _ => ?_
    have hcm := classSize_mul_lump hK C C'
    have hp := (classSize_pos C').ne'
    congr 1
    field_simp
    linarith
  unfold avgC
  rw [hL, mul_sum]
  refine sum_congr rfl fun C' _ => ?_
  have hp := (classSize_pos C').ne'
  field_simp

/-! ### Generic event-driven forward/backward generator and kernel duality -/

open Classical in
def genMat {X E : Type*} [Fintype E] (w : E → ℝ) (step : E → X → X) : Matrix X X ℝ :=
  fun x y => ∑ e : E, w e * ((if y = step e x then 1 else 0) - (if y = x then 1 else 0))

theorem genMat_mulVec {X E : Type*} [Fintype X] [Fintype E]
    (w : E → ℝ) (step : E → X → X) (f : X → ℝ) (x : X) :
    (genMat w step).mulVec f x = ∑ e : E, w e * (f (step e x) - f x) := by
  classical
  simp only [Matrix.mulVec, dotProduct, genMat, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [mul_assoc, ← mul_sum, sub_mul, sum_sub_distrib, ite_mul, one_mul,
    zero_mul, sum_ite_eq', mem_univ, ite_true]

open Classical in
def kerMat {X E : Type*} [Fintype E] (w : E → ℝ) (step : E → X → X) : Matrix X X ℝ :=
  fun x y => ∑ e : E, w e * (if y = step e x then 1 else 0)

theorem kerMat_mulVec {X E : Type*} [Fintype X] [Fintype E]
    (w : E → ℝ) (step : E → X → X) (f : X → ℝ) (x : X) :
    (kerMat w step).mulVec f x = ∑ e : E, w e * f (step e x) := by
  classical
  simp only [Matrix.mulVec, dotProduct, kerMat, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [mul_assoc, ← mul_sum, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

def genRateChain {X E : Type*} [Fintype X] [Fintype E]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (step : E → X → X) : RateChain X where
  Q := genMat w step
  off_diag_nonneg x y h := by
    classical
    unfold genMat
    refine sum_nonneg fun e _ => mul_nonneg (hw e) ?_
    have hyx : y ≠ x := h.symm
    simp only [hyx, ite_false, sub_zero]
    split_ifs <;> norm_num
  row_sum x := by
    have h := genMat_mulVec w step (fun _ => 1) x
    simp only [Matrix.mulVec, dotProduct, mul_one, sub_self, mul_zero, sum_const_zero] at h
    exact h

def kerFinChain {X E : Type*} [Fintype X] [Fintype E]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e : E, w e = 1) (step : E → X → X) :
    FinChain X where
  P := kerMat w step
  nonneg x y := by
    classical
    refine sum_nonneg fun e _ => mul_nonneg (hw e) ?_
    split_ifs <;> norm_num
  row_sum x := by
    have h := kerMat_mulVec w step (fun _ => 1) x
    simp only [Matrix.mulVec, dotProduct, mul_one] at h
    rw [h, hsum]

/-- Backward owner-map update under parent assignment `π : Fin M → S → Fin M`. -/
def ownStep {S : Type*} {M : ℕ} (π : Fin M → S → Fin M) (o : S → Fin M) : S → Fin M :=
  fun s => π (o s) s

/-- Forward population update under parent assignment `π : Fin M → S → Fin M`. -/
def popStep {S α : Type*} {M : ℕ} (π : Fin M → S → Fin M) (z : Fin M → S → α) :
    Fin M → S → α :=
  fun i s => z (π i s) s

/-- Labelled sampling observable `u(z_{o(s)}(s))_{s ∈ S}`. -/
def ownH {S α : Type*} {M : ℕ} (u : (S → α) → ℝ) (o : S → Fin M) (z : Fin M → S → α) : ℝ :=
  u (fun s => z (o s) s)

/-- Unlabelled partition sampling function `H_{C, u}(z)` (EPB Eq. 18). -/
def samplingH {S α : Type*} [Fintype S] {M : ℕ} (u : (S → α) → ℝ)
    (C : PartM S M) (z : Fin M → S → α) : ℝ :=
  avgC C (fun o => ownH u o z)

/-- Equivariance hypothesis for weighted parent-assignment events. -/
def EventEquivar {S E : Type*} {M : ℕ} (w : E → ℝ) (π : E → Fin M → S → Fin M) : Prop :=
  ∀ σ : Equiv.Perm (Fin M), ∃ τ : E ≃ E, ∀ e, w (τ e) = w e ∧
    ∀ o : S → Fin M, ownStep (π (τ e)) (σ ∘ o) = σ ∘ ownStep (π e) o

private theorem comp_inj {S : Type*} {M : ℕ} (σ : Equiv.Perm (Fin M))
    {a b : S → Fin M} : σ ∘ a = σ ∘ b ↔ a = b :=
  σ.injective.comp_left.eq_iff

theorem equivar_genMat {S E : Type*} [Fintype E] {M : ℕ}
    {w : E → ℝ} {π : E → Fin M → S → Fin M} (h : EventEquivar w π) :
    Equivar (genMat w (fun e => ownStep (π e))) := by
  classical
  intro σ o o'
  obtain ⟨τ, hτ⟩ := h σ
  unfold genMat
  rw [← τ.sum_comp]
  refine sum_congr rfl fun e _ => ?_
  dsimp only
  simp only [(hτ e).1, (hτ e).2 o, comp_inj]

theorem equivar_kerMat {S E : Type*} [Fintype E] {M : ℕ}
    {w : E → ℝ} {π : E → Fin M → S → Fin M} (h : EventEquivar w π) :
    Equivar (kerMat w (fun e => ownStep (π e))) := by
  classical
  intro σ o o'
  obtain ⟨τ, hτ⟩ := h σ
  unfold kerMat
  rw [← τ.sum_comp]
  refine sum_congr rfl fun e _ => ?_
  dsimp only
  simp only [(hτ e).1, (hτ e).2 o, comp_inj]

def popRateChain {S E α : Type*} {M : ℕ} [Fintype E] [Fintype (Fin M → S → α)]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (π : E → Fin M → S → Fin M) :
    RateChain (Fin M → S → α) :=
  genRateChain w hw (fun e => popStep (π e))

def partRateChain {S E : Type*} [Fintype S] [Fintype E] {M : ℕ}
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (π : E → Fin M → S → Fin M) :
    RateChain (PartM S M) where
  Q C C' := lumpRate (genMat w (fun e => ownStep (π e))) C C'
  off_diag_nonneg C C' h := by
    classical
    refine sum_nonneg fun o' _ => ?_
    split_ifs with ho'
    · have hne : rep C ≠ o' := fun e => h ((cls_rep C).symm.trans (by rw [e, ho']))
      refine sum_nonneg fun e _ => mul_nonneg (hw e) ?_
      have hne' : o' ≠ rep C := hne.symm
      simp only [hne', ite_false, sub_zero]
      split_ifs <;> norm_num
    · exact le_rfl
  row_sum C := by
    classical
    unfold lumpRate
    rw [sum_comm]
    have h1 : ∀ o' : S → Fin M,
        (∑ C' : PartM S M,
          if cls o' = C' then genMat w (fun e => ownStep (π e)) (rep C) o' else 0) =
        genMat w (fun e => ownStep (π e)) (rep C) o' := fun o' => by
      simp [sum_ite_eq]
    simp_rw [h1]
    have h := genMat_mulVec w (fun e => ownStep (π e)) (fun _ => 1) (rep C)
    simp only [Matrix.mulVec, dotProduct, mul_one, sub_self, mul_zero, sum_const_zero] at h
    exact h

def popFinChain {S E α : Type*} {M : ℕ} [Fintype E] [Fintype (Fin M → S → α)]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e : E, w e = 1) (π : E → Fin M → S → Fin M) :
    FinChain (Fin M → S → α) :=
  kerFinChain w hw hsum (fun e => popStep (π e))

def partFinChain {S E : Type*} [Fintype S] [Fintype E] {M : ℕ}
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e : E, w e = 1) (π : E → Fin M → S → Fin M) :
    FinChain (PartM S M) where
  P C C' := lumpRate (kerMat w (fun e => ownStep (π e))) C C'
  nonneg C C' := by
    classical
    refine sum_nonneg fun o' _ => ?_
    split_ifs
    · refine sum_nonneg fun e _ => mul_nonneg (hw e) ?_
      split_ifs <;> norm_num
    · exact le_rfl
  row_sum C := by
    classical
    unfold lumpRate
    rw [sum_comm]
    have h1 : ∀ o' : S → Fin M,
        (∑ C' : PartM S M,
          if cls o' = C' then kerMat w (fun e => ownStep (π e)) (rep C) o' else 0) =
        kerMat w (fun e => ownStep (π e)) (rep C) o' := fun o' => by
      simp [sum_ite_eq]
    simp_rw [h1]
    have h := kerMat_mulVec w (fun e => ownStep (π e)) (fun _ => 1) (rep C)
    simp only [Matrix.mulVec, dotProduct, mul_one] at h
    rw [h, hsum]

theorem popPart_rate_intertwine {S E α : Type*} {M : ℕ} [Fintype S] [Fintype E]
    [Fintype (Fin M → S → α)] (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (π : E → Fin M → S → Fin M) (hEq : EventEquivar w π) (u : (S → α) → ℝ) :
    (popRateChain w hw π).Q * Matrix.of (fun z C => samplingH u C z) =
      Matrix.of (fun z C => samplingH u C z) * (partRateChain w hw π).Qᵀ := by
  classical
  let H : Matrix (Fin M → S → α) (PartM S M) ℝ := Matrix.of (fun z C => samplingH u C z)
  ext z C
  have hL : (((popRateChain w hw π).Q * H : Matrix _ _ _) z C) =
      ∑ e : E, w e * (samplingH u C (popStep (π e) z) - samplingH u C z) :=
    genMat_mulVec w (fun e => popStep (π e)) (fun z' => samplingH u C z') z
  have hR : ((H * (partRateChain w hw π).Qᵀ : Matrix _ _ _) z C) =
      ∑ C' : PartM S M, lumpRate (genMat w (fun e => ownStep (π e))) C C' *
        samplingH u C' z := by
    simp only [H, Matrix.mul_apply, Matrix.of_apply, partRateChain]
    exact sum_congr rfl fun C' _ => mul_comm _ _
  change ((popRateChain w hw π).Q * H : Matrix _ _ _) z C =
    (H * (partRateChain w hw π).Qᵀ : Matrix _ _ _) z C
  rw [hL, hR]
  have havg :
      (∑ e : E, w e * (samplingH u C (popStep (π e) z) - samplingH u C z)) =
      avgC C (fun o => ∑ e : E, w e * (ownH u (ownStep (π e) o) z - ownH u o z)) := by
    unfold samplingH avgC
    have hs : ∀ e : E,
        w e * ((classSize C)⁻¹ * (∑ o, if cls o = C then ownH u o (popStep (π e) z) else 0) -
          (classSize C)⁻¹ * (∑ o, if cls o = C then ownH u o z else 0)) =
        (classSize C)⁻¹ * ∑ o : S → Fin M,
          if cls o = C then w e * (ownH u (ownStep (π e) o) z - ownH u o z) else 0 := by
      intro e
      rw [← mul_sub, ← sum_sub_distrib, mul_left_comm, mul_sum]
      congr 1
      refine sum_congr rfl fun o _ => ?_
      by_cases ho : cls o = C
      · simp only [ho, ite_true]; rfl
      · simp [ho]
    simp_rw [hs, ← mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun o _ => ?_
    by_cases ho : cls o = C <;> simp [ho]
  rw [havg]
  have hown : ∀ o : S → Fin M,
      (∑ e : E, w e * (ownH u (ownStep (π e) o) z - ownH u o z)) =
      ∑ o' : S → Fin M, genMat w (fun e => ownStep (π e)) o o' * ownH u o' z :=
    fun o => (genMat_mulVec w (fun e => ownStep (π e)) (fun o' => ownH u o' z) o).symm
  simp_rw [hown]
  exact lump_avg (equivar_genMat hEq) C (fun o' => ownH u o' z)

theorem popPart_fin_intertwine {S E α : Type*} {M : ℕ} [Fintype S] [Fintype E]
    [Fintype (Fin M → S → α)] (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e : E, w e = 1)
    (π : E → Fin M → S → Fin M) (hEq : EventEquivar w π) (u : (S → α) → ℝ) :
    (popFinChain w hw hsum π).P * Matrix.of (fun z C => samplingH u C z) =
      Matrix.of (fun z C => samplingH u C z) * (partFinChain w hw hsum π).Pᵀ := by
  classical
  let H : Matrix (Fin M → S → α) (PartM S M) ℝ := Matrix.of (fun z C => samplingH u C z)
  ext z C
  have hL : (((popFinChain w hw hsum π).P * H : Matrix _ _ _) z C) =
      ∑ e : E, w e * samplingH u C (popStep (π e) z) :=
    kerMat_mulVec w (fun e => popStep (π e)) (fun z' => samplingH u C z') z
  have hR : ((H * (partFinChain w hw hsum π).Pᵀ : Matrix _ _ _) z C) =
      ∑ C' : PartM S M, lumpRate (kerMat w (fun e => ownStep (π e))) C C' *
        samplingH u C' z := by
    simp only [H, Matrix.mul_apply, Matrix.of_apply, partFinChain]
    exact sum_congr rfl fun C' _ => mul_comm _ _
  change ((popFinChain w hw hsum π).P * H : Matrix _ _ _) z C =
    (H * (partFinChain w hw hsum π).Pᵀ : Matrix _ _ _) z C
  rw [hL, hR]
  have havg :
      (∑ e : E, w e * samplingH u C (popStep (π e) z)) =
      avgC C (fun o => ∑ e : E, w e * ownH u (ownStep (π e) o) z) := by
    unfold samplingH avgC
    have hs : ∀ e : E,
        w e * ((classSize C)⁻¹ * ∑ o : S → Fin M,
            if cls o = C then ownH u o (popStep (π e) z) else 0) =
        (classSize C)⁻¹ * ∑ o : S → Fin M,
          if cls o = C then w e * ownH u (ownStep (π e) o) z else 0 := by
      intro e
      rw [mul_left_comm, mul_sum]
      congr 1
      refine sum_congr rfl fun o _ => ?_
      by_cases ho : cls o = C
      · simp only [ho, ite_true]; rfl
      · simp [ho]
    simp_rw [hs, ← mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun o _ => ?_
    by_cases ho : cls o = C <;> simp [ho]
  rw [havg]
  have hown : ∀ o : S → Fin M,
      (∑ e : E, w e * ownH u (ownStep (π e) o) z) =
      ∑ o' : S → Fin M, kerMat w (fun e => ownStep (π e)) o o' * ownH u o' z :=
    fun o => (kerMat_mulVec w (fun e => ownStep (π e)) (fun o' => ownH u o' z) o).symm
  simp_rw [hown]
  exact lump_avg (equivar_kerMat hEq) C (fun o' => ownH u o' z)

/-! ### Continuous-time Moran with general recombination and two isolated demes -/

open Classical in
local instance setoidFintype (S : Type*) [Fintype S] : Fintype (Setoid S) :=
  haveI : Finite (Setoid S) := Finite.of_injective (fun r : Setoid S => r.r)
    (fun _ _ h => Setoid.ext fun x y => Iff.of_eq (congrFun (congrFun h x) y))
  Fintype.ofFinite _

/-- Event data for continuous-time Moran recombination: partition `A`, dying copy `j`,
and parent choices `Quotient A → Fin M`. -/
abbrev EpbEvent (S : Type*) (M : ℕ) := Σ A : Setoid S, Fin M × (Quotient A → Fin M)

open Classical in
def epbWeight {S : Type*} [Fintype S] (ρ : Setoid S → ℝ) (M : ℕ) (e : EpbEvent S M) : ℝ :=
  ρ e.1 * (1 / (M : ℝ)) ^ Fintype.card (Quotient e.1)

def epbMap {S : Type*} (M : ℕ) (e : EpbEvent S M) (i : Fin M) (s : S) : Fin M :=
  if i = e.2.1 then e.2.2 (Quotient.mk e.1 s) else i

theorem epbWeight_nonneg {S : Type*} [Fintype S] {ρ : Setoid S → ℝ}
    (hρ : ∀ A, 0 ≤ ρ A) (M : ℕ) (e : EpbEvent S M) : 0 ≤ epbWeight ρ M e :=
  mul_nonneg (hρ _) (pow_nonneg (by positivity) _)

def epbPerm {S : Type*} {M : ℕ} (σ : Equiv.Perm (Fin M)) : EpbEvent S M ≃ EpbEvent S M :=
  Equiv.sigmaCongrRight fun A =>
    Equiv.prodCongr σ (Equiv.arrowCongr (Equiv.refl (Quotient A)) σ)

theorem recombination_equivar {S : Type*} [Fintype S] {M : ℕ} (ρ : Setoid S → ℝ) :
    EventEquivar (epbWeight ρ M) (epbMap M : EpbEvent S M → Fin M → S → Fin M) := by
  intro σ
  refine ⟨epbPerm σ, fun e => ⟨rfl, fun o => ?_⟩⟩
  funext s
  obtain ⟨A, j, par⟩ := e
  have hτ : epbPerm σ ⟨A, j, par⟩ = ⟨A, σ j, σ ∘ par⟩ := rfl
  rw [hτ]
  by_cases h : o s = j <;> simp [ownStep, epbMap, h]

open Classical in
def epbPopChain {S : Type*} [Fintype S] (M : ℕ) (α : Type*) [Fintype α]
    (ρ : Setoid S → ℝ) (hρ : ∀ A, 0 ≤ ρ A) : RateChain (Fin M → S → α) :=
  popRateChain (epbWeight ρ M) (epbWeight_nonneg hρ M) (epbMap M)

open Classical in
def epbPartChain {S : Type*} [Fintype S] (M : ℕ)
    (ρ : Setoid S → ℝ) (hρ : ∀ A, 0 ≤ ρ A) : RateChain (PartM S M) :=
  partRateChain (epbWeight ρ M) (epbWeight_nonneg hρ M) (epbMap M)

open Classical in
/-- Continuous-time Moran with general recombination vs partitioning process duality. -/
theorem recombination_moran_duality {S α : Type*} [Fintype S] [Fintype α] (M : ℕ)
    (ρ : Setoid S → ℝ) (hρ : ∀ A, 0 ≤ ρ A) (u : (S → α) → ℝ) :
    (epbPopChain M α ρ hρ).MomentDuality (epbPartChain M ρ hρ)
      (Matrix.of fun z C => samplingH u C z) :=
  RateChain.MomentDuality.of_generator
    (popPart_rate_intertwine (epbWeight ρ M) (epbWeight_nonneg hρ M) (epbMap M)
      (recombination_equivar ρ) u)

open Classical in
/-- Generator of two independent continuous-time Markov chains. -/
def prodQ {X₁ X₂ : Type*} (Q₁ : Matrix X₁ X₁ ℝ) (Q₂ : Matrix X₂ X₂ ℝ) :
    Matrix (X₁ × X₂) (X₁ × X₂) ℝ :=
  fun x y => (if x.2 = y.2 then Q₁ x.1 y.1 else 0) + (if x.1 = y.1 then Q₂ x.2 y.2 else 0)

open Classical in
def prodRateChain {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂]
    (R₁ : RateChain X₁) (R₂ : RateChain X₂) : RateChain (X₁ × X₂) where
  Q := prodQ R₁.Q R₂.Q
  off_diag_nonneg x y h := by
    unfold prodQ
    by_cases h2 : x.2 = y.2
    · by_cases h1 : x.1 = y.1
      · exact absurd (Prod.ext h1 h2) h
      · simp only [h2, h1, ite_true, ite_false, add_zero]
        exact R₁.off_diag_nonneg _ _ h1
    · by_cases h1 : x.1 = y.1
      · simp only [h2, h1, ite_true, ite_false, zero_add]
        exact R₂.off_diag_nonneg _ _ h2
      · simp [h1, h2]
  row_sum x := by
    simp only [prodQ, Fintype.sum_prod_type, sum_add_distrib]
    have a : ∑ y₁, ∑ y₂, (if x.2 = y₂ then R₁.Q x.1 y₁ else 0) = ∑ y₁, R₁.Q x.1 y₁ :=
      sum_congr rfl fun _ _ => by simp
    have b : ∑ y₁, ∑ y₂, (if x.1 = y₁ then R₂.Q x.2 y₂ else 0) = ∑ y₂, R₂.Q x.2 y₂ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => by simp
    rw [a, b, R₁.row_sum, R₂.row_sum, add_zero]

theorem prod_rate_intertwine {X₁ X₂ Y₁ Y₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    {Q₁ : Matrix X₁ X₁ ℝ} {Q₂ : Matrix X₂ X₂ ℝ}
    {P₁ : Matrix Y₁ Y₁ ℝ} {P₂ : Matrix Y₂ Y₂ ℝ}
    {H₁ : Matrix X₁ Y₁ ℝ} {H₂ : Matrix X₂ Y₂ ℝ}
    (h₁ : Q₁ * H₁ = H₁ * P₁ᵀ) (h₂ : Q₂ * H₂ = H₂ * P₂ᵀ) :
    prodQ Q₁ Q₂ * Matrix.of (fun (x : X₁ × X₂) (p : Y₁ × Y₂) => H₁ x.1 p.1 * H₂ x.2 p.2) =
      Matrix.of (fun (x : X₁ × X₂) (p : Y₁ × Y₂) => H₁ x.1 p.1 * H₂ x.2 p.2) *
        (prodQ P₁ P₂)ᵀ := by
  classical
  ext ⟨x₁, x₂⟩ ⟨p₁, p₂⟩
  have e₁ := congrFun (congrFun h₁ x₁) p₁
  have e₂ := congrFun (congrFun h₂ x₂) p₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at e₁ e₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, prodQ,
    Fintype.sum_prod_type, add_mul, mul_add, sum_add_distrib]
  have a1 : ∑ y₁, ∑ y₂, (if x₂ = y₂ then Q₁ x₁ y₁ else 0) * (H₁ y₁ p₁ * H₂ y₂ p₂) =
      (∑ y₁, Q₁ x₁ y₁ * H₁ y₁ p₁) * H₂ x₂ p₂ := by
    simp [sum_mul, ite_mul, mul_assoc]
  have a2 : ∑ y₁, ∑ y₂, (if x₁ = y₁ then Q₂ x₂ y₂ else 0) * (H₁ y₁ p₁ * H₂ y₂ p₂) =
      H₁ x₁ p₁ * ∑ y₂, Q₂ x₂ y₂ * H₂ y₂ p₂ := by
    simp [mul_sum, ite_mul, mul_left_comm]
  have b1 : ∑ y₁, ∑ y₂, H₁ x₁ y₁ * H₂ x₂ y₂ * (if p₂ = y₂ then P₁ p₁ y₁ else 0) =
      (∑ y₁, H₁ x₁ y₁ * P₁ p₁ y₁) * H₂ x₂ p₂ := by
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have b2 : ∑ y₁, ∑ y₂, H₁ x₁ y₁ * H₂ x₂ y₂ * (if p₁ = y₁ then P₂ p₂ y₂ else 0) =
      H₁ x₁ p₁ * ∑ y₂, H₂ x₂ y₂ * P₂ p₂ y₂ := by
    simp [mul_sum, mul_ite, mul_assoc]
  rw [a1, a2, b1, b2, e₁, e₂]

open Classical in
/-- Two isolated demes with independent finite neutral Moran recombination dynamics
and product partitioning-process duality for `H₁ * H₂` on an arbitrary finite site set `S`
-/
theorem recombination_two_isolated_demes_duality {S α : Type*} [Fintype S] [Fintype α]
    (M₁ M₂ : ℕ) (ρ₁ ρ₂ : Setoid S → ℝ) (hρ₁ : ∀ A, 0 ≤ ρ₁ A) (hρ₂ : ∀ A, 0 ≤ ρ₂ A)
    (u₁ u₂ : (S → α) → ℝ) :
    (prodRateChain (epbPopChain M₁ α ρ₁ hρ₁) (epbPopChain M₂ α ρ₂ hρ₂)).MomentDuality
      (prodRateChain (epbPartChain M₁ ρ₁ hρ₁) (epbPartChain M₂ ρ₂ hρ₂))
      (Matrix.of fun (z : (Fin M₁ → S → α) × (Fin M₂ → S → α))
        (C : PartM S M₁ × PartM S M₂) => samplingH u₁ C.1 z.1 * samplingH u₂ C.2 z.2) :=
  RateChain.MomentDuality.of_generator
    (prod_rate_intertwine
      (popPart_rate_intertwine _ _ _ (recombination_equivar ρ₁) u₁)
      (popPart_rate_intertwine _ _ _ (recombination_equivar ρ₂) u₂))

/-! ### Discrete partial-replacement overlap kernel -/

/-- Offspring recombination choice: partition `A` and parent labels `Quotient A → Fin M`. -/
abbrev PrData (S : Type*) (M : ℕ) := Σ A : Setoid S, (Quotient A → Fin M)

/-- Partial-replacement event: subset `D` of replaced copies and per-copy offspring data. -/
abbrev PrEvent (S : Type*) (M : ℕ) := Finset (Fin M) × (Fin M → PrData S M)

open Classical in
def prQ {S : Type*} [Fintype S] (M : ℕ) (p : Setoid S → ℝ) (d : PrData S M) : ℝ :=
  p d.1 * (1 / (M : ℝ)) ^ Fintype.card (Quotient d.1)

open Classical in
def prFactor {S : Type*} [Fintype S] (M : ℕ) (p : Setoid S → ℝ)
    (D : Finset (Fin M)) (i : Fin M) (d : PrData S M) : ℝ :=
  if i ∈ D then prQ M p d else 1 / (Fintype.card (PrData S M) : ℝ)

open Classical in
def prWeight {S : Type*} [Fintype S] (M : ℕ) (lam : Finset (Fin M) → ℝ)
    (p : Setoid S → ℝ) (e : PrEvent S M) : ℝ :=
  lam e.1 * ∏ i : Fin M, prFactor M p e.1 i (e.2 i)

def prMap {S : Type*} (M : ℕ) (e : PrEvent S M) (i : Fin M) (s : S) : Fin M :=
  if i ∈ e.1 then (e.2 i).2 (Quotient.mk (e.2 i).1 s) else i

def prPerm {S : Type*} {M : ℕ} (σ : Equiv.Perm (Fin M)) : PrEvent S M ≃ PrEvent S M :=
  Equiv.prodCongr (Equiv.finsetCongr σ)
    (Equiv.arrowCongr σ
      (Equiv.sigmaCongrRight fun A => Equiv.arrowCongr (Equiv.refl (Quotient A)) σ))

theorem prWeight_nonneg {S : Type*} [Fintype S] (M : ℕ)
    {lam : Finset (Fin M) → ℝ} (hlam : ∀ D, 0 ≤ lam D)
    {p : Setoid S → ℝ} (hp : ∀ A, 0 ≤ p A) (e : PrEvent S M) :
    0 ≤ prWeight M lam p e := by
  classical
  unfold prWeight
  refine mul_nonneg (hlam _) (prod_nonneg fun i _ => ?_)
  unfold prFactor prQ
  split_ifs
  · exact mul_nonneg (hp _) (pow_nonneg (by positivity) _)
  · positivity

open Classical in
theorem prWeight_sum {S : Type*} [Fintype S] {M : ℕ} (hM : 0 < M)
    {lam : Finset (Fin M) → ℝ} (hlam : ∑ D : Finset (Fin M), lam D = 1)
    {p : Setoid S → ℝ} (hp : ∑ A : Setoid S, p A = 1) :
    ∑ e : PrEvent S M, prWeight M lam p e = 1 := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hQsum : ∑ d : PrData S M, prQ M p d = 1 := by
    rw [Fintype.sum_sigma]
    have hinner : ∀ A : Setoid S,
        ∑ f : Quotient A → Fin M, prQ M p ⟨A, f⟩ = p A := by
      intro A
      dsimp only [prQ]
      trans ((Finset.univ : Finset (Quotient A → Fin M)).card •
          (p A * (1 / (M : ℝ)) ^ Fintype.card (Quotient A)))
      · exact Finset.sum_const (p A * (1 / (M : ℝ)) ^ Fintype.card (Quotient A))
      · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
          one_div, inv_pow, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ hM0), mul_one]
    simp_rw [hinner, hp]
  have hNE : Nonempty (PrData S M) := ⟨⟨⊤, fun _ => ⟨0, hM⟩⟩⟩
  have hC0 : (Fintype.card (PrData S M) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hFsum : ∀ (D : Finset (Fin M)) (i : Fin M),
      ∑ d : PrData S M, prFactor M p D i d = 1 := by
    intro D i
    unfold prFactor
    by_cases hi : i ∈ D
    · simp only [hi, ite_true, hQsum]
    · simp only [hi, ite_false, sum_const, card_univ, nsmul_eq_mul, one_div]
      exact mul_inv_cancel₀ hC0
  unfold prWeight
  rw [Fintype.sum_prod_type]
  have hprod : ∀ D : Finset (Fin M),
      ∑ f : Fin M → PrData S M, lam D * ∏ i : Fin M, prFactor M p D i (f i) = lam D := by
    intro D
    rw [← mul_sum, ← Fintype.prod_sum]
    simp [hFsum]
  simp_rw [hprod, hlam]

theorem pr_equivar {S : Type*} [Fintype S] {M : ℕ}
    (lam : Finset (Fin M) → ℝ)
    (hlam : ∀ (σ : Equiv.Perm (Fin M)) (D : Finset (Fin M)),
      lam (D.map σ.toEmbedding) = lam D)
    (p : Setoid S → ℝ) :
    EventEquivar (prWeight M lam p) (prMap M : PrEvent S M → Fin M → S → Fin M) := by
  classical
  intro σ
  refine ⟨prPerm σ, fun e => ⟨?_, fun o => ?_⟩⟩
  · obtain ⟨D, data⟩ := e
    unfold prWeight
    have h1 : (prPerm σ (D, data)).1 = D.map σ.toEmbedding := rfl
    rw [h1, hlam σ D]
    congr 1
    have h2 : (∏ i : Fin M, prFactor M p (D.map σ.toEmbedding) i ((prPerm σ (D, data)).2 i)) =
        ∏ i : Fin M, prFactor M p D (σ.symm i) (data (σ.symm i)) := by
      refine prod_congr rfl fun i _ => ?_
      unfold prFactor
      have hmem : i ∈ D.map σ.toEmbedding ↔ σ.symm i ∈ D := Finset.mem_map_equiv
      by_cases hi : σ.symm i ∈ D
      · simp only [hmem.2 hi, hi, ite_true]; rfl
      · have hi' : i ∉ D.map σ.toEmbedding := fun h => hi (hmem.1 h)
        simp only [hi, hi', ite_false]
    rw [h2]
    exact Equiv.prod_comp σ.symm (fun i => prFactor M p D i (data i))
  · funext s
    obtain ⟨D, data⟩ := e
    unfold ownStep prMap
    have h1 : (prPerm σ (D, data)).1 = D.map σ.toEmbedding := rfl
    have hmem : σ (o s) ∈ (prPerm σ (D, data)).1 ↔ o s ∈ D := by
      rw [h1, Finset.mem_map_equiv, Equiv.symm_apply_apply]
    by_cases hi : o s ∈ D
    · simp only [Function.comp_apply, hmem.2 hi, hi, ite_true]
      have hkey : ∀ j : Fin M, j = o s →
          (⟨(data j).1, σ ∘ (data j).2⟩ : PrData S M).2 (Quotient.mk _ s) =
            σ ((data (o s)).2 (Quotient.mk (data (o s)).1 s)) := by
        intro j hj; subst hj; rfl
      exact hkey (σ.symm (σ (o s))) (σ.symm_apply_apply (o s))
    · have hi' : σ (o s) ∉ (prPerm σ (D, data)).1 := fun h => hi (hmem.1 h)
      simp only [Function.comp_apply, hi, hi', ite_false]

/-- Uniform distribution on `B`-element subsets of `Fin M`. -/
def unifSubsetLaw (M B : ℕ) (D : Finset (Fin M)) : ℝ :=
  if D.card = B then ((Nat.choose M B : ℝ))⁻¹ else 0

theorem unifSubsetLaw_nonneg (M B : ℕ) (D : Finset (Fin M)) :
    0 ≤ unifSubsetLaw M B D := by
  unfold unifSubsetLaw
  split_ifs <;> positivity

theorem unifSubsetLaw_sum {M B : ℕ} (hBM : B ≤ M) :
    ∑ D : Finset (Fin M), unifSubsetLaw M B D = 1 := by
  unfold unifSubsetLaw
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hcard : ((univ : Finset (Finset (Fin M))).filter (fun D => D.card = B)).card =
      Nat.choose M B := by
    have heq : (univ : Finset (Finset (Fin M))).filter (fun D => D.card = B) =
        (univ : Finset (Fin M)).powersetCard B := by
      ext D
      simp [Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  have hpos : (0 : ℝ) < (Nat.choose M B : ℝ) := by
    exact_mod_cast Nat.choose_pos hBM
  exact mul_inv_cancel₀ hpos.ne'

theorem unifSubsetLaw_perm (M B : ℕ) (σ : Equiv.Perm (Fin M)) (D : Finset (Fin M)) :
    unifSubsetLaw M B (D.map σ.toEmbedding) = unifSubsetLaw M B D := by
  simp [unifSubsetLaw]

open Classical in
/-- Discrete partial-replacement overlap duality for arbitrary `B ≤ M`, `0 < M`,
arbitrary finite site set `S`, and arbitrary offspring recombination partition law `p`
-/
theorem recombination_partial_replacement_duality {S α : Type*} [Fintype S] [Fintype α]
    {M B : ℕ} (hM : 0 < M) (hBM : B ≤ M)
    (p : Setoid S → ℝ) (hp0 : ∀ A, 0 ≤ p A) (hp1 : ∑ A : Setoid S, p A = 1)
    (u : (S → α) → ℝ) :
    let w := prWeight M (unifSubsetLaw M B) p
    let hw := prWeight_nonneg M (unifSubsetLaw_nonneg M B) hp0
    let hs := prWeight_sum hM (unifSubsetLaw_sum hBM) hp1
    (popFinChain w hw hs (prMap M)).MomentDuality
      (partFinChain w hw hs (prMap M))
      (Matrix.of fun z C => samplingH u C z) :=
  FinChain.MomentDuality.of_step
    (popPart_fin_intertwine _ _ _ (prMap M)
      (pr_equivar (unifSubsetLaw M B) (unifSubsetLaw_perm M B) p) u)

open Classical in
/-- One-copy Moran overlap kernel (`B = 1`, `M ≥ 1`) specialisation of
`recombination_partial_replacement_duality`. -/
theorem recombination_one_replacement_overlap_duality {S α : Type*} [Fintype S] [Fintype α]
    {M : ℕ} (hM : 0 < M)
    (p : Setoid S → ℝ) (hp0 : ∀ A, 0 ≤ p A) (hp1 : ∑ A : Setoid S, p A = 1)
    (u : (S → α) → ℝ) :
    let w := prWeight M (unifSubsetLaw M 1) p
    let hw := prWeight_nonneg M (unifSubsetLaw_nonneg M 1) hp0
    let hs := prWeight_sum hM (unifSubsetLaw_sum hM) hp1
    (popFinChain w hw hs (prMap M)).MomentDuality
      (partFinChain w hw hs (prMap M))
      (Matrix.of fun z C => samplingH u C z) :=
  recombination_partial_replacement_duality hM hM p hp0 hp1 u

end Rhone.Coalescent.PartitioningDuality

end
