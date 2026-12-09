/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Duality.MoranPartitioning

/-! # Exchangeable Cannings generation with recombination: partitioning duality -/

@[expose] public section

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedSimpArgs false

namespace Rhone.Coalescent.Partitioning

open Finset Matrix
open scoped Classical

noncomputable section

section Kernel

variable {X : Type*} [Fintype X] {E : Type*} [Fintype E]

def kerChain (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1) (step : E → X → X) :
    MarkovChain.FinChain X where
  P := kerMat w step
  nonneg x y := Finset.sum_nonneg fun e _ => mul_nonneg (hw e) (ite_nonneg zero_le_one le_rfl)
  row_sum x := by
    have := kerMat_mulVec w step (fun _ => 1) x
    simp only [Matrix.mulVec, dotProduct, mul_one] at this
    rw [this, hsum]

end Kernel

section General

variable {S : Type*} [Fintype S] {M : ℕ} {E : Type*} [Fintype E] {α : Type*}

def genPartKerChain (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1)
    (π : E → Fin M → S → Fin M) : MarkovChain.FinChain (PartM S M) where
  P := partKer w π
  nonneg C C' := by
    unfold partKer lumpRate
    refine Finset.sum_nonneg fun o' _ => ?_
    by_cases h : cls o' = C'
    · simp only [Matrix.of_apply, h, ite_true]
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

theorem genPartKer_apply {w : E → ℝ} {π : E → Fin M → S → Fin M} (hEq : EventEquivar w π)
    {C : PartM S M} {o : S → Fin M} (ho : cls o = C) (C' : PartM S M) :
    partKer w π C C' = ∑ e, w e * (if cls (ownStep (π e) o) = C' then 1 else 0) := by
  have h := rowSum_class (equivar_kerMat hEq) ho C'
  change lumpRate _ C C' = _
  rw [← h]
  unfold kerMat
  rw [← Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_filter]
  simp only [mul_one]
  rw [Finset.sum_eq_single (ownStep (π e) o)]
  · by_cases hc : cls (ownStep (π e) o) = C' <;> simp [hc]
  · intro b _ hb
    simp [hb]
  · simp

theorem ownStep_eq_iff (π : Fin M → S → Fin M) (o : S → Fin M) (s s' : S) :
    ownStep π o s = ownStep π o s' ↔ π (o s) s = π (o s') s' := Iff.rfl

theorem cannings_exchangeable_step_duality (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hsum : ∑ e, w e = 1) (π : E → Fin M → S → Fin M) (hEq : EventEquivar w π)
    [Fintype (Fin M → S → α)] [DecidableEq (Fin M → S → α)] [DecidableEq (PartM S M)]
    (u : (S → α) → ℝ) (n : ℕ) (C : PartM S M) (z : Fin M → S → α) :
    ∑ z', ((kerChain w hw hsum (fun e => popStep (π e))).stepN n) z z' * samplingH u C z' =
      ∑ C', ((genPartKerChain w hw hsum π).stepN n) C C' * samplingH u C' z :=
  popKer_pow_samplingH w π hEq u n C z

theorem cannings_labelled_step_duality (w : E → ℝ) (π : E → Fin M → S → Fin M)
    [Fintype (Fin M → S → α)] (u : (S → α) → ℝ) (n : ℕ) (o : S → Fin M)
    (z : Fin M → S → α) :
    ∑ z', ((kerMat w (fun e => popStep (π e))) ^ n) z z' * ownH u o z' =
      ∑ o', ((kerMat w (fun e => ownStep (π e))) ^ n) o o' * ownH u o' z := by
  let H : Matrix (Fin M → S → α) (S → Fin M) ℝ := Matrix.of fun z o => ownH u o z
  have h1 : kerMat w (fun e => popStep (π e)) * H = H * (kerMat w (fun e => ownStep (π e)))ᵀ := by
    ext z' o'
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have e1 := kerMat_mulVec w (fun e => popStep (π e)) (fun z'' => ownH u o' z'') z'
    have e2 := kerMat_mulVec w (fun e => ownStep (π e)) (fun o'' => ownH u o'' z') o'
    simp only [Matrix.mulVec, dotProduct] at e1 e2
    simp only [H, Matrix.of_apply, Matrix.transpose_apply]
    rw [e1]
    simp only [ownH_popStep]
    exact e2.symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  have hpow : ∀ n : ℕ, (kerMat w (fun e => popStep (π e))) ^ n * H =
      H * ((kerMat w (fun e => ownStep (π e)))ᵀ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  have := congrFun (congrFun (hpow n) z) o
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Matrix.transpose_pow] at this
  refine this.trans (Finset.sum_congr rfl fun o' _ => ?_)
  rw [Matrix.transpose_apply, mul_comm]
  rfl

end General

section Structured

variable {S : Type*} [Fintype S] {M K : ℕ} {X : Type*} [Fintype X]

def ExchParent (w : X → ℝ) (ξ : X → Fin M → Fin K → Fin M) : Prop :=
  ∀ σ : Equiv.Perm (Fin M), ∃ τ : X ≃ X, ∀ x, w (τ x) = w x ∧
    ∀ i b, ξ (τ x) (σ i) b = σ (ξ x i b)

def crWeight (w : X → ℝ) (R : (S → Fin K) → ℝ) (e : X × (Fin M → S → Fin K)) : ℝ :=
  w e.1 * ∏ i, R (e.2 i)

def crMap (ξ : X → Fin M → Fin K → Fin M) (e : X × (Fin M → S → Fin K)) (i : Fin M)
    (s : S) : Fin M :=
  ξ e.1 i (e.2 i s)

theorem cr_equivar {w : X → ℝ} {ξ : X → Fin M → Fin K → Fin M} (hex : ExchParent w ξ)
    (R : (S → Fin K) → ℝ) :
    EventEquivar (crWeight w R) (crMap ξ : X × (Fin M → S → Fin K) → _) := by
  intro σ
  obtain ⟨τ, hτ⟩ := hex σ
  refine ⟨Equiv.prodCongr τ (Equiv.arrowCongr σ (Equiv.refl _)), fun e => ⟨?_, fun o => ?_⟩⟩
  · obtain ⟨x, r⟩ := e
    simp only [crWeight, Equiv.prodCongr_apply, Prod.map_apply, Equiv.arrowCongr_apply,
      Equiv.coe_refl, Function.comp_apply, id_eq, (hτ x).1]
    congr 1
    exact Equiv.prod_comp σ.symm (fun i => R (r i))
  · obtain ⟨x, r⟩ := e
    funext s
    simp only [ownStep, crMap, Equiv.prodCongr_apply, Prod.map_apply, Equiv.arrowCongr_apply,
      Equiv.coe_refl, Function.comp_apply, id_eq, Equiv.symm_apply_apply, (hτ x).2]

theorem crWeight_nonneg {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (R : (S → Fin K) → ℝ)
    (hR : ∀ d, 0 ≤ R d) (e : X × (Fin M → S → Fin K)) : 0 ≤ crWeight w R e :=
  mul_nonneg (hw _) (Finset.prod_nonneg fun _ _ => hR _)

theorem crWeight_sum {w : X → ℝ} (hw : ∑ x, w x = 1) (R : (S → Fin K) → ℝ)
    (hR : ∑ d, R d = 1) : ∑ e : X × (Fin M → S → Fin K), crWeight w R e = 1 := by
  rw [Fintype.sum_prod_type]
  have h2 : ∀ x : X, ∑ r : Fin M → S → Fin K, crWeight w R (x, r) = w x := by
    intro x
    unfold crWeight
    simp only
    rw [← Finset.mul_sum]
    have := Finset.prod_univ_sum (fun _ : Fin M => (univ : Finset (S → Fin K)))
      (fun _ d => R d)
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    simp [hR]
  simp only [h2]
  exact hw

theorem cannings_recombination_step_duality (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hw1 : ∑ x, w x = 1) (ξ : X → Fin M → Fin K → Fin M) (hex : ExchParent w ξ)
    (R : (S → Fin K) → ℝ) (hR : ∀ d, 0 ≤ R d) (hR1 : ∑ d, R d = 1) {α : Type*}
    [Fintype (Fin M → S → α)] [DecidableEq (Fin M → S → α)] [DecidableEq (PartM S M)]
    (u : (S → α) → ℝ) (n : ℕ) (C : PartM S M) (z : Fin M → S → α) :
    ∑ z', ((kerChain (crWeight w R) (crWeight_nonneg hw R hR) (crWeight_sum hw1 R hR1)
        (fun e => popStep (crMap ξ e))).stepN n) z z' * samplingH u C z' =
      ∑ C', ((genPartKerChain (crWeight w R) (crWeight_nonneg hw R hR) (crWeight_sum hw1 R hR1)
        (crMap ξ)).stepN n) C C' * samplingH u C' z :=
  cannings_exchangeable_step_duality _ _ _ _ (cr_equivar hex R) u n C z

end Structured

section Nonexchangeable

theorem filt_together :
    (univ.filter fun o : Fin 2 → Fin 2 => cls o = cls (S := Fin 2) (M := 2) ![0, 0]) =
      {![0, 0], ![1, 1]} := by
  ext o
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, cls_eq_iff, Finset.mem_insert,
    Finset.mem_singleton]
  revert o; decide

theorem filt_apart :
    (univ.filter fun o : Fin 2 → Fin 2 => cls o = cls (S := Fin 2) (M := 2) ![0, 1]) =
      {![0, 1], ![1, 0]} := by
  ext o
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, cls_eq_iff, Finset.mem_insert,
    Finset.mem_singleton]
  revert o; decide

theorem samplingH_together (u : (Fin 2 → Bool) → ℝ) (z : Fin 2 → Fin 2 → Bool) :
    samplingH u (cls (S := Fin 2) (M := 2) ![0, 0]) z =
      (u (fun s => z 0 s) + u (fun s => z 1 s)) / 2 := by
  unfold samplingH avgC classSize
  rw [← Finset.sum_filter]
  have hc := filt_together
  have hne : ![(0 : Fin 2), 0] ≠ ![1, 1] := by decide
  have eq0 : ((#{o : Fin 2 → Fin 2 | cls o = cls (S := Fin 2) (M := 2) ![0, 0]} : ℕ) : ℝ)⁻¹ *
      ∑ a with cls a = cls (S := Fin 2) (M := 2) ![0, 0], ownH u a z =
      (2 : ℝ)⁻¹ * (ownH u ![0, 0] z + ownH u ![1, 1] z) := by
    rw [hc, Finset.card_pair hne, Finset.sum_pair hne]; norm_num
  have h0 : (fun s => z (![0, 0] s) s) = fun s => z 0 s := by funext s; fin_cases s <;> rfl
  have h1 : (fun s => z (![1, 1] s) s) = fun s => z 1 s := by funext s; fin_cases s <;> rfl
  simp only [ownH] at eq0
  rw [h0, h1] at eq0
  simp only [ownH]
  convert eq0 using 1
  · congr!
  · ring

theorem samplingH_apart (u : (Fin 2 → Bool) → ℝ) (z : Fin 2 → Fin 2 → Bool) :
    samplingH u (cls (S := Fin 2) (M := 2) ![0, 1]) z =
      (u (fun s => z (![0, 1] s) s) + u (fun s => z (![1, 0] s) s)) / 2 := by
  unfold samplingH avgC classSize
  rw [← Finset.sum_filter]
  have hc := filt_apart
  have hne : ![(0 : Fin 2), 1] ≠ ![1, 0] := by decide
  have eq0 : ((#{o : Fin 2 → Fin 2 | cls o = cls (S := Fin 2) (M := 2) ![0, 1]} : ℕ) : ℝ)⁻¹ *
      ∑ a with cls a = cls (S := Fin 2) (M := 2) ![0, 1], ownH u a z =
      (2 : ℝ)⁻¹ * (ownH u ![0, 1] z + ownH u ![1, 0] z) := by
    rw [hc, Finset.card_pair hne, Finset.sum_pair hne]; norm_num
  simp only [ownH] at eq0 ⊢
  convert eq0 using 1
  · congr!
  · ring

def ceMap : Fin 2 → Fin 2 → Fin 2 := fun i s => if i = 0 then 0 else s

theorem cannings_nonexchangeable_not_partition_dual :
    ¬ ∃ P : Matrix (PartM (Fin 2) 2) (PartM (Fin 2) 2) ℝ,
      ∀ (u : (Fin 2 → Bool) → ℝ) (C : PartM (Fin 2) 2) (z : Fin 2 → Fin 2 → Bool),
        samplingH u C (popStep ceMap z) = ∑ C', P C C' * samplingH u C' z := by
  rintro ⟨P, hP⟩
  let z : Fin 2 → Fin 2 → Bool := ![![true, false], ![false, true]]
  let u1 : (Fin 2 → Bool) → ℝ := fun f => if f 0 = true ∧ f 1 = false then 1 else 0
  let u3 : (Fin 2 → Bool) → ℝ := fun f => if f 0 = false ∧ f 1 = true then 1 else 0
  have hne : cls (S := Fin 2) (M := 2) ![0, 0] ≠ cls (S := Fin 2) (M := 2) ![0, 1] := by
    rw [Ne, cls_eq_iff]; decide
  have hall : ∀ C : PartM (Fin 2) 2, C = cls ![0, 0] ∨ C = cls ![0, 1] := by
    intro C
    obtain ⟨c, hc⟩ := C.2
    have : C = cls c := Subtype.ext hc.symm
    rw [this]
    simp only [cls_eq_iff]
    clear hc this
    revert c; decide
  have hsum : ∀ (f : PartM (Fin 2) 2 → ℝ), ∑ C', f C' =
      f (cls ![0, 0]) + f (cls ![0, 1]) := by
    intro f
    rw [← Finset.sum_pair hne]
    refine Finset.sum_subset (Finset.subset_univ _) ?_ |>.symm
    intro C _ hC
    exfalso
    apply hC
    rcases hall C with h | h <;> simp [h]
  have e1 := hP u1 (cls ![0, 0]) z
  have e3 := hP u3 (cls ![0, 0]) z
  rw [hsum, samplingH_together, samplingH_apart] at e1 e3
  rw [samplingH_together] at e1 e3
  simp [u1, u3, z, popStep, ceMap] at e1 e3
  linarith

end Nonexchangeable

section EldonWakeley

variable {M K : ℕ}

def ewParent (M K : ℕ) (x : Fin M × Finset (Fin M)) (i : Fin M) (b : Fin K) : Fin M :=
  if i ∈ x.2 ∧ b.val = 0 then x.1 else i

def ewWeight (M : ℕ) (g : ℕ → Bool → ℝ) (x : Fin M × Finset (Fin M)) : ℝ :=
  g x.2.card (decide (x.1 ∈ x.2))

theorem ew_exch (g : ℕ → Bool → ℝ) : ExchParent (ewWeight M g) (ewParent M K) := by
  intro σ
  refine ⟨Equiv.prodCongr σ (Equiv.finsetCongr σ), fun x => ⟨?_, fun i b => ?_⟩⟩
  · obtain ⟨c, T⟩ := x
    have h1 : (c ∈ T) ↔ σ c ∈ T.map σ.toEmbedding := by
      rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
    simp only [ewWeight, Equiv.prodCongr_apply, Prod.map_apply, Equiv.finsetCongr_apply,
      Finset.card_map]
    congr 1
    exact decide_eq_decide.2 h1.symm
  · obtain ⟨c, T⟩ := x
    have h1 : ∀ j, (j ∈ T) ↔ σ j ∈ T.map σ.toEmbedding := by
      intro j
      rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
    simp only [ewParent, Equiv.prodCongr_apply, Prod.map_apply, Equiv.finsetCongr_apply]
    by_cases h : i ∈ T ∧ b.val = 0
    · simp [h.1, h.2, (h1 i).1 h.1]
    · have : ¬ (σ i ∈ T.map σ.toEmbedding ∧ b.val = 0) := fun h' => h ⟨(h1 i).2 h'.1, h'.2⟩
      simp only [h, this, ite_false]

end EldonWakeley

namespace Cannings

variable {S : Type*} [Fintype S]

/-- Source: esser_probst_baake2016, Thm 1, eq. (27), p. 21. -/
theorem duality_pairs_cannings_recombination_continuous (ρ : Setoid S → ℝ) (hρ : ∀ A, 0 ≤ ρ A)
    (M : ℕ) (u : (S → Bool) → ℝ) (t : ℝ) (C : PartM S M) (z : Fin M → S → Bool) :
    ∑ z', (epbPopChain M Bool ρ hρ).semigroup t z z' * samplingH u C z' =
      ∑ C', (epbPartChain M ρ hρ).semigroup t C C' * samplingH u C' z :=
  recombination_moran_partition_duality M ρ hρ u t C z

/-- Source: esser_probst_baake2016, Thm 1, eq. (27), p. 21. -/
theorem duality_pairs_cannings_multilocus_continuous (ρ : Setoid S → ℝ) (hρ : ∀ A, 0 ≤ ρ A)
    (M : ℕ) (u : (S → Bool) → ℝ) (t : ℝ) (C : PartM S M) (z : Fin M → S → Bool) :
    ∑ z', (epbPopChain M Bool ρ hρ).semigroup t z z' * samplingH u C z' =
      ∑ C', (epbPartChain M ρ hρ).semigroup t C C' * samplingH u C' z :=
  recombination_moran_partition_duality M ρ hρ u t C z

/-- Source: esser_probst_baake2016, Thm 1, eq. (27), p. 21. -/
theorem duality_pairs_cannings_recombination_exchangeable_step {X : Type*} [Fintype X] (M K : ℕ)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1) (ξ : X → Fin M → Fin K → Fin M)
    (hex : ExchParent w ξ) (R : (S → Fin K) → ℝ) (hR : ∀ d, 0 ≤ R d) (hR1 : ∑ d, R d = 1)
    [Fintype (Fin M → S → Bool)] [DecidableEq (Fin M → S → Bool)] [DecidableEq (PartM S M)]
    (u : (S → Bool) → ℝ) (n : ℕ) (C : PartM S M) (z : Fin M → S → Bool) :
    ∑ z', ((kerChain (crWeight w R) (crWeight_nonneg hw R hR) (crWeight_sum hw1 R hR1)
        (fun e => popStep (crMap ξ e))).stepN n) z z' * samplingH u C z' =
      ∑ C', ((genPartKerChain (crWeight w R) (crWeight_nonneg hw R hR) (crWeight_sum hw1 R hR1)
        (crMap ξ)).stepN n) C C' * samplingH u C' z :=
  cannings_recombination_step_duality w hw hw1 ξ hex R hR hR1 u n C z

/-- Source: esser_probst_baake2016, Thm 1, eq. (27), p. 21. -/
theorem duality_pairs_cannings_multilocus_exchangeable_step {X : Type*} [Fintype X] (M K : ℕ)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1) (ξ : X → Fin M → Fin K → Fin M)
    (hex : ExchParent w ξ) (R : (S → Fin K) → ℝ) (hR : ∀ d, 0 ≤ R d) (hR1 : ∑ d, R d = 1)
    [Fintype (Fin M → S → Bool)] [DecidableEq (Fin M → S → Bool)] [DecidableEq (PartM S M)]
    (u : (S → Bool) → ℝ) (n : ℕ) (C : PartM S M) (z : Fin M → S → Bool) :
    ∑ z', ((kerChain (crWeight w R) (crWeight_nonneg hw R hR) (crWeight_sum hw1 R hR1)
        (fun e => popStep (crMap ξ e))).stepN n) z z' * samplingH u C z' =
      ∑ C', ((genPartKerChain (crWeight w R) (crWeight_nonneg hw R hR) (crWeight_sum hw1 R hR1)
        (crMap ξ)).stepN n) C C' * samplingH u C' z :=
  cannings_recombination_step_duality w hw hw1 ξ hex R hR hR1 u n C z

/-- Source: esser_probst_baake2016, Thm 1, eq. (27), p. 21. -/
theorem duality_pairs_cannings_recombination_nonexchangeable_fails :
    ¬ ∃ P : Matrix (PartM (Fin 2) 2) (PartM (Fin 2) 2) ℝ,
      ∀ (u : (Fin 2 → Bool) → ℝ) (C : PartM (Fin 2) 2) (z : Fin 2 → Fin 2 → Bool),
        samplingH u C (popStep ceMap z) = ∑ C', P C C' * samplingH u C' z :=
  cannings_nonexchangeable_not_partition_dual

/-- Source: esser_probst_baake2016, Thm 1, eq. (27), p. 21. -/
theorem duality_pairs_cannings_multilocus_nonexchangeable_fails :
    ¬ ∃ P : Matrix (PartM (Fin 2) 2) (PartM (Fin 2) 2) ℝ,
      ∀ (u : (Fin 2 → Bool) → ℝ) (C : PartM (Fin 2) 2) (z : Fin 2 → Fin 2 → Bool),
        samplingH u C (popStep ceMap z) = ∑ C', P C C' * samplingH u C' z :=
  cannings_nonexchangeable_not_partition_dual

/-- Source: esser_probst_baake2016, Thm 1, eq. (27), p. 21. -/
theorem duality_pairs_cannings_recombination_sweepstakes (M K : ℕ) (g : ℕ → Bool → ℝ)
    (hg : ∀ k b, 0 ≤ g k b) (hg1 : ∑ x : Fin M × Finset (Fin M), ewWeight M g x = 1)
    (R : (S → Fin K) → ℝ) (hR : ∀ d, 0 ≤ R d) (hR1 : ∑ d, R d = 1)
    [Fintype (Fin M → S → Bool)] [DecidableEq (Fin M → S → Bool)] [DecidableEq (PartM S M)]
    (u : (S → Bool) → ℝ) (n : ℕ) (C : PartM S M) (z : Fin M → S → Bool) :
    ∑ z', ((kerChain (crWeight (ewWeight M g) R)
        (crWeight_nonneg (fun _ => hg _ _) R hR) (crWeight_sum hg1 R hR1)
        (fun e => popStep (crMap (ewParent M K) e))).stepN n) z z' * samplingH u C z' =
      ∑ C', ((genPartKerChain (crWeight (ewWeight M g) R)
        (crWeight_nonneg (fun _ => hg _ _) R hR) (crWeight_sum hg1 R hR1)
        (crMap (ewParent M K))).stepN n) C C' * samplingH u C' z :=
  cannings_recombination_step_duality _ (fun _ => hg _ _) hg1 _ (ew_exch g) R hR hR1 u n C z

/-- Source: esser_probst_baake2016, Thm 1, eq. (27), p. 21. -/
theorem duality_pairs_cannings_multilocus_sweepstakes (M K : ℕ) (g : ℕ → Bool → ℝ)
    (hg : ∀ k b, 0 ≤ g k b) (hg1 : ∑ x : Fin M × Finset (Fin M), ewWeight M g x = 1)
    (R : (S → Fin K) → ℝ) (hR : ∀ d, 0 ≤ R d) (hR1 : ∑ d, R d = 1)
    [Fintype (Fin M → S → Bool)] [DecidableEq (Fin M → S → Bool)] [DecidableEq (PartM S M)]
    (u : (S → Bool) → ℝ) (n : ℕ) (C : PartM S M) (z : Fin M → S → Bool) :
    ∑ z', ((kerChain (crWeight (ewWeight M g) R)
        (crWeight_nonneg (fun _ => hg _ _) R hR) (crWeight_sum hg1 R hR1)
        (fun e => popStep (crMap (ewParent M K) e))).stepN n) z z' * samplingH u C z' =
      ∑ C', ((genPartKerChain (crWeight (ewWeight M g) R)
        (crWeight_nonneg (fun _ => hg _ _) R hR) (crWeight_sum hg1 R hR1)
        (crMap (ewParent M K))).stepN n) C C' * samplingH u C' z :=
  cannings_recombination_step_duality _ (fun _ => hg _ _) hg1 _ (ew_exch g) R hR hR1 u n C z

end Cannings

end

end Rhone.Coalescent.Partitioning
