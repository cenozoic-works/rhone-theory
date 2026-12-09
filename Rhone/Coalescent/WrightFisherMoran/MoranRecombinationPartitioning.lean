/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.PartitionLumpingCore

/-! # The Moran model with general recombination and its partitioning process -/

@[expose] public section

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

namespace Rhone.Coalescent

open Finset Matrix
open scoped Classical

noncomputable section

variable {S : Type*} [Fintype S] {α : Type*}

local instance : Fintype (Setoid S) :=
  haveI : Finite (Setoid S) := Finite.of_injective (fun r : Setoid S => r.r)
    (fun _ _ h => Setoid.ext fun x y => Iff.of_eq (congrFun (congrFun h x) y))
  Fintype.ofFinite _

abbrev EpbEvent (S : Type*) [Fintype S] (M : ℕ) :=
  Σ A : Setoid S, Fin M × (Quotient A → Fin M)

def epbWeight (ρ : Setoid S → ℝ) (M : ℕ) : EpbEvent S M → ℝ := fun e =>
  ρ e.1 * (1 / (M : ℝ)) ^ Fintype.card (Quotient e.1)

def epbMap (M : ℕ) : EpbEvent S M → Fin M → S → Fin M := fun e i s =>
  if i = e.2.1 then e.2.2 (Quotient.mk e.1 s) else i

theorem epbWeight_nonneg {ρ : Setoid S → ℝ} (hρ : ∀ A, 0 ≤ ρ A) (M : ℕ) (e : EpbEvent S M) :
    0 ≤ epbWeight ρ M e :=
  mul_nonneg (hρ _) (pow_nonneg (by positivity) _)

def epbPerm {M : ℕ} (σ : Equiv.Perm (Fin M)) : EpbEvent S M ≃ EpbEvent S M :=
  Equiv.sigmaCongrRight fun A =>
    Equiv.prodCongr σ (Equiv.arrowCongr (Equiv.refl (Quotient A)) σ)

theorem recombination_equivar {M : ℕ} (ρ : Setoid S → ℝ) :
    EventEquivar (epbWeight ρ M) (epbMap M : EpbEvent S M → Fin M → S → Fin M) := by
  intro σ
  refine ⟨epbPerm σ, fun e => ⟨rfl, fun o => ?_⟩⟩
  funext s
  obtain ⟨A, j, par⟩ := e
  have hτ : epbPerm σ ⟨A, j, par⟩ = ⟨A, σ j, σ ∘ par⟩ := rfl
  rw [hτ]
  by_cases h : o s = j <;> simp [ownStep, epbMap, h]

def epbPopChain (M : ℕ) (α : Type*) [Fintype (Fin M → S → α)] (ρ : Setoid S → ℝ)
    (hρ : ∀ A, 0 ≤ ρ A) :
    MarkovChain.RateChain (Fin M → S → α) :=
  popChain (epbWeight ρ M) (epbWeight_nonneg hρ M) (epbMap M)

def epbPartChain (M : ℕ) (ρ : Setoid S → ℝ) (hρ : ∀ A, 0 ≤ ρ A) :
    MarkovChain.RateChain (PartM S M) :=
  partChain (epbWeight ρ M) (epbWeight_nonneg hρ M) (epbMap M)

/-- Source: esser_probst_baake2016, Thm 1, eq. (27), p. 21. -/
theorem epbPop_generator {M : ℕ} [Fintype (Fin M → S → α)] (ρ : Setoid S → ℝ)
    (hρ : ∀ A, 0 ≤ ρ A) (f : (Fin M → S → α) → ℝ) (z : Fin M → S → α) :
    (epbPopChain M α ρ hρ).Q.mulVec f z =
      ∑ A : Setoid S, ∑ j : Fin M, ∑ par : Quotient A → Fin M,
        ρ A * (1 / (M : ℝ)) ^ Fintype.card (Quotient A) *
          (f (Function.update z j (fun s => z (par (Quotient.mk A s)) s)) - f z) := by
  change (genMat _ _).mulVec f z = _
  rw [genMat_mulVec, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun par _ => ?_
  have : popStep (epbMap M ⟨A, j, par⟩) z =
      Function.update z j (fun s => z (par (Quotient.mk A s)) s) := by
    funext i s
    by_cases h : i = j
    · subst h; simp [popStep, epbMap]
    · simp [popStep, epbMap, h]
  simp only [epbWeight, this]

theorem sum_class_eq_emb {M : ℕ} (C : PartM S M) (g : (S → Fin M) → ℝ) :
    ∑ o, (if cls o = C then g o else 0) =
      ∑ ι : Quotient C.1 ↪ Fin M, g (ι ∘ Quotient.mk C.1) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun ι _ => ι ∘ Quotient.mk C.1) ?_ ?_ ?_ ?_
  · intro ι _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply Subtype.ext
    ext a b
    change ι (Quotient.mk C.1 a) = ι (Quotient.mk C.1 b) ↔ C.1 a b
    rw [ι.injective.eq_iff]
    exact Quotient.eq (r := C.1)
  · intro ι₁ _ ι₂ _ h
    refine Function.Embedding.ext fun q => ?_
    induction q using Quotient.inductionOn with
    | h a => exact congrFun h a
  · intro o ho
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
    have hk : ∀ a b, C.1 a b ↔ o a = o b := fun a b =>
      (Iff.of_eq (congrArg (fun D : PartM S M => D.1 a b) ho)).symm
    refine ⟨⟨Quotient.lift (s := C.1) o fun a b hab => (hk a b).1 hab, ?_⟩, Finset.mem_univ _, ?_⟩
    · intro q₁ q₂
      induction q₁ using Quotient.inductionOn with
      | h a =>
        induction q₂ using Quotient.inductionOn with
        | h b => exact fun h => Quotient.sound ((hk a b).2 h)
    · funext a; rfl
  · intro ι _
    rfl

theorem classSize_eq {M : ℕ} (C : PartM S M) :
    classSize C = (M.descFactorial (Fintype.card (Quotient C.1)) : ℝ) := by
  have h := sum_class_eq_emb C (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  rw [Fintype.card_embedding_eq, Fintype.card_fin] at h
  unfold classSize
  rw [← h]
  simp [Finset.sum_boole]

/-- Source: esser_probst_baake2016, eq. (18), pp. 16–17. -/
theorem samplingH_eq_inj {M : ℕ} (u : (S → α) → ℝ) (C : PartM S M) (z : Fin M → S → α) :
    samplingH u C z = (M.descFactorial (Fintype.card (Quotient C.1)) : ℝ)⁻¹ *
      ∑ ι : Quotient C.1 ↪ Fin M, u (fun s => z (ι (Quotient.mk C.1 s)) s) := by
  unfold samplingH avgC
  rw [classSize_eq, sum_class_eq_emb C (fun o => ownH u o z)]
  rfl

/-- Source: esser_probst_baake2016, Thm 1, eq. (27), p. 21. -/
theorem recombination_moran_partition_generator_duality (M : ℕ) [Fintype (Fin M → S → α)]
    (ρ : Setoid S → ℝ) (hρ : ∀ A, 0 ≤ ρ A) (u : (S → α) → ℝ) :
    (epbPopChain M α ρ hρ).Q *
        Matrix.of (fun (z : Fin M → S → α) (C : PartM S M) => samplingH u C z) =
      Matrix.of (fun (z : Fin M → S → α) (C : PartM S M) => samplingH u C z) *
        (epbPartChain M ρ hρ).Qᵀ :=
  popPart_intertwine _ _ _ (recombination_equivar ρ) u

/-- Source: esser_probst_baake2016, Thm 1, eq. (27), p. 21. -/
theorem recombination_moran_partition_duality (M : ℕ) [Fintype (Fin M → S → α)]
    [DecidableEq (Fin M → S → α)] [DecidableEq (PartM S M)] (ρ : Setoid S → ℝ)
    (hρ : ∀ A, 0 ≤ ρ A) (u : (S → α) → ℝ) (t : ℝ) (C : PartM S M) (z : Fin M → S → α) :
    ∑ z', (epbPopChain M α ρ hρ).semigroup t z z' * samplingH u C z' =
      ∑ C', (epbPartChain M ρ hρ).semigroup t C C' * samplingH u C' z :=
  partition_semigroup_duality _ _ _ (recombination_equivar ρ) u t C z

section DiscreteMoran

def epbDiscWeight (p : Setoid S → ℝ) (M : ℕ) : EpbEvent S M → ℝ := fun e =>
  (1 / (M : ℝ)) * epbWeight p M e

theorem epbDiscWeight_nonneg {p : Setoid S → ℝ} (hp : ∀ A, 0 ≤ p A) (M : ℕ) (e : EpbEvent S M) :
    0 ≤ epbDiscWeight p M e :=
  mul_nonneg (by positivity) (epbWeight_nonneg hp M e)

theorem epbDiscWeight_sum {M : ℕ} (hM : 0 < M) {p : Setoid S → ℝ} (hp1 : ∑ A, p A = 1) :
    ∑ e : EpbEvent S M, epbDiscWeight p M e = 1 := by
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [Fintype.sum_sigma]
  have hA : ∀ A : Setoid S,
      ∑ x : Fin M × (Quotient A → Fin M), epbDiscWeight p M ⟨A, x⟩ = p A := by
    intro A
    rw [Fintype.sum_prod_type]
    have hpar : ∀ j : Fin M,
        ∑ par : Quotient A → Fin M, epbDiscWeight p M ⟨A, j, par⟩ = (1 / (M : ℝ)) * p A := by
      intro j
      change ∑ par : Quotient A → Fin M,
          (1 / (M : ℝ)) * (p A * (1 / (M : ℝ)) ^ Fintype.card (Quotient A)) = (1 / (M : ℝ)) * p A
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have hpow : (M : ℝ) ^ Fintype.card (Quotient A) *
          (1 / (M : ℝ)) ^ Fintype.card (Quotient A) = 1 := by
        rw [← mul_pow, mul_one_div_cancel hm, one_pow]
      calc
        ((M : ℝ) ^ Fintype.card (Quotient A)) *
            ((1 / (M : ℝ)) * (p A * (1 / (M : ℝ)) ^ Fintype.card (Quotient A)))
          = (1 / (M : ℝ)) * p A *
              ((M : ℝ) ^ Fintype.card (Quotient A) * (1 / (M : ℝ)) ^ Fintype.card (Quotient A)) :=
            by ring
        _ = (1 / (M : ℝ)) * p A := by rw [hpow, mul_one]
    simp_rw [hpar]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      mul_one_div_cancel hm, one_mul]
  simp_rw [hA]
  exact hp1

theorem epbDisc_equivar {M : ℕ} (p : Setoid S → ℝ) :
    EventEquivar (epbDiscWeight p M) (epbMap M : EpbEvent S M → Fin M → S → Fin M) := by
  intro σ
  obtain ⟨τ, hτ⟩ := recombination_equivar (M := M) p σ
  refine ⟨τ, fun e => ⟨?_, (hτ e).2⟩⟩
  simp only [epbDiscWeight, (hτ e).1]

def epbDiscPopChain (M : ℕ) (hM : 0 < M) (α : Type*) [Fintype (Fin M → S → α)]
    (p : Setoid S → ℝ) (hp : ∀ A, 0 ≤ p A) (hp1 : ∑ A, p A = 1) :
    MarkovChain.FinChain (Fin M → S → α) :=
  kerChain (epbDiscWeight p M) (epbDiscWeight_nonneg hp M) (epbDiscWeight_sum hM hp1)
    (fun e => popStep (epbMap M e))

def epbDiscPartChain (M : ℕ) (hM : 0 < M) (p : Setoid S → ℝ) (hp : ∀ A, 0 ≤ p A)
    (hp1 : ∑ A, p A = 1) :
    MarkovChain.FinChain (PartM S M) :=
  partKerChain (epbDiscWeight p M) (epbDiscWeight_nonneg hp M) (epbDiscWeight_sum hM hp1)
    (epbMap M)

theorem epbDiscPop_sub_one_eq_gen (M : ℕ) (hM : 0 < M) (α : Type*) [Fintype (Fin M → S → α)]
    [DecidableEq (Fin M → S → α)] (p : Setoid S → ℝ) (hp : ∀ A, 0 ≤ p A)
    (hp1 : ∑ A, p A = 1) :
    (epbDiscPopChain M hM α p hp hp1).P - 1 =
      (epbPopChain M α (fun A => (1 / (M : ℝ)) * p A)
        (fun A => mul_nonneg (by positivity) (hp A))).Q := by
  have hw : epbDiscWeight p M = epbWeight (fun A => (1 / (M : ℝ)) * p A) M := by
    funext e
    simp only [epbDiscWeight, epbWeight, mul_assoc]
  change kerMat (epbDiscWeight p M) (fun e => popStep (epbMap M e)) - 1 =
    genMat (epbWeight (fun A => (1 / (M : ℝ)) * p A) M) (fun e => popStep (epbMap M e))
  rw [kerMat_sub_one_eq_genMat _ (epbDiscWeight_sum hM hp1), hw]

/-- Source: esser_probst_baake2016, Thm 1, eq. (27), p. 21. -/
theorem recombination_moran_discrete_partition_duality (M : ℕ) (hM : 0 < M) [Fintype (Fin M → S → α)]
    [DecidableEq (Fin M → S → α)] [DecidableEq (PartM S M)] (p : Setoid S → ℝ)
    (hp : ∀ A, 0 ≤ p A) (hp1 : ∑ A, p A = 1) (u : (S → α) → ℝ) (n : ℕ)
    (C : PartM S M) (z : Fin M → S → α) :
    ∑ z', ((epbDiscPopChain M hM α p hp hp1).stepN n) z z' * samplingH u C z' =
      ∑ C', ((epbDiscPartChain M hM p hp hp1).stepN n) C C' * samplingH u C' z :=
  partition_discrete_duality _ _ _ _ (epbDisc_equivar p) u n C z

end DiscreteMoran

/-- Source: esser_probst_baake2016, Thm 1, eq. (27), p. 21. -/
theorem duality_pairs_moran_recombination_continuous (ρ : Setoid S → ℝ) (hρ : ∀ A, 0 ≤ ρ A)
    (M : ℕ) (u : (S → Bool) → ℝ) (t : ℝ) (C : PartM S M) (z : Fin M → S → Bool) :
    ∑ z', (epbPopChain M Bool ρ hρ).semigroup t z z' * samplingH u C z' =
      ∑ C', (epbPartChain M ρ hρ).semigroup t C C' * samplingH u C' z :=
  recombination_moran_partition_duality M ρ hρ u t C z

/-- Source: esser_probst_baake2016, Thm 1, eq. (27), p. 21. -/
theorem duality_pairs_moran_recombination_discrete (M : ℕ) (hM : 0 < M)
    (p : Setoid S → ℝ) (hp : ∀ A, 0 ≤ p A) (hp1 : ∑ A, p A = 1)
    (u : (S → Bool) → ℝ) (n : ℕ) (C : PartM S M) (z : Fin M → S → Bool) :
    ∑ z', ((epbDiscPopChain M hM Bool p hp hp1).stepN n) z z' * samplingH u C z' =
      ∑ C', ((epbDiscPartChain M hM p hp hp1).stepN n) C C' * samplingH u C' z :=
  recombination_moran_discrete_partition_duality M hM p hp hp1 u n C z

/-- Source: esser_probst_baake2016, Thm 1, eq. (27), p. 21. -/
theorem duality_pairs_moran_multilocus_two_locus (ρ : Setoid (Fin 2) → ℝ) (hρ : ∀ A, 0 ≤ ρ A)
    (M : ℕ) (u : (Fin 2 → Bool) → ℝ) (t : ℝ) (C : PartM (Fin 2) M) (z : Fin M → Fin 2 → Bool) :
    ∑ z', (epbPopChain M Bool ρ hρ).semigroup t z z' * samplingH u C z' =
      ∑ C', (epbPartChain M ρ hρ).semigroup t C C' * samplingH u C' z :=
  recombination_moran_partition_duality M ρ hρ u t C z

/-- Source: esser_probst_baake2016, Thm 1, eq. (27), p. 21. -/
theorem duality_pairs_moran_multilocus_general (K : ℕ) (_hK : 3 ≤ K)
    (ρ : Setoid (Fin K) → ℝ) (hρ : ∀ A, 0 ≤ ρ A)
    (M : ℕ) (u : (Fin K → Bool) → ℝ) (t : ℝ) (C : PartM (Fin K) M) (z : Fin M → Fin K → Bool) :
    ∑ z', (epbPopChain M Bool ρ hρ).semigroup t z z' * samplingH u C z' =
      ∑ C', (epbPartChain M ρ hρ).semigroup t C C' * samplingH u C' z :=
  recombination_moran_partition_duality M ρ hρ u t C z

/-- Source: esser_probst_baake2016, Thm 1, eq. (27), p. 21. -/
theorem duality_pairs_moran_multilocus_continuous (ρ : Setoid S → ℝ) (hρ : ∀ A, 0 ≤ ρ A)
    (M : ℕ) (u : (S → Bool) → ℝ) (t : ℝ) (C : PartM S M) (z : Fin M → S → Bool) :
    ∑ z', (epbPopChain M Bool ρ hρ).semigroup t z z' * samplingH u C z' =
      ∑ C', (epbPartChain M ρ hρ).semigroup t C C' * samplingH u C' z :=
  recombination_moran_partition_duality M ρ hρ u t C z

/-- Source: esser_probst_baake2016, Thm 1, eq. (27), p. 21. -/
theorem duality_pairs_moran_multilocus_discrete (M : ℕ) (hM : 0 < M)
    (p : Setoid S → ℝ) (hp : ∀ A, 0 ≤ p A) (hp1 : ∑ A, p A = 1)
    (u : (S → Bool) → ℝ) (n : ℕ) (C : PartM S M) (z : Fin M → S → Bool) :
    ∑ z', ((epbDiscPopChain M hM Bool p hp hp1).stepN n) z z' * samplingH u C z' =
      ∑ C', ((epbDiscPartChain M hM p hp hp1).stepN n) C C' * samplingH u C' z :=
  recombination_moran_discrete_partition_duality M hM p hp hp1 u n C z

end

end Rhone.Coalescent
