/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.CanonicalProfile
public import Rhone.Coalescent.ScalingLimits.CanningsSamplingConsistency

/-! # Finite exchangeable partitions as Cannings offspring laws -/

@[expose] public section

namespace Rhone.Coalescent.CanningsFiniteRealization

open Finset Rhone.MarkovChain Rhone.Combinatorics Rhone.Coalescent.MohleSagitov

noncomputable section

variable {N : ℕ} {A : Type*} [Fintype A]

private def parentRelabel (σ : Equiv.Perm (Fin N)) :
    Equiv.Perm (Equiv.Perm (Fin N)) where
  toFun τ := σ.trans τ
  invFun τ := σ.symm.trans τ
  left_inv τ := by ext p; simp
  right_inv τ := by ext p; simp

private theorem multiplicity_relabel (g : Fin N → Fin N)
    (σ τ : Equiv.Perm (Fin N)) (p : Fin N) :
    parentMultiplicity (fun i => τ.symm (g i)) (σ p) =
      parentMultiplicity (fun i => (parentRelabel σ τ).symm (g i)) p := by
  unfold parentMultiplicity
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro i
  change τ.symm (g i) = σ p ↔ σ.symm (τ.symm (g i)) = p
  constructor
  · intro h
    simpa using congrArg σ.symm h
  · intro h
    simpa using congrArg σ h

/-- Source: schweinsberg2000, Prop. 7, pp. 23--25. -/
def parentMapModel (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a, w a = 1)
    (g : A → Fin N → Fin N) : CanningsModel N (A × Equiv.Perm (Fin N)) where
  w ω := w ω.1 / Fintype.card (Equiv.Perm (Fin N))
  ν ω := parentMultiplicity (fun i => ω.2.symm (g ω.1 i))
  w_nonneg ω := div_nonneg (hw ω.1) (Nat.cast_nonneg _)
  sum_w := by
    rw [Fintype.sum_prod_type]
    have hc : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    simp only [sum_const, card_univ, nsmul_eq_mul]
    simpa only [mul_div_cancel₀ _ hc] using hsum
  sum_ν ω := by simpa using sum_parentMultiplicity (fun i => ω.2.symm (g ω.1 i))
  exchangeable σ f := by
    let E := (Equiv.refl A).prodCongr (parentRelabel σ)
    apply Fintype.sum_equiv E
    intro ω
    simp only [E, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_fst, Prod.map_snd]
    apply congrArg (fun ν => w ω.1 / Fintype.card (Equiv.Perm (Fin N)) * f ν)
    exact funext (multiplicity_relabel (g ω.1) σ ω.2)

private def fiberEquiv (f : Fin N → Fin N) (p : Fin N) :
    {i : Fin N // f i = p} ≃ Fin (parentMultiplicity f p) := by
  classical
  exact Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)

private def childEquiv (f : Fin N → Fin N) : Fin N ≃ Σ p, Fin (parentMultiplicity f p) :=
  (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight (fiberEquiv f))

@[simp] private theorem childEquiv_fst (f : Fin N → Fin N) (i : Fin N) :
    (childEquiv f i).1 = f i := rfl

private theorem kerPartition_relabel (f : Fin N → Fin N) (τ : Equiv.Perm (Fin N)) :
    kerPartition (fun i => τ.symm (f i)) = kerPartition f := by
  apply finpartition_eq_of_mem_part_iff
  intro a b
  simp only [mem_part_kerPartition, τ.symm.injective.eq_iff]

private def fullSamplePerm (f : Fin N → Fin N) :
    Equiv.Perm (Fin N) ≃
      ({B // B ∈ (⊥ : Finpartition (univ : Finset (Fin N))).parts} ↪
        Σ p, Fin (parentMultiplicity f p)) where
  toFun τ := (discreteBlockEquiv (Fin N)).symm.toEmbedding.trans
    (τ.toEmbedding.trans (childEquiv f).toEmbedding)
  invFun e := Equiv.ofBijective ((discreteBlockEquiv (Fin N)).toEmbedding.trans
    (e.trans (childEquiv f).symm.toEmbedding)) <| by
      let u := (discreteBlockEquiv (Fin N)).toEmbedding.trans
        (e.trans (childEquiv f).symm.toEmbedding)
      exact ⟨u.injective, Finite.surjective_of_injective u.injective⟩
  left_inv := by intro τ; ext i; simp
  right_inv := by
    intro e
    apply Function.Embedding.ext
    intro B
    change childEquiv f ((childEquiv f).symm
      (e (discreteBlockEquiv (Fin N) ((discreteBlockEquiv (Fin N)).symm B)))) = e B
    simp

private theorem parentPartition_fullSample (w : A → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hsum : ∑ a, w a = 1) (g : A → Fin N → Fin N)
    (ω : A × Equiv.Perm (Fin N)) (τ : Equiv.Perm (Fin N)) :
    (parentMapModel w hw hsum g).parentPartition ω ⊥
        (fullSamplePerm (fun i => ω.2.symm (g ω.1 i)) τ) =
      restrictAlong τ (kerPartition (g ω.1)) := by
  rw [CanningsModel.restrictAlong_kerPartition]
  unfold CanningsModel.parentPartition
  have h : (fun i => (fullSamplePerm (fun j => ω.2.symm (g ω.1 j)) τ (blockOf ⊥ i)).1) =
      fun i => ω.2.symm ((g ω.1 ∘ τ) i) := by
    funext i
    change (childEquiv (fun j => ω.2.symm (g ω.1 j))
      (τ ((discreteBlockEquiv (Fin N)).symm (blockOf ⊥ i)))).1 = _
    rw [← discreteBlockEquiv_apply, Equiv.symm_apply_apply, childEquiv_fst]
    rfl
  exact (congrArg kerPartition h).trans (kerPartition_relabel _ _)

private theorem card_fullSample_match (w : A → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hsum : ∑ a, w a = 1) (g : A → Fin N → Fin N)
    (ω : A × Equiv.Perm (Fin N)) (q : Finpartition (univ : Finset (Fin N))) :
    (univ.filter fun e => (parentMapModel w hw hsum g).parentPartition ω ⊥ e = q).card =
      (univ.filter fun τ : Equiv.Perm (Fin N) =>
        restrictAlong τ (kerPartition (g ω.1)) = q).card := by
  classical
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  symm
  exact Fintype.card_congr ((fullSamplePerm (fun i => ω.2.symm (g ω.1 i))).subtypeEquiv
    (fun τ => by rw [parentPartition_fullSample]))

private theorem card_fullSample :
    N.descFactorial (⊥ : Finpartition (univ : Finset (Fin N))).parts.card =
      Fintype.card (Equiv.Perm (Fin N)) := by
  have h := (Fintype.card_congr (childEquiv (id : Fin N → Fin N))).symm
  rw [Fintype.card_fin] at h
  rw [Fintype.card_congr (fullSamplePerm (id : Fin N → Fin N)), Fintype.card_embedding_eq,
    Fintype.card_coe, h]

/-- Source: schweinsberg2000, Prop. 7, pp. 23--25. -/
theorem ancestralMatrix_parentMapModel (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a, w a = 1)
    (g : A → Fin N → Fin N) (q : Finpartition (univ : Finset (Fin N)))
    (hinv : ∀ τ : Equiv.Perm (Fin N),
      ∑ a with restrictAlong τ (kerPartition (g a)) = q, w a =
        ∑ a with kerPartition (g a) = q, w a) :
    (parentMapModel w hw hsum g).ancestralMatrix (Fin N) ⊥ q =
      ∑ a with kerPartition (g a) = q, w a := by
  classical
  let K : ℝ := Fintype.card (Equiv.Perm (Fin N))
  have hK : K ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  unfold CanningsModel.ancestralMatrix
  simp_rw [card_fullSample_match w hw hsum g, card_fullSample]
  rw [Fintype.sum_prod_type]
  change (∑ a, ∑ _ρ : Equiv.Perm (Fin N), (w a / K) *
    ((univ.filter fun τ : Equiv.Perm (Fin N) =>
      restrictAlong τ (kerPartition (g a)) = q).card : ℝ) / K) = _
  have havg : ∀ a : A, (∑ _ρ : Equiv.Perm (Fin N), (w a / K) *
      ((univ.filter fun τ : Equiv.Perm (Fin N) =>
        restrictAlong τ (kerPartition (g a)) = q).card : ℝ) / K) =
      w a * ((univ.filter fun τ : Equiv.Perm (Fin N) =>
        restrictAlong τ (kerPartition (g a)) = q).card : ℝ) / K := by
    intro a
    rw [sum_const, card_univ, nsmul_eq_mul]
    change K * ((w a / K) * _ / K) = _
    field_simp
  have hcount : ∀ a : A,
      ((univ.filter fun τ : Equiv.Perm (Fin N) =>
        restrictAlong τ (kerPartition (g a)) = q).card : ℝ) =
      ∑ τ : Equiv.Perm (Fin N), if restrictAlong τ (kerPartition (g a)) = q then 1 else 0 := by
    intro a
    rw [← sum_filter]
    simp
  simp_rw [havg]
  rw [← sum_div]
  simp_rw [hcount, mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp_rw [← sum_filter, hinv]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hK

end

end Rhone.Coalescent.CanningsFiniteRealization
