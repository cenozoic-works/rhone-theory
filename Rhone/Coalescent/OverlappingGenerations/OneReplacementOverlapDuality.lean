/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.CanningsBlockDuality
public import Rhone.Coalescent.OverlappingGenerations.GlobalPartialReplacement
public import Rhone.Coalescent.OverlappingGenerations.MoranOverlapDuality
public import Rhone.MarkovChain.MoranCannings
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Factorial sampling duality for one-copy partial replacement

Source: berestycki2009, Thm 2.3, pp. 44–45. -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.GlobalPartialReplacement

open Finset Matrix
open Rhone.Coalescent

variable {M : ℕ}

theorem singleton_vacancy (hM : 0 < M) (s : Retained M 1) :
    ∃ d : Fin M, vacant s = {d} := card_eq_one.mp (vacant_card hM s)

def removedCopy (hM : 0 < M) (s : Retained M 1) : Fin M :=
  Classical.choose (singleton_vacancy hM s)

private theorem mem_retained_iff (hM : 0 < M) (s : Retained M 1) (i : Fin M) :
    i ∈ s.val ↔ i ≠ removedCopy hM s := by
  have he : vacant s = {removedCopy hM s} :=
    Classical.choose_spec (singleton_vacancy hM s)
  have h := Finset.ext_iff.mp he i
  simp [vacant] at h
  tauto

def retainExcept (d : Fin M) : Retained M 1 :=
  ⟨univ.erase d, mem_powersetCard.mpr
    ⟨subset_univ _, by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]⟩⟩

def retainedOneEquiv (hM : 0 < M) : Retained M 1 ≃ Fin M where
  toFun := removedCopy hM
  invFun := retainExcept
  left_inv s := by
    apply Subtype.ext
    ext i
    simp [retainExcept, mem_retained_iff hM]
  right_inv d := by
    have hd : d ∉ (retainExcept d).val := by simp [retainExcept]
    by_contra hne
    exact hd ((mem_retained_iff hM (retainExcept d) d).2 (Ne.symm hne))

def oneReplacementEvent (hM : 0 < M) : Event M 1 ≃ Fin M × Fin M :=
  ((retainedOneEquiv hM).prodCongr (Equiv.funUnique (Fin 1) (Fin M))).trans
    (Equiv.prodComm (Fin M) (Fin M))

theorem oneReplacement_rosterUpdate (hM : 0 < M) (e : Event M 1)
    (x : Fin M → Bool) (i : Fin M) :
    rosterUpdate hM x e i = if i = (oneReplacementEvent hM e).2
      then x (oneReplacementEvent hM e).1 else x i := by
  change x (parent hM e i) = if i = removedCopy hM e.1 then x (e.2 0) else x i
  by_cases hi : i ∈ e.1.val
  · simp [parent, hi, (mem_retained_iff hM e.1 i).1 hi]
  · have he : i = removedCopy hM e.1 := by
      by_contra h
      exact hi ((mem_retained_iff hM e.1 i).2 h)
    rw [ite_eq_left he]
    unfold parent
    rw [dite_eq_right hi]
    apply congrArg (fun j : Fin 1 => x (e.2 j))
    exact Subsingleton.elim _ _

theorem oneReplacement_offspring (hM : 0 < M) (e : Event M 1) (i : Fin M) :
    offspring e i = moranOffspring M (oneReplacementEvent hM e) i := by
  change stays e i + born e i =
    (if i = removedCopy hM e.1 then 0 else 1) + (if i = e.2 0 then 1 else 0)
  simp only [stays, born, Fin.sum_univ_one, mem_retained_iff hM]
  simp [eq_comm]

theorem oneReplacement_event_weight (hM : 0 < M) (e : Event M 1) :
    (model (B := 1) hM hM).w e = (moranModel M hM).w (oneReplacementEvent hM e) := by
  change (Fintype.card (Event M 1) : ℝ)⁻¹ = 1 / (M : ℝ) ^ 2
  rw [Fintype.card_congr (oneReplacementEvent hM), Fintype.card_prod, Fintype.card_fin]
  simp [pow_two, one_div]

theorem oneReplacement_countKernel (hM : 0 < M) :
    (model (B := 1) hM hM).countKernel = (moranModel M hM).countKernel := by
  funext i j
  unfold CanningsModel.countKernel
  apply Fintype.sum_equiv (oneReplacementEvent hM)
  intro e
  have hν : ∀ k, (model (B := 1) hM hM).ν e k = (moranModel M hM).ν (oneReplacementEvent hM e) k :=
    oneReplacement_offspring hM e
  simp_rw [hν, oneReplacement_event_weight hM e]

theorem oneReplacement_countChain (hM : 0 < M) :
    (model (B := 1) hM hM).countChain = moranChain M 1 one_pos := by
  rw [← moranModel_countChain M hM]
  have hp : (model (B := 1) hM hM).countChain.P = (moranModel M hM).countChain.P :=
    oneReplacement_countKernel hM
  generalize (model (B := 1) hM hM).countChain = C at hp ⊢
  generalize (moranModel M hM).countChain = D at hp ⊢
  cases C
  cases D
  cases hp
  rfl

private theorem hypergeom_det_unit (M : ℕ) : IsUnit (hypergeomDual M).det := by
  have h : (hypergeomDual M).IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    simp [hypergeomDual, Nat.choose_eq_zero_of_lt hij]
  rw [Matrix.det_of_isLowerTriangular _ h, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => by
    simp [hypergeomDual, (choose_pos_of_fin i).ne'])

private theorem ancestralMatrix_eq_moran {Ω : Type*} [Fintype Ω]
    (C : CanningsModel M Ω) (hC : C.countChain = moranChain M 1 one_pos) :
    (canningsAncestralChain C).P = (moranBlockChain M).P := by
  have h := (cannings_blockCount_duality C).step
  rw [hC] at h
  change (moranChain M 1 one_pos).P * hypergeomDual M =
    hypergeomDual M * (canningsAncestralChain C).Pᵀ at h
  have he := h.symm.trans (moran_blockCount_duality M).step
  have hc := congrArg (fun A => (hypergeomDual M)⁻¹ * A) he
  apply Matrix.transpose_injective
  simpa only [Matrix.nonsing_inv_mul_cancel_left (hypergeomDual M) _ (hypergeom_det_unit M)]
    using hc

theorem oneReplacement_ancestralMatrix (hM : 0 < M) :
    (canningsAncestralChain (model (B := 1) hM hM)).P = (moranBlockChain M).P :=
  ancestralMatrix_eq_moran _ (oneReplacement_countChain hM)

theorem oneReplacement_discrete_duality (hM : 0 < M) :
    (model (B := 1) hM hM).countChain.MomentDuality
      (canningsAncestralChain (model (B := 1) hM hM)) (hypergeomDual M) :=
  cannings_blockCount_duality _

def oneReplacementCalendar (hM : 0 < M) (r : ℝ) (hr : 0 < r) :
    RateChain (Fin (M + 1)) :=
  (model (B := 1) hM hM).countChain.discreteGenerator.scaled r hr

def oneReplacementAncestralCalendar (hM : 0 < M) (r : ℝ) (hr : 0 < r) :
    RateChain (Fin (M + 1)) :=
  (canningsAncestralChain (model (B := 1) hM hM)).discreteGenerator.scaled r hr

theorem oneReplacement_ancestral_Q (hM : 0 < M) (r : ℝ) (hr : 0 < r) :
    (oneReplacementAncestralCalendar hM r hr).Q =
      (r * (2 / (M : ℝ) ^ 2)) • (blockChain M).Q := by
  change r • ((canningsAncestralChain (model (B := 1) hM hM)).P - 1) = _
  rw [oneReplacement_ancestralMatrix hM]
  change r • ((1 + (2 / (M : ℝ) ^ 2) • (blockChain M).Q) - 1) = _
  rw [add_sub_cancel_left, smul_smul]

theorem oneReplacement_pair_rate (hM : 2 ≤ M) (r : ℝ) (hr : 0 < r) :
    (oneReplacementAncestralCalendar (by omega : 0 < M) r hr).Q
      ⟨2, by omega⟩ ⟨1, by omega⟩ = r * (2 / (M : ℝ) ^ 2) := by
  rw [oneReplacement_ancestral_Q]
  norm_num [blockChain_Q, blockQ, coalRate]

theorem oneReplacement_calendar_duality (hM : 0 < M) (r : ℝ) (hr : 0 < r) :
    (oneReplacementCalendar hM r hr).MomentDuality
      (oneReplacementAncestralCalendar hM r hr) (hypergeomDual M) := by
  apply RateChain.MomentDuality.of_generator
  change (r • ((model (B := 1) hM hM).countChain.P - 1)) * hypergeomDual M =
    hypergeomDual M * (r • ((canningsAncestralChain (model (B := 1) hM hM)).P - 1))ᵀ
  rw [oneReplacement_countChain hM, oneReplacement_ancestralMatrix hM]
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_sub,
    Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    (moran_blockCount_duality M).step]

theorem oneReplacement_factorial_sample (hM : 0 < M) (r : ℝ) (hr : 0 < r)
    (t : ℝ) (i n : Fin (M + 1)) :
    ∑ j, (oneReplacementCalendar hM r hr).semigroup t i j *
        ((j.val.descFactorial n.val : ℝ) / M.descFactorial n.val) =
      ∑ k, (oneReplacementAncestralCalendar hM r hr).semigroup t n k *
        ((i.val.descFactorial k.val : ℝ) / M.descFactorial k.val) := by
  simpa only [hypergeomDual_eq_descFactorial] using
    (oneReplacement_calendar_duality hM r hr).semigroup_apply t i n

theorem oneReplacement_haploid_factorial_sample (hN : 2 ≤ M) (t : ℝ)
    (i n : Fin (M + 1)) :
    ∑ j, (oneReplacementCalendar (by omega : 0 < M) M (by positivity)).semigroup t i j *
        ((j.val.descFactorial n.val : ℝ) / M.descFactorial n.val) =
      ∑ k, (oneReplacementAncestralCalendar (by omega : 0 < M) M
        (by positivity)).semigroup t n k *
        ((i.val.descFactorial k.val : ℝ) / M.descFactorial k.val) :=
  oneReplacement_factorial_sample (by omega) M (by positivity) t i n

theorem oneReplacement_diploid_factorial_sample (N : ℕ) (hN : 0 < N) (t : ℝ)
    (i n : Fin (2 * N + 1)) :
    ∑ j, (oneReplacementCalendar (by omega : 0 < 2 * N) (2 * (N : ℝ))
        (by positivity)).semigroup t i j *
        ((j.val.descFactorial n.val : ℝ) / (2 * N).descFactorial n.val) =
      ∑ k, (oneReplacementAncestralCalendar (by omega : 0 < 2 * N) (2 * (N : ℝ))
        (by positivity)).semigroup t n k *
        ((i.val.descFactorial k.val : ℝ) / (2 * N).descFactorial k.val) :=
  oneReplacement_factorial_sample (by omega) (2 * (N : ℝ)) (by positivity) t i n

def oneReplacementCanningsCalendar (hM : 0 < M) : RateChain (Fin (M + 1)) :=
  (moranModel M hM).countChain.discreteGenerator.scaled M (by exact_mod_cast hM)

def oneReplacementCanningsAncestralCalendar (hM : 0 < M) : RateChain (Fin (M + 1)) :=
  (canningsAncestralChain (moranModel M hM)).discreteGenerator.scaled M (by exact_mod_cast hM)

theorem oneReplacement_cannings_factorial_sample (hM : 2 ≤ M) (t : ℝ) (i n : Fin (M + 1)) :
    ∑ j, (oneReplacementCanningsCalendar (by omega : 0 < M)).semigroup t i j *
        ((j.val.descFactorial n.val : ℝ) / M.descFactorial n.val) =
      ∑ k, (oneReplacementCanningsAncestralCalendar (by omega : 0 < M)).semigroup t n k *
        ((i.val.descFactorial k.val : ℝ) / M.descFactorial k.val) := by
  have hpos : 0 < M := by omega
  have hP := ancestralMatrix_eq_moran (moranModel M hpos) (moranModel_countChain M hpos)
  have hD : canningsAncestralChain (moranModel M hpos) = moranBlockChain M := by
    generalize canningsAncestralChain (moranModel M hpos) = C at hP ⊢
    generalize moranBlockChain M = D at hP ⊢
    cases C
    cases D
    cases hP
    rfl
  unfold oneReplacementCanningsCalendar oneReplacementCanningsAncestralCalendar
  rw [moranModel_countChain, hD]
  exact moran_overlap_calendar_sample M hpos t i n

theorem oneReplacement_calendar_pair_rate (hM : 2 ≤ M) :
    (oneReplacementAncestralCalendar (by omega : 0 < M) M (by positivity)).Q
      ⟨2, by omega⟩ ⟨1, by omega⟩ = 2 / (M : ℝ) := by
  rw [oneReplacement_pair_rate hM]
  have hne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

theorem oneReplacement_excluding_self_generator {S : Type*} (hM : 2 ≤ M)
    (update : Fin M × Fin M → S → S) (hloop : ∀ i x, update (i, i) x = x)
    (f : S → ℝ) (x : S) :
    (∑ pd ∈ (univ : Finset (Fin M × Fin M)).filter (fun pd => pd.1 ≠ pd.2),
      (f (update pd x) - f x)) / ((M : ℝ) - 1) =
    ((M : ℝ) / ((M : ℝ) - 1)) *
      ((∑ pd, (f (update pd x) - f x)) / (M : ℝ)) := by
  have hthin : (∑ pd ∈ (univ : Finset (Fin M × Fin M)).filter (fun pd => pd.1 ≠ pd.2),
      (f (update pd x) - f x)) = ∑ pd, (f (update pd x) - f x) := by
    rw [sum_filter]
    apply sum_congr rfl
    rintro ⟨p,d⟩ _
    by_cases he : p = d
    · subst d
      simp [hloop]
    · simp [he]
  rw [hthin]
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hne : (M : ℝ) ≠ 0 := by linarith
  have hne' : (M : ℝ) - 1 ≠ 0 := by linarith
  field_simp

def oneReplacementParent (pd : Fin M × Fin M) (i : Fin M) : Fin M :=
  if i = pd.2 then pd.1 else i

theorem oneReplacement_excluding_self_forward (hM : 2 ≤ M)
    (f : (Fin M → Bool) → ℝ) (x : Fin M → Bool) :
    (∑ pd ∈ (univ : Finset (Fin M × Fin M)).filter (fun pd => pd.1 ≠ pd.2),
      (f (x ∘ oneReplacementParent pd) - f x)) / ((M : ℝ) - 1) =
    ((M : ℝ) / ((M : ℝ) - 1)) *
      ((∑ pd, (f (x ∘ oneReplacementParent pd) - f x)) / (M : ℝ)) := by
  refine oneReplacement_excluding_self_generator hM (fun pd x => x ∘ oneReplacementParent pd)
    (fun i x => ?_) f x
  ext j
  by_cases hj : j = i <;> simp [oneReplacementParent, hj]

theorem oneReplacement_excluding_self_backward (hM : 2 ≤ M)
    (f : Finset (Fin M) → ℝ) (S : Finset (Fin M)) :
    (∑ pd ∈ (univ : Finset (Fin M × Fin M)).filter (fun pd => pd.1 ≠ pd.2),
      (f (S.image (oneReplacementParent pd)) - f S)) / ((M : ℝ) - 1) =
    ((M : ℝ) / ((M : ℝ) - 1)) *
      ((∑ pd, (f (S.image (oneReplacementParent pd)) - f S)) / (M : ℝ)) := by
  refine oneReplacement_excluding_self_generator hM (fun pd S => S.image (oneReplacementParent pd))
    (fun i S => ?_) f S
  have h : oneReplacementParent (i, i) = id := by
    funext j
    by_cases hj : j = i <;> simp [oneReplacementParent, hj]
  simp [h]

theorem oneReplacement_excluding_self_pair_rate (hM : 2 ≤ M) :
    (oneReplacementAncestralCalendar (by omega : 0 < M) ((M : ℝ)^2 / (M - 1))
      (by
        have hh : (2 : ℝ) ≤ M := by exact_mod_cast hM
        exact div_pos (sq_pos_of_pos (by linarith)) (by linarith))).Q
      ⟨2, by omega⟩ ⟨1, by omega⟩ = 2 / ((M : ℝ) - 1) := by
  rw [oneReplacement_pair_rate hM]
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hne : (M : ℝ) ≠ 0 := by linarith
  have hne' : (M : ℝ) - 1 ≠ 0 := by linarith
  field_simp

theorem oneReplacement_normalized_ancestral_Q (hM : 2 ≤ M) :
    (oneReplacementAncestralCalendar (by omega : 0 < M) ((M : ℝ)^2 / 2)
      (by
        have hh : (2 : ℝ) ≤ M := by exact_mod_cast hM
        exact div_pos (sq_pos_of_pos (by linarith)) (by norm_num))).Q = (blockChain M).Q := by
  rw [oneReplacement_ancestral_Q]
  have hne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : (M : ℝ)^2 / 2 * (2 / (M : ℝ)^2) = 1 := by field_simp
  rw [h, one_smul]

def oneReplacementSourceRate (M : ℕ) : ℝ := (M : ℝ) ^ 2 / (M - 1)

theorem oneReplacementSourceRate_pos (hM : 2 ≤ M) : 0 < oneReplacementSourceRate M := by
  have hh : (2 : ℝ) ≤ M := by exact_mod_cast hM
  exact div_pos (sq_pos_of_pos (by linarith)) (by linarith)

theorem oneReplacement_source_factorial_sample (hM : 2 ≤ M) (t : ℝ)
    (i n : Fin (M + 1)) :
    ∑ j, (oneReplacementCalendar (by omega : 0 < M) (oneReplacementSourceRate M)
        (oneReplacementSourceRate_pos hM)).semigroup t i j *
        ((j.val.descFactorial n.val : ℝ) / M.descFactorial n.val) =
      ∑ k, (oneReplacementAncestralCalendar (by omega : 0 < M) (oneReplacementSourceRate M)
        (oneReplacementSourceRate_pos hM)).semigroup t n k *
        ((i.val.descFactorial k.val : ℝ) / M.descFactorial k.val) :=
  oneReplacement_factorial_sample (by omega) _ (oneReplacementSourceRate_pos hM) t i n

theorem oneReplacement_source_rescaling (hM : 2 ≤ M) :
    oneReplacementSourceRate M * (((M : ℝ) - 1) / 2) = (M : ℝ) ^ 2 / 2 := by
  have hh : (2 : ℝ) ≤ M := by exact_mod_cast hM
  unfold oneReplacementSourceRate
  field_simp [show (M : ℝ) - 1 ≠ 0 by linarith]

theorem oneReplacement_two_isolated_demes {L : ℕ}
    (hM : 0 < M) (hL : 0 < L) (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (t : ℝ) (i n : Fin (M + 1)) (j m : Fin (L + 1)) :
    (∑ a, ∑ b, (oneReplacementCalendar hM r hr).semigroup t i a *
        (oneReplacementCalendar hL s hs).semigroup t j b *
        (((a.val.descFactorial n.val : ℝ) / M.descFactorial n.val) *
          ((b.val.descFactorial m.val : ℝ) / L.descFactorial m.val))) =
      ∑ a, ∑ b, (oneReplacementAncestralCalendar hM r hr).semigroup t n a *
        (oneReplacementAncestralCalendar hL s hs).semigroup t m b *
        (((i.val.descFactorial a.val : ℝ) / M.descFactorial a.val) *
          ((j.val.descFactorial b.val : ℝ) / L.descFactorial b.val)) := by
  calc
    _ = (∑ a, (oneReplacementCalendar hM r hr).semigroup t i a *
          ((a.val.descFactorial n.val : ℝ) / M.descFactorial n.val)) *
        (∑ b, (oneReplacementCalendar hL s hs).semigroup t j b *
          ((b.val.descFactorial m.val : ℝ) / L.descFactorial m.val)) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    _ = (∑ a, (oneReplacementAncestralCalendar hM r hr).semigroup t n a *
          ((i.val.descFactorial a.val : ℝ) / M.descFactorial a.val)) *
        (∑ b, (oneReplacementAncestralCalendar hL s hs).semigroup t m b *
          ((j.val.descFactorial b.val : ℝ) / L.descFactorial b.val)) := by
      rw [oneReplacement_factorial_sample hM r hr, oneReplacement_factorial_sample hL s hs]
    _ = _ := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring

end Rhone.MarkovChain.GlobalPartialReplacement
