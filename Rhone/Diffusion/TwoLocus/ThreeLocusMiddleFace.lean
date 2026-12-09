/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Diffusion.TwoLocus.MaskRecombinationMarginalGenerator

/-! # The middle-monomorphic face of the independent-switch three-locus model -/

@[expose] public section

namespace Rhone.Diffusion

open MvPolynomial Finset

/-- The three biallelic marker haplotype space. -/
abbrev ThreeLocusHaplotype := Fin 3 → Fin 2

/-- The outer-marker haplotype space. -/
abbrev OuterHaplotype := Fin 2 × Fin 2

/-- Insert the middle allele between the two outer alleles. -/
def withMiddleMarker (m : Fin 2) (g : OuterHaplotype) : ThreeLocusHaplotype :=
  fun i => if i = 0 then g.1 else if i = 1 then m else g.2

@[simp] theorem withMiddleMarker_zero (m : Fin 2) (g : OuterHaplotype) :
    withMiddleMarker m g 0 = g.1 := rfl

@[simp] theorem withMiddleMarker_one (m : Fin 2) (g : OuterHaplotype) :
    withMiddleMarker m g 1 = m := rfl

@[simp] theorem withMiddleMarker_two (m : Fin 2) (g : OuterHaplotype) :
    withMiddleMarker m g 2 = g.2 := rfl

/-- Partition the eight coordinates by the middle allele. -/
def middleMarkerEquiv : ThreeLocusHaplotype ≃ OuterHaplotype ⊕ OuterHaplotype where
  toFun g := if g 1 = 0 then Sum.inl (g 0, g 2) else Sum.inr (g 0, g 2)
  invFun := Sum.elim (withMiddleMarker 0) (withMiddleMarker 1)
  left_inv g := by
    by_cases h : g 1 = 0
    · funext i
      fin_cases i <;> simp [h]
    · have h₁ : g 1 = 1 := by omega
      funext i
      fin_cases i <;> simp [h₁]
  right_inv h := by
    rcases h with g | g <;> simp

@[simp] theorem middleMarkerEquiv_embed (g : OuterHaplotype) :
    middleMarkerEquiv (withMiddleMarker 0 g) = Sum.inl g := by
  simp [middleMarkerEquiv]

/-- Extend a two-locus point by zero on the haplotypes carrying middle allele one. -/
noncomputable def extendMiddleFace (x : OuterHaplotype → ℝ) (g : ThreeLocusHaplotype) : ℝ :=
  if g 1 = 0 then x (g 0, g 2) else 0

@[simp] theorem extendMiddleFace_on (x : OuterHaplotype → ℝ) (g : OuterHaplotype) :
    extendMiddleFace x (withMiddleMarker 0 g) = x g := by simp [extendMiddleFace]

@[simp] theorem extendMiddleFace_off (x : OuterHaplotype → ℝ) (g : OuterHaplotype) :
    extendMiddleFace x (withMiddleMarker 1 g) = 0 := by simp [extendMiddleFace]

/-- Summing a weighted face function restricts to the four occupied coordinates. -/
theorem sum_extendMiddleFace (x : OuterHaplotype → ℝ) (F : ThreeLocusHaplotype → ℝ) :
    ∑ g, extendMiddleFace x g * F g = ∑ g, x g * F (withMiddleMarker 0 g) := by
  rw [← middleMarkerEquiv.symm.sum_comp (fun g => extendMiddleFace x g * F g)]
  simp [Fintype.sum_sum_type, middleMarkerEquiv]

/-- Substitute zero for the four off-face coordinates in any full polynomial test. -/
noncomputable def restrictMiddleFace (f : MvPolynomial ThreeLocusHaplotype ℝ) :
    MvPolynomial OuterHaplotype ℝ :=
  aeval (Sum.elim X (C ∘ fun _ => (0 : ℝ))) (rename middleMarkerEquiv f)

theorem eval_restrictMiddleFace (x : OuterHaplotype → ℝ)
    (f : MvPolynomial ThreeLocusHaplotype ℝ) :
    eval x (restrictMiddleFace f) = eval (extendMiddleFace x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [restrictMiddleFace]
  | add f g hf hg =>
    rw [show restrictMiddleFace (f + g) = restrictMiddleFace f + restrictMiddleFace g by
      simp [restrictMiddleFace]]
    simp [hf, hg]
  | mul_X f g hf =>
    have hg : eval x (restrictMiddleFace (X g)) = extendMiddleFace x g := by
      by_cases h : g 1 = 0 <;> simp [restrictMiddleFace, middleMarkerEquiv, extendMiddleFace, h]
    rw [show restrictMiddleFace (f * X g) = restrictMiddleFace f * restrictMiddleFace (X g) by
      simp [restrictMiddleFace]]
    simp [hf, hg]

/-- On-face partial differentiation commutes with restriction of every full test. -/
theorem pderiv_restrictMiddleFace (g : OuterHaplotype)
    (f : MvPolynomial ThreeLocusHaplotype ℝ) :
    pderiv g (restrictMiddleFace f) = restrictMiddleFace (pderiv (withMiddleMarker 0 g) f) := by
  have h := pderiv_rename middleMarkerEquiv.injective (withMiddleMarker 0 g) f
  rw [middleMarkerEquiv_embed] at h
  unfold restrictMiddleFace
  rw [← h, aeval_sumElim_pderiv_inl]

open Rhone.MarkovChain.Geiringer

/-- On the face, one child inherits only the two outer markers from the parental pair. -/
theorem assemble_withMiddleMarker_zero (B : Finset (Fin 3)) (hB : (0 : Fin 3) ∈ B)
    (g h : OuterHaplotype) :
    assemble B (withMiddleMarker 0 g) (withMiddleMarker 0 h) =
      withMiddleMarker 0 (g.1, if (2 : Fin 3) ∈ B then g.2 else h.2) := by
  funext l
  fin_cases l <;> simp [assemble, hB]

private theorem withMiddleMarker_injective (m : Fin 2) :
    Function.Injective (withMiddleMarker m) := by
  intro g h he
  apply Prod.ext
  · simpa using congrFun he (0 : Fin 3)
  · simpa using congrFun he (2 : Fin 3)

private theorem face_pair_sum (B : Finset (Fin 3)) (x : OuterHaplotype → ℝ)
    (h : ThreeLocusHaplotype) :
    (∑ g, ∑ k, extendMiddleFace x g * extendMiddleFace x k *
      (if assemble B g k = h then (1 : ℝ) else 0)) =
    ∑ g : OuterHaplotype, ∑ k : OuterHaplotype, x g * x k *
      (if assemble B (withMiddleMarker 0 g) (withMiddleMarker 0 k) = h then 1 else 0) := by
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [sum_extendMiddleFace]
  apply Finset.sum_congr rfl
  intro g _
  rw [sum_extendMiddleFace]

/-- No recombination mask introduces a middle allele from outside the parental face. -/
theorem recombination_extendMiddleFace_off (r : Finset (Fin 3) → ℝ)
    (x : OuterHaplotype → ℝ) (h : ThreeLocusHaplotype) (hh : h 1 ≠ 0) :
    recombination r (extendMiddleFace x) h = 0 := by
  unfold recombination
  simp_rw [face_pair_sum]
  have hne (B : Finset (Fin 3)) (g k : OuterHaplotype) :
      assemble B (withMiddleMarker 0 g) (withMiddleMarker 0 k) ≠ h := by
    intro he
    have hm := congrFun he (1 : Fin 3)
    simp [assemble] at hm
    exact hh hm.symm
  simp [hne]

/-- With a zero or double switch, the two outer alleles come from the first parent. -/
private theorem face_pair_sum_even (B : Finset (Fin 3)) (h₀ : (0 : Fin 3) ∈ B)
    (h₂ : (2 : Fin 3) ∈ B) (x : OuterHaplotype → ℝ) (hx : ∑ g, x g = 1)
    (h : OuterHaplotype) :
    (∑ g, ∑ k, extendMiddleFace x g * extendMiddleFace x k *
      (if assemble B g k = withMiddleMarker 0 h then (1 : ℝ) else 0)) = x h := by
  rw [face_pair_sum]
  simp_rw [assemble_withMiddleMarker_zero B h₀, ite_eq_left h₂,
    Prod.eta, (withMiddleMarker_injective 0).eq_iff]
  simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, ← Finset.mul_sum, hx, mul_one]
  simp

/-- With one switch, the outer-marker distribution is the product of its marginals. -/
private theorem face_pair_sum_odd (B : Finset (Fin 3)) (h₀ : (0 : Fin 3) ∈ B)
    (h₂ : (2 : Fin 3) ∉ B) (x : OuterHaplotype → ℝ) (h : OuterHaplotype) :
    (∑ g, ∑ k, extendMiddleFace x g * extendMiddleFace x k *
      (if assemble B g k = withMiddleMarker 0 h then (1 : ℝ) else 0)) =
    (∑ j, x (h.1, j)) * (∑ i, x (i, h.2)) := by
  rw [face_pair_sum]
  have hassemble (g k : OuterHaplotype) :
      assemble B (withMiddleMarker 0 g) (withMiddleMarker 0 k) = withMiddleMarker 0 h ↔
        g.1 = h.1 ∧ k.2 = h.2 := by
    rw [assemble_withMiddleMarker_zero B h₀, ite_eq_right h₂,
      (withMiddleMarker_injective 0).eq_iff]
    exact Prod.ext_iff
  simp only [hassemble]
  have hsplit (g k : OuterHaplotype) :
      x g * x k * (if g.1 = h.1 ∧ k.2 = h.2 then (1 : ℝ) else 0) =
      (if g.1 = h.1 then x g else 0) * (if k.2 = h.2 then x k else 0) := by
    by_cases hg : g.1 = h.1 <;> by_cases hk : k.2 = h.2 <;> simp [hg, hk]
  simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  rcases h with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp

/-- The effective outer-marker switching probability is the probability of exactly one switch. -/
def outerSwitchProbability (r₁ r₂ : ℝ) : ℝ :=
  (1 - r₁) * r₂ + r₁ * (1 - r₂)

/-- The middle-monomorphic restriction turns independent switching into the outer product flux. -/
theorem recombination_extendMiddleFace_on (r₁ r₂ : ℝ) (x : OuterHaplotype → ℝ)
    (hx : ∑ g, x g = 1) (g : OuterHaplotype) :
    recombination (threeLocusIndependentSwitchMask r₁ r₂) (extendMiddleFace x)
        (withMiddleMarker 0 g) =
      (1 - outerSwitchProbability r₁ r₂) * x g +
        outerSwitchProbability r₁ r₂ * (∑ j, x (g.1, j)) * (∑ i, x (i, g.2)) := by
  unfold recombination threeLocusIndependentSwitchMask
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [face_pair_sum_even Finset.univ (by decide) (by decide) x hx g,
    face_pair_sum_odd {0, 1} (by decide) (by decide) x g,
    face_pair_sum_odd {0} (by decide) (by decide) x g,
    face_pair_sum_even {0, 2} (by decide) (by decide) x hx g]
  simp [outerSwitchProbability]
  ring

/-- The full operator on the middle-monomorphic face is half the outer two-locus operator. -/
theorem maskRecombinationGenerator_extendMiddleFace
    (r₁ r₂ c : ℝ) (x : OuterHaplotype → ℝ) (hx : ∑ g, x g = 1)
    (f : MvPolynomial ThreeLocusHaplotype ℝ) (piA piB : Fin 2 → ℝ) :
    maskRecombinationGenerator (threeLocusIndependentSwitchMask r₁ r₂) c f
      (extendMiddleFace x) =
    eval x (twoLocusGenerator 0 0 (2 * c * outerSwitchProbability r₁ r₂)
      piA piB 0 0 (restrictMiddleFace f)) / 2 := by
  classical
  let e := withMiddleMarker 0
  let y := extendMiddleFace x
  let F := restrictMiddleFace f
  let B (g h : ThreeLocusHaplotype) := eval y (pderiv g (pderiv h f))
  have hB (g h : OuterHaplotype) : B (e g) (e h) = eval x (pderiv g (pderiv h F)) := by
    rw [show B (e g) (e h) = eval y (pderiv (e g) (pderiv (e h) f)) by rfl]
    simp only [F, pderiv_restrictMiddleFace, eval_restrictMiddleFace, e, y]
  have hc :
      (∑ g, ∑ h, y g * ((if g = h then (1 : ℝ) else 0) - y h) * B g h) =
      ∑ g, ∑ h, x g * ((if g = h then 1 else 0) - x h) * eval x (pderiv g (pderiv h F)) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [sum_extendMiddleFace]
    apply Finset.sum_congr rfl
    intro g _
    congr 1
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [sum_extendMiddleFace]
    change B (e g) (e g) - (∑ h : OuterHaplotype, x h * B (e g) (e h)) =
      eval x (pderiv g (pderiv g F)) -
        ∑ h : OuterHaplotype, x h * eval x (pderiv g (pderiv h F))
    simp only [hB]
  let r := threeLocusIndependentSwitchMask r₁ r₂
  let s := outerSwitchProbability r₁ r₂
  have hd :
      (∑ g, (recombination r y g - y g) * eval y (pderiv g f)) =
      s * ∑ g, ((∑ j, x (g.1, j)) * (∑ i, x (i, g.2)) - x g) *
        eval x (pderiv g F) := by
    rw [← middleMarkerEquiv.symm.sum_comp, Fintype.sum_sum_type]
    simp only [middleMarkerEquiv, Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr]
    have hoff (g : OuterHaplotype) :
        recombination r y (withMiddleMarker 1 g) = 0 :=
      recombination_extendMiddleFace_off r x _ (by simp)
    simp only [hoff, y, extendMiddleFace_off, sub_zero, zero_mul, Finset.sum_const_zero, add_zero]
    simp only [extendMiddleFace_on]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [recombination_extendMiddleFace_on r₁ r₂ x hx]
    simp only [F, pderiv_restrictMiddleFace, eval_restrictMiddleFace]
    unfold s
    ring
  change (∑ g, ∑ h, y g * ((if g = h then 1 else 0) - y h) * B g h) / 2 +
    c * (∑ g, (recombination r y g - y g) * eval y (pderiv g f)) =
      eval x (twoLocusGenerator 0 0 (2 * c * s) piA piB 0 0 F) / 2
  rw [hc, hd]
  simp [twoLocusGenerator, neutralGenerator, neutralDrift, margA, margB,
    mul_assoc, ← Finset.mul_sum]
  ring

end Rhone.Diffusion
