/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.LinkedSelection.PairStep
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Conditional two-lineage generator at a linked neutral site

Source: barton_etheridge_sturm2004, Remark 3.3. -/

@[expose] public section

namespace Rhone.MarkovChain.TwoTypeAugmented

open Finset Function MeasureTheory ProbabilityTheory TwoTypeCapture Filter Topology

variable {N : ℕ} (hN : 0 < N) (w : ℝ) (hw : 0 < w) (j : Fin (N+1))
  (r d : unitInterval)

def parentBackground {j : Fin (N+1)} : ParentId j → Bool := Sum.elim (fun _ => false) (fun _ => true)

def backgroundAverage (p : ℝ) (f : Bool → ℝ) := (1-p)*f false + p*f true

private theorem sum_linked_background (b : Bool) (hj : 0 < j.val) (hk : j.val < N)
    (f : Bool → ℝ) :
    (∑ a : ParentId j, (linkedNeutralParent hN w hw j r d b).real {a} * f (parentBackground a)) =
      backgroundAverage (linkedHighChance r d b) f := by
  have h := linkedNeutralParent_singletons hN w hw j r d b hj hk
  rw [Fintype.sum_sum_type]
  simp only [h.1,h.2,parentBackground,Sum.elim_inl,Sum.elim_inr,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,backgroundAverage]
  have h1 : (j.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  have h2 : ((N-j.val : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hk).ne'
  field_simp

noncomputable def linkedPairExpectation (b c : Bool) (f : Bool → Bool → ℝ) (g : Bool → ℝ) :=
  ∫ z : ParentId j × ParentId j,
    if z.1=z.2 then g (parentBackground z.1) else f (parentBackground z.1) (parentBackground z.2)
    ∂((linkedNeutralParent hN w hw j r d b).prod (linkedNeutralParent hN w hw j r d c))

theorem linkedPairExpectation_eq (b c : Bool) (hj : 0 < j.val) (hk : j.val < N)
    (f : Bool → Bool → ℝ) (g : Bool → ℝ) :
    linkedPairExpectation hN w hw j r d b c f g =
      backgroundAverage (linkedHighChance r d b)
        (fun a => backgroundAverage (linkedHighChance r d c) (f a)) +
      linkedHighChance r d b * linkedHighChance r d c / j.val * (g true - f true true) +
      (1-linkedHighChance r d b)*(1-linkedHighChance r d c) / ((N-j.val : ℕ) : ℝ) *
        (g false - f false false) := by
  classical
  let μ := linkedNeutralParent hN w hw j r d b
  let ν := linkedNeutralParent hN w hw j r d c
  let : IsProbabilityMeasure μ := linkedNeutralParent_probability hN w hw j r d b
  let : IsProbabilityMeasure ν := linkedNeutralParent_probability hN w hw j r d c
  let F := fun a k : ParentId j => f (parentBackground a) (parentBackground k)
  let G := fun a : ParentId j => g (parentBackground a) - F a a
  have entry (a k : ParentId j) : (if a=k then g (parentBackground a) else F a k) =
      F a k + if k=a then G a else 0 := by
    by_cases he : a=k
    · subst k; simp [G]
    · simp [he,Ne.symm he]
  have hs (a k : ParentId j) : (μ.prod ν).real {(a,k)} = μ.real {a} * ν.real {k} := by
    rw [← Set.singleton_prod_singleton, measureReal_prod_prod]
  have hsum (a : ParentId j) :
      (∑ k, μ.real {a} * ν.real {k} * (if a=k then g (parentBackground a) else F a k)) =
      μ.real {a} * backgroundAverage (linkedHighChance r d c) (f (parentBackground a)) +
      μ.real {a} * ν.real {a} * G a := by
    simp_rw [entry, mul_add, sum_add_distrib, mul_ite, mul_zero]
    simp only [sum_ite_eq', mem_univ, ite_true]
    rw [show (∑ k, μ.real {a} * ν.real {k} * F a k) =
        μ.real {a} * ∑ k, ν.real {k} * F a k by simp_rw [mul_assoc, mul_sum]]
    rw [show (∑ k, ν.real {k} * F a k) = _ from
      sum_linked_background hN w hw j r d c hj hk (f (parentBackground a))]
  have hdiag : (∑ a, μ.real {a} * ν.real {a} * G a) =
      linkedHighChance r d b * linkedHighChance r d c / j.val * (g true - f true true) +
      (1-linkedHighChance r d b)*(1-linkedHighChance r d c) / ((N-j.val : ℕ) : ℝ) *
        (g false - f false false) := by
    have hb := linkedNeutralParent_singletons hN w hw j r d b hj hk
    have hc := linkedNeutralParent_singletons hN w hw j r d c hj hk
    rw [Fintype.sum_sum_type]
    simp only [μ,ν,hb.1,hb.2,hc.1,hc.2,F,G,parentBackground,Sum.elim_inl,Sum.elim_inr,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have h1 : (j.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
    have h2 : ((N-j.val : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hk).ne'
    field_simp
    ring
  unfold linkedPairExpectation
  change (∫ z : ParentId j × ParentId j, (if z.1=z.2 then g (parentBackground z.1) else F z.1 z.2) ∂(μ.prod ν)) = _
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
  simp only [hs,smul_eq_mul,hsum,sum_add_distrib,hdiag,add_assoc]
  rw [show (∑ a, μ.real {a} * backgroundAverage (linkedHighChance r d c) (f (parentBackground a))) = _
    from sum_linked_background hN w hw j r d b hj hk (fun a => backgroundAverage (linkedHighChance r d c) (f a))]

def oppositeShare (d : ℝ) (b : Bool) := if b then 1-d else d

noncomputable def backgroundGenerator (ρ x : ℝ) (b c : Bool) (f : Bool → Bool → ℝ) (g : Bool → ℝ) :=
  ρ * oppositeShare x b * (f (!b) c - f b c) +
  ρ * oppositeShare x c * (f b (!c) - f b c) +
  if b=c then (g b - f b b) / (if b then x else 1-x) else 0

private theorem average_expansion (t R D : ℝ) (b c : Bool) (f : Bool → Bool → ℝ) :
    t*(backgroundAverage (linkedHighChance R D b)
      (fun a => backgroundAverage (linkedHighChance R D c) (f a)) - f b c) =
    (t*R)*oppositeShare D b*(f (!b) c - f b c) +
    (t*R)*oppositeShare D c*(f b (!c) - f b c) +
    (t*R)*oppositeShare D b * (R*oppositeShare D c) *
      (f (!b) (!c) - f (!b) c - f b (!c) + f b c) := by
  cases b <;> cases c <;> simp [backgroundAverage,linkedHighChance,oppositeShare] <;> ring

theorem scaled_linkedPairExpectation (b c : Bool) (hj : 0 < j.val) (hk : j.val < N)
    (f : Bool → Bool → ℝ) (g : Bool → ℝ) :
    (N : ℝ)*(linkedPairExpectation hN w hw j r d b c f g - f b c) =
    ((N : ℝ)*r)*oppositeShare d b*(f (!b) c - f b c) +
    ((N : ℝ)*r)*oppositeShare d c*(f b (!c) - f b c) +
    ((N : ℝ)*r)*oppositeShare d b * ((r : ℝ)*oppositeShare d c) *
      (f (!b) (!c) - f (!b) c - f b (!c) + f b c) +
    (linkedHighChance r d b * linkedHighChance r d c / (j.val/(N : ℝ))) * (g true-f true true) +
    ((1-linkedHighChance r d b) * (1-linkedHighChance r d c) / (1-j.val/(N : ℝ))) *
      (g false-f false false) := by
  rw [← average_expansion, linkedPairExpectation_eq hN w hw j r d b c hj hk, Nat.cast_sub hk.le]
  have h1 : (j.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  have h2 : (N : ℝ) - j.val ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk.ne')
  have h3 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [show 1-(j.val : ℝ)/N = (N-j.val : ℝ)/N by field_simp]
  field_simp
  ring

variable {I : Type*} {L : Filter I} {size : I → ℕ} (hsize : ∀ i, 0 < size i)
  (fitness : I → ℝ) (hfit : ∀ i, 0 < fitness i) (counts : ∀ i, Fin (size i+1))
  (hmid : ∀ i, 0 < (counts i).val) (hpol : ∀ i, (counts i).val < size i)
  (rec donor : I → unitInterval)

include hmid hpol in
theorem tendsto_linkedPairGenerator {x ρ : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hf : Tendsto (fun i => ((counts i).val : ℝ)/size i) L (𝓝 x))
    (hr : Tendsto (fun i => (rec i : ℝ)) L (𝓝 0))
    (hρ : Tendsto (fun i => (size i : ℝ)*(rec i : ℝ)) L (𝓝 ρ))
    (hd : Tendsto (fun i => (donor i : ℝ)) L (𝓝 x))
    (b c : Bool) (f : Bool → Bool → ℝ) (g : Bool → ℝ) :
    Tendsto (fun i => (size i : ℝ)*(linkedPairExpectation (hsize i) (fitness i) (hfit i) (counts i)
      (rec i) (donor i) b c f g - f b c)) L (𝓝 (backgroundGenerator ρ x b c f g)) := by
  have h1 : Tendsto (fun _ : I => (1 : ℝ)) L (𝓝 1) := tendsto_const_nhds
  have ho (a : Bool) : Tendsto (fun i => oppositeShare (donor i) a) L (𝓝 (oppositeShare x a)) := by
    cases a
    · exact hd
    · exact h1.sub hd
  have hl (a : Bool) : Tendsto (fun i => linkedHighChance (rec i) (donor i) a) L
      (𝓝 (if a then (1 : ℝ) else 0)) := by
    unfold linkedHighChance
    convert ((h1.sub hr).mul
      (tendsto_const_nhds (x := if a then (1 : ℝ) else 0))).add (hr.mul hd) using 1; simp
  simp_rw [fun i => scaled_linkedPairExpectation (hsize i) (fitness i) (hfit i) (counts i)
    (rec i) (donor i) b c (hmid i) (hpol i) f g]
  have e1 := (hρ.mul (ho b)).mul_const (f (!b) c - f b c)
  have e2 := (hρ.mul (ho c)).mul_const (f b (!c) - f b c)
  have e3 := ((hρ.mul (ho b)).mul (hr.mul (ho c))).mul_const
    (f (!b) (!c) - f (!b) c - f b (!c) + f b c)
  have e4 := (((hl b).mul (hl c)).div hf hx.ne').mul_const (g true-f true true)
  have e5 := (((h1.sub (hl b)).mul (h1.sub (hl c))).div
    (h1.sub hf) (sub_ne_zero.mpr hx'.ne')).mul_const (g false-f false false)
  have e := (((e1.add e2).add e3).add e4).add e5
  cases b <;> cases c <;> simpa [backgroundGenerator,oppositeShare,div_eq_mul_inv,mul_comm] using e

end Rhone.MarkovChain.TwoTypeAugmented
