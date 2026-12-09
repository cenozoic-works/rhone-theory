module

public import Rhone.Coalescent.CanningsInbreedingEffective
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Cannings mutation identity-by-descent recursion -/

@[expose] public section
noncomputable section
namespace Rhone.Coalescent.CanningsMutationIbd
open Finset Rhone.MarkovChain
open Rhone.MarkovChain.EffectiveSize

variable {N : ℕ}

def mutationMass (u : ℝ) (b : Bool) : ℝ := if b then u else 1-u

def iidMass (u : ℝ) (f : Fin N → Bool) : ℝ := ∏ i, mutationMass u (f i)

theorem iidMass_sum (u : ℝ) : ∑ f : Fin N → Bool, iidMass u f = 1 := by
  unfold iidMass
  rw [← Fintype.prod_sum]
  have h : ∑ b : Bool, mutationMass u b = 1 := by
    simp [mutationMass]
  simp only [h,prod_const_one]

theorem iidMass_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (f : Fin N → Bool) :
    0 ≤ iidMass u f := by
  apply prod_nonneg
  intro i _
  unfold mutationMass
  split_ifs
  · exact hu0
  · exact sub_nonneg.mpr hu1

theorem iid_pair_retained (u : ℝ) (x y : Fin N) (hxy : x ≠ y) :
    (∑ f : Fin N → Bool, if f x=false ∧ f y=false then iidMass u f else 0) = (1-u)^2 := by
  let masked (i : Fin N) (b : Bool) := if (i=x ∨ i=y) ∧ b=true then 0 else mutationMass u b
  have hp (f : Fin N → Bool) : (if f x=false ∧ f y=false then iidMass u f else 0) =
      ∏ i, masked i (f i) := by
    by_cases h : f x=false ∧ f y=false
    · rw [ite_eq_left h]
      unfold iidMass
      apply prod_congr rfl
      intro i _
      by_cases hx : i=x
      · subst i; simp [masked,h.1]
      · by_cases hy : i=y
        · subst i; simp [masked,h.2]
        · simp [masked,hx,hy]
    · rw [ite_eq_right h]
      by_cases hx : f x=true
      · exact (prod_eq_zero (mem_univ x) (by simp [masked,hx])).symm
      · have hy : f y=true := by
          have hx' : f x=false := Bool.eq_false_of_not_eq_true hx
          cases hy : f y <;> simp_all
        exact (prod_eq_zero (mem_univ y) (by simp [masked,hy])).symm
  simp_rw [hp]
  rw [← Fintype.prod_sum]
  have hm (i : Fin N) : (∑ b : Bool, masked i b) =
      (if i=x then 1-u else 1)*(if i=y then 1-u else 1) := by
    by_cases hx : i=x
    · subst i
      simp [masked,mutationMass,hxy]
    · by_cases hy : i=y
      · subst i
        simp [masked,mutationMass,hx]
      · simp [masked,mutationMass,hx,hy]
  simp only [hm,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true,pow_two]

def mutatedLabels {A : Type*} (g : Fin N → A) (f : Fin N → Bool) (i : Fin N) :
    A ⊕ Fin N := if f i then Sum.inr i else Sum.inl (g i)

theorem fresh_label_pair_iff {A : Type*} (g : Fin N → A) (f : Fin N → Bool)
    {x y : Fin N} (hxy : x ≠ y) :
    mutatedLabels g f x = mutatedLabels g f y ↔ (f x=false ∧ f y=false) ∧ g x=g y := by
  cases hx : f x <;> cases hy : f y <;> simp [mutatedLabels,hx,hy,hxy]

def mutationMean {A E : Type*} [DecidableEq A] [Fintype E] (g : Fin N → A)
    (mass : E → ℝ) (flags : E → Fin N → Bool) : ℝ :=
  ∑ e, mass e * distinctCopyIbd N (mutatedLabels g (flags e))

theorem mutationMean_of_pairRetention {A E : Type*} [DecidableEq A] [Fintype E]
    (g : Fin N → A) (mass : E → ℝ) (flags : E → Fin N → Bool) (s : ℝ)
    (hs : ∀ x y : Fin N, x ≠ y →
      (∑ e, if flags e x=false ∧ flags e y=false then mass e else 0) = s) :
    mutationMean g mass flags = s*distinctCopyIbd N g := by
  unfold mutationMean
  simp_rw [distinct_copy_ibd_pushforward, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro ab _
  by_cases hd : ab.1 = ab.2
  · simp [distinctCopyPairMass,hd]
  · by_cases hg : g ab.1 = g ab.2
    · simp only [fresh_label_pair_iff _ _ hd,hg,and_true,ite_true]
      have h (e : E) :
          mass e * (if flags e ab.1 = false ∧ flags e ab.2 = false then
            distinctCopyPairMass N ab else 0) =
          (if flags e ab.1 = false ∧ flags e ab.2 = false then mass e else 0) *
            distinctCopyPairMass N ab := by
        split_ifs <;> simp
      simp_rw [h]
      rw [← sum_mul, hs _ _ hd]
    · simp [fresh_label_pair_iff _ _ hd,hg]

theorem iid_mutationMean {A : Type*} [DecidableEq A] (g : Fin N → A) (u : ℝ) :
    mutationMean g (iidMass u) id = (1-u)^2*distinctCopyIbd N g :=
  mutationMean_of_pairRetention _ _ _ _ (iid_pair_retained u)

theorem shared_mutationMean {A : Type*} [DecidableEq A] (g : Fin N → A) (u : ℝ) :
    mutationMean g (mutationMass u) (fun b _ => b) = (1-u)*distinctCopyIbd N g := by
  apply mutationMean_of_pairRetention
  intro x y hxy
  simp [mutationMass]

def postMutationIbd {A Ω : Type*} [DecidableEq A] [Fintype Ω] (W : CanningsModel N Ω)
    (g : Fin N → A) (u : ℝ) : ℝ :=
  ∑ ω, W.w ω * mutationMean (W.offspringLabel g ω) (iidMass u) id

theorem postMutationIbd_recursion {A Ω : Type*} [DecidableEq A] [Fintype Ω]
    (W : CanningsModel N Ω) (hN : 2 ≤ N) (g : Fin N → A) (u : ℝ) :
    postMutationIbd W g u = (1-u)^2*(W.pairCoalProb+(1-W.pairCoalProb)*distinctCopyIbd N g) := by
  unfold postMutationIbd
  simp_rw [iid_mutationMean]
  have h (ω : Ω) : W.w ω * ((1-u)^2*distinctCopyIbd N (W.offspringLabel g ω)) =
      (1-u)^2*(W.w ω * distinctCopyIbd N (W.offspringLabel g ω)) := by ring
  simp_rw [h]
  rw [← mul_sum]
  change _ = (1-u)^2*_
  exact congrArg (fun x : ℝ => (1-u)^2*x) (W.offspringDistinctIbd_eq_pairCoalProb hN g)

end Rhone.Coalescent.CanningsMutationIbd
