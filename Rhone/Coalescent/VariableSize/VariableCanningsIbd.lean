module

public import Rhone.Coalescent.CanningsInbreedingEffective

/-! # Variable cannings ibd -/

@[expose] public section
noncomputable section
namespace Rhone.Coalescent.VariableCanningsIbd
open Finset Rhone.MarkovChain
open Rhone.MarkovChain.EffectiveSize

structure OffspringLaw (P C : ℕ) (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  ν : Ω → Fin P → ℕ
  w_nonneg : ∀ ω, 0 ≤ w ω
  sum_w : ∑ ω, w ω = 1
  sum_ν : ∀ ω, ∑ a, ν ω a = C
  exchangeable : ∀ (σ : Equiv.Perm (Fin P)) (f : (Fin P → ℕ) → ℝ),
    ∑ ω, w ω * f (fun a => ν ω (σ a)) = ∑ ω, w ω * f (ν ω)

variable {P C : ℕ} {Ω : Type*} [Fintype Ω]

def pairCount (ν : Fin P → ℕ) (a b : Fin P) : ℝ :=
  (ν a : ℝ)*(ν b : ℝ) - if a=b then (ν a : ℝ) else 0

def OffspringLaw.meanCount (W : OffspringLaw P C Ω) (a b : Fin P) : ℝ :=
  ∑ ω, W.w ω * pairCount (W.ν ω) a b

def pairDen (C : ℕ) : ℝ := (C : ℝ)*(C-1 : ℕ)

def OffspringLaw.pairCoal (W : OffspringLaw P C Ω) : ℝ :=
  (∑ a, W.meanCount a a)/pairDen C

def OffspringLaw.childIbd {A : Type*} [DecidableEq A] (W : OffspringLaw P C Ω)
    (g : Fin P → A) : ℝ :=
  (∑ a, ∑ b, if g a = g b then W.meanCount a b else 0)/pairDen C

theorem meanCount_symm (W : OffspringLaw P C Ω) (a b : Fin P) :
    W.meanCount a b = W.meanCount b a := by
  unfold OffspringLaw.meanCount
  apply sum_congr rfl
  intro ω _
  by_cases h : a=b
  · subst b; rfl
  · simp [pairCount,h,Ne.symm h,mul_comm (W.ν ω a : ℝ) (W.ν ω b : ℝ)]

private theorem meanCount_sameLeft (W : OffspringLaw P C Ω) {a b d : Fin P}
    (hb : a≠b) (hd : a≠d) :
    W.meanCount a b = W.meanCount a d := by
  have h := W.exchangeable (Equiv.swap b d) (fun ν => (ν a : ℝ)*(ν b : ℝ))
  simp only [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hb hd] at h
  simpa [OffspringLaw.meanCount,pairCount,hb,hd] using h.symm

theorem meanCount_offdiag (W : OffspringLaw P C Ω) {a b x y : Fin P} (hab : a≠b)
    (hxy : x≠y) : W.meanCount a b = W.meanCount x y := by
  by_cases h : a=x
  · subst x
    exact meanCount_sameLeft W hab hxy
  · rw [meanCount_sameLeft W hab h, meanCount_symm W a x]
    exact meanCount_sameLeft W (Ne.symm h) hxy

theorem meanCount_total (W : OffspringLaw P C Ω) (hC : 1 ≤ C) :
    ∑ a, ∑ b, W.meanCount a b = pairDen C := by
  unfold OffspringLaw.meanCount
  conv_lhs =>
    arg 2
    intro a
    rw [sum_comm]
  rw [sum_comm]
  have hs (ω : Ω) : ∑ a, ∑ b, pairCount (W.ν ω) a b = pairDen C := by
    have hc : ∑ a, (W.ν ω a : ℝ) = C := by exact_mod_cast W.sum_ν ω
    unfold pairCount pairDen
    simp only [sum_sub_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true, hc,
      ← sum_mul, Nat.cast_sub hC, Nat.cast_one]
    ring
  simp_rw [← mul_sum, hs]
  rw [← sum_mul, W.sum_w, one_mul]

theorem pairCoal_factorial (W : OffspringLaw P C Ω) :
    W.pairCoal =
      (∑ ω, W.w ω * ∑ a, (W.ν ω a : ℝ)*((W.ν ω a : ℝ)-1))/pairDen C := by
  unfold OffspringLaw.pairCoal OffspringLaw.meanCount
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro ω _
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  simp [pairCount, mul_sub]

private theorem meanCount_split {A : Type*} [DecidableEq A] (W : OffspringLaw P C Ω)
    (g : Fin P → A) {x y : Fin P} (hxy : x≠y) :
    (∑ a, ∑ b, if g a=g b then W.meanCount a b else 0) =
      (∑ a, W.meanCount a a) + W.meanCount x y *
        ((∑ a, ∑ b, if g a=g b then (1:ℝ) else 0)-P) := by
  let t := W.meanCount x y
  have h (a b : Fin P) : (if g a=g b then W.meanCount a b else 0) =
      (if b=a then W.meanCount a a-t else 0) +
      t * (if g a=g b then 1 else 0) := by
    by_cases hab : a=b
    · subst b; simp
    · rw [meanCount_offdiag W hab hxy]
      by_cases hg : g a=g b <;> simp [Ne.symm hab,hg,t]
  simp only [h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← mul_sum,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp [t]
  ring

theorem childIbd_recursion {A : Type*} [DecidableEq A] (W : OffspringLaw P C Ω)
    (hP : 2 ≤ P) (hC : 2 ≤ C) (g : Fin P → A) :
    W.childIbd g = W.pairCoal + (1-W.pairCoal)*distinctCopyIbd P g := by
  let x : Fin P := ⟨0, by omega⟩
  let y : Fin P := ⟨1, by omega⟩
  have hxy : x≠y := by intro h; have := congrArg Fin.val h; contradiction
  have htotal := meanCount_split W (fun _ : Fin P => ()) hxy
  simp only [ite_true] at htotal
  rw [meanCount_total W (by omega)] at htotal
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at htotal
  have hP0 : (P : ℝ) ≠ 0 := by positivity
  have hP1 : ((P-1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show P-1 ≠ 0 by omega)
  have hC0 : pairDen C ≠ 0 := by
    unfold pairDen
    exact mul_ne_zero (by positivity) (by exact_mod_cast (show C-1 ≠ 0 by omega))
  have hcoef : W.meanCount x y * pairDen P = pairDen C - ∑ a, W.meanCount a a := by
    have hp : pairDen P = (P : ℝ)*P-P := by
      unfold pairDen
      rw [Nat.cast_sub (by omega : 1≤P), Nat.cast_one]
      ring
    rw [hp,htotal]
    ring
  unfold OffspringLaw.childIbd OffspringLaw.pairCoal
  rw [meanCount_split W g hxy, Rhone.Coalescent.EffectiveSize.distinctCopyIbd_eq_sum_sub]
  rw [← show pairDen P = (P:ℝ) * (P-1 : ℕ) by rfl]
  have hPden : pairDen P ≠ 0 := mul_ne_zero hP0 hP1
  have hc' : W.meanCount x y =
      (pairDen C - ∑ a, W.meanCount a a)/pairDen P := (eq_div_iff hPden).2 hcoef
  rw [hc']
  field_simp

def childCopyEquiv (W : OffspringLaw P C Ω) (ω : Ω) :
    (Σ a : Fin P, Fin (W.ν ω a)) ≃ Fin C :=
  Fintype.equivFinOfCardEq
    (by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact W.sum_ν ω)

def childLabels {A : Type*} (W : OffspringLaw P C Ω) (g : Fin P → A) (ω : Ω)
    (j : Fin C) : A := g ((childCopyEquiv W ω).symm j).1

private theorem childLabelPairs {A : Type*} [DecidableEq A] (W : OffspringLaw P C Ω)
    (g : Fin P → A) (ω : Ω) :
    (∑ i : Fin C, ∑ j : Fin C, if childLabels W g ω i = childLabels W g ω j then (1:ℝ) else 0) =
      ∑ a, ∑ b, if g a=g b then (W.ν ω a : ℝ)*(W.ν ω b : ℝ) else 0 := by
  have he : (∑ i : Fin C, ∑ j : Fin C,
      if childLabels W g ω i = childLabels W g ω j then (1:ℝ) else 0) =
      ∑ i : (Σ a : Fin P, Fin (W.ν ω a)), ∑ j : (Σ a : Fin P, Fin (W.ν ω a)),
        if g i.1 = g j.1 then (1:ℝ) else 0 :=
    Fintype.sum_equiv (childCopyEquiv W ω).symm _ _ (fun i =>
      Fintype.sum_equiv (childCopyEquiv W ω).symm _ _ (fun j => rfl))
  have hr (c : A) : (∑ j : (Σ a : Fin P, Fin (W.ν ω a)),
      if c = g j.1 then (1:ℝ) else 0) = ∑ b, if c=g b then (W.ν ω b : ℝ) else 0 := by
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro b _
    change (∑ _ : Fin (W.ν ω b), if c=g b then (1:ℝ) else 0) = _
    by_cases h : c=g b <;> simp [h,nsmul_eq_mul]
  rw [he]
  simp_rw [hr]
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro a _
  change (∑ _ : Fin (W.ν ω a), ∑ b, if g a=g b then (W.ν ω b : ℝ) else 0) = _
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
  apply sum_congr rfl
  intro b _
  by_cases h : g a=g b <;> simp [h]

private theorem childIbd_one_outcome {A : Type*} [DecidableEq A] (W : OffspringLaw P C Ω)
    (g : Fin P → A) (ω : Ω) :
    distinctCopyIbd C (childLabels W g ω) =
      (∑ a, ∑ b, if g a=g b then pairCount (W.ν ω) a b else 0)/pairDen C := by
  rw [Rhone.Coalescent.EffectiveSize.distinctCopyIbd_eq_sum_sub, childLabelPairs, ← div_eq_mul_one_div]
  unfold pairDen
  congr 1
  have hs (a b : Fin P) : (if g a=g b then pairCount (W.ν ω) a b else 0) =
      (if g a=g b then (W.ν ω a:ℝ)*(W.ν ω b:ℝ) else 0) -
        (if b=a then (W.ν ω a:ℝ) else 0) := by
    by_cases h : a=b
    · subst b; simp [pairCount]
    · by_cases hg : g a=g b <;> simp [pairCount,h,Ne.symm h,hg]
  have hc : ∑ a, (W.ν ω a : ℝ) = C := by exact_mod_cast W.sum_ν ω
  simp only [hs, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, hc]

theorem childIbd_eq_sample_expectation {A : Type*} [DecidableEq A]
    (W : OffspringLaw P C Ω) (g : Fin P → A) :
    W.childIbd g = ∑ ω, W.w ω * distinctCopyIbd C (childLabels W g ω) := by
  unfold OffspringLaw.childIbd OffspringLaw.meanCount
  have he (a b : Fin P) :
      (if g a=g b then ∑ ω, W.w ω * pairCount (W.ν ω) a b else 0) =
        ∑ ω, W.w ω * (if g a=g b then pairCount (W.ν ω) a b else 0) := by
    by_cases h : g a=g b <;> simp [h]
  simp_rw [he,childIbd_one_outcome,div_eq_mul_inv]
  conv_lhs =>
    lhs
    arg 2
    intro a
    rw [sum_comm]
  rw [sum_comm, sum_mul]
  simp only [← mul_sum, mul_assoc]

def OffspringLaw.ofFixed {N : ℕ} (W : CanningsModel N Ω) : OffspringLaw N N Ω :=
  ⟨W.w, W.ν, W.w_nonneg, W.sum_w, W.sum_ν, W.exchangeable⟩

theorem childIbd_ofFixed {N : ℕ} {A : Type*} [DecidableEq A]
    (W : CanningsModel N Ω) (g : Fin N → A) :
    (OffspringLaw.ofFixed W).childIbd g = W.offspringDistinctIbd g := by
  rw [childIbd_eq_sample_expectation]
  rfl

end Rhone.Coalescent.VariableCanningsIbd
