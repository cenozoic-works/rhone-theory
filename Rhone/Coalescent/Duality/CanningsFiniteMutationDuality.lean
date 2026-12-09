/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.CanningsInbreedingEffective
public import Rhone.Coalescent.Duality.WrightFisherMutationFunctionDuality
public import Rhone.MarkovChain.Duality

/-! # Exact finite labelled Cannings duality for independent finite-alphabet mutation -/

public section

namespace Rhone.Coalescent

open Finset Matrix MarkovChain

variable {S W : Type*} [Fintype S] [DecidableEq S] [Fintype W]

noncomputable def finiteRandomMapChain (w : W → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (h1 : ∑ ω, w ω = 1) (F : W → S → S) : FinChain S where
  P s t := ∑ ω, if F ω s = t then w ω else 0
  nonneg _ _ := sum_nonneg fun ω _ => by split <;> simp [hw]
  row_sum s := by
    rw [sum_comm]
    simpa using h1

theorem finiteRandomMapChain_mulVec (w : W → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (h1 : ∑ ω, w ω = 1) (F : W → S → S) (g : S → ℝ) (s : S) :
    ∑ t, (finiteRandomMapChain w hw h1 F).P s t * g t = ∑ ω, w ω * g (F ω s) := by
  simp only [finiteRandomMapChain,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  simp [ite_mul]

section Cannings

variable {N k : ℕ} {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]

def canningsMutationMapMass (U : Matrix A A ℝ) (m : Fin N → A → A) : ℝ :=
  ∏ j, ∏ a, U a (m j a)

theorem sum_canningsMutationMapMass (U : Matrix A A ℝ) (hU : ∀ a, ∑ b, U a b = 1) :
    ∑ m : Fin N → A → A, canningsMutationMapMass U m = 1 := by
  let w (_ : Fin N) (m : A → A) := ∏ a, U a (m a)
  change (∑ m : Fin N → A → A, ∏ j, w j (m j)) = 1
  rw [← Fintype.prod_sum]
  have h : ∑ m : A → A, ∏ a, U a (m a) = 1 := by
    change (∑ m : A → A, ∏ a, (fun x y : A => U x y) a (m a)) = 1
    rw [← Fintype.prod_sum (fun x y : A => U x y)]
    simp [hU]
  simp [w,h]

private theorem sum_independent_typeMap_at (U : Matrix A A ℝ) (hU : ∀ a, ∑ b, U a b = 1)
    (a b : A) :
    ∑ m : A → A, (if m a = b then ∏ x, U x (m x) else 0) = U a b := by
  let w (x y : A) := if x = a ∧ y ≠ b then 0 else U x y
  have he (m : A → A) : (if m a = b then ∏ x, U x (m x) else 0) = ∏ x, w x (m x) := by
    by_cases hm : m a = b
    · rw [ite_eq_left hm]
      apply prod_congr rfl
      intro x _
      by_cases hx : x = a
      · subst x; simp [w,hm]
      · simp [w,hx]
    · rw [ite_eq_right hm]
      exact (prod_eq_zero (mem_univ a) (by simp [w,hm])).symm
  simp_rw [he]
  rw [← Fintype.prod_sum]
  have hrow (x : A) : ∑ y, w x y = if x = a then U a b else 1 := by
    by_cases hxa : x = a
    · subst x
      simp [w,ite_not]
    · simp [w,hxa,hU]
  simp [hrow]

theorem canningsMutationMapMass_outputs (U : Matrix A A ℝ) (hU : ∀ a, ∑ b, U a b = 1)
    (g z : Fin N → A) :
    ∑ m : Fin N → A → A, (if (fun j => m j (g j)) = z then canningsMutationMapMass U m else 0) =
      ∏ j, U (g j) (z j) := by
  classical
  let w (j : Fin N) (v : A → A) :=
    if v (g j) = z j then ∏ x, U x (v x) else 0
  have he (m : Fin N → A → A) :
      (if (fun j => m j (g j)) = z then canningsMutationMapMass U m else 0) = ∏ j, w j (m j) := by
    by_cases hm : (fun j => m j (g j)) = z
    · rw [ite_eq_left hm]
      unfold canningsMutationMapMass
      exact prod_congr rfl fun j _ => by simp [w,congrFun hm j]
    · rw [ite_eq_right hm]
      have hn : ∃ j, m j (g j) ≠ z j := by simpa only [funext_iff,not_forall] using hm
      obtain ⟨j,hj⟩ := hn
      exact (prod_eq_zero (mem_univ j) (by simp [w,hj])).symm
  simp_rw [he]
  rw [← Fintype.prod_sum]
  exact prod_congr rfl fun j _ => sum_independent_typeMap_at U hU (g j) (z j)

abbrev CanningsMutationInnovation (N : ℕ) (Ω A : Type*) :=
  Ω × (Equiv.Perm (Fin N) × (Fin N → A → A))

abbrev CanningsSampleTrace (N k : ℕ) (A : Type*) :=
  (Fin k → Fin N) × (Fin k → A → A)

noncomputable def canningsMutationInnovationMass (M : CanningsModel N Ω) (U : Matrix A A ℝ)
    (e : CanningsMutationInnovation N Ω A) : ℝ :=
  M.w e.1 * ((Fintype.card (Equiv.Perm (Fin N)) : ℝ)⁻¹ * canningsMutationMapMass U e.2.2)

omit [DecidableEq A] in
theorem canningsMutationInnovationMass_nonneg (M : CanningsModel N Ω) (U : Matrix A A ℝ)
    (hU : ∀ a b, 0 ≤ U a b) (e : CanningsMutationInnovation N Ω A) :
    0 ≤ canningsMutationInnovationMass M U e := by
  unfold canningsMutationInnovationMass canningsMutationMapMass
  exact mul_nonneg (M.w_nonneg _) (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (prod_nonneg fun _ _ => prod_nonneg fun _ _ => hU _ _))

theorem sum_canningsMutationInnovationMass (M : CanningsModel N Ω) (U : Matrix A A ℝ)
    (hU : ∀ a, ∑ b, U a b = 1) :
    ∑ e : CanningsMutationInnovation N Ω A, canningsMutationInnovationMass M U e = 1 := by
  have hn : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [Fintype.sum_prod_type,canningsMutationInnovationMass,← mul_sum,
    sum_canningsMutationMapMass U hU,mul_one,Finset.sum_const,card_univ,nsmul_eq_mul,
    inv_mul_cancel₀ hn,M.sum_w]

noncomputable def canningsShuffledParent (M : CanningsModel N Ω) (ω : Ω)
    (π : Equiv.Perm (Fin N)) (j : Fin N) : Fin N :=
  ((M.offspringCopyEquiv ω).symm (π j)).1

noncomputable def canningsMutationApply (M : CanningsModel N Ω)
    (e : CanningsMutationInnovation N Ω A) (g : Fin N → A) : Fin N → A :=
  fun j => e.2.2 j (g (canningsShuffledParent M e.1 e.2.1 j))

noncomputable def canningsMutationTraceApply (M : CanningsModel N Ω)
    (e : CanningsMutationInnovation N Ω A) (s : CanningsSampleTrace N k A) :
    CanningsSampleTrace N k A :=
  (fun i => canningsShuffledParent M e.1 e.2.1 (s.1 i),
    fun i => s.2 i ∘ e.2.2 (s.1 i))

def canningsApplyTrace (s : CanningsSampleTrace N k A) (g : Fin N → A) : Fin k → A :=
  fun i => s.2 i (g (s.1 i))

noncomputable def canningsFiniteMutationChain (M : CanningsModel N Ω) (U : Matrix A A ℝ)
    (h₀ : ∀ a b, 0 ≤ U a b) (h₁ : ∀ a, ∑ b, U a b = 1) : FinChain (Fin N → A) :=
  finiteRandomMapChain (canningsMutationInnovationMass M U)
    (canningsMutationInnovationMass_nonneg M U h₀) (sum_canningsMutationInnovationMass M U h₁)
    (canningsMutationApply M)

noncomputable def canningsFiniteMutationTraceChain (M : CanningsModel N Ω) (U : Matrix A A ℝ)
    (h₀ : ∀ a b, 0 ≤ U a b) (h₁ : ∀ a, ∑ b, U a b = 1) :
    FinChain (CanningsSampleTrace N k A) :=
  finiteRandomMapChain (canningsMutationInnovationMass M U)
    (canningsMutationInnovationMass_nonneg M U h₀) (sum_canningsMutationInnovationMass M U h₁)
    (canningsMutationTraceApply M)

theorem canningsFiniteMutationChain_P (M : CanningsModel N Ω) (U : Matrix A A ℝ)
    (h₀ : ∀ a b, 0 ≤ U a b) (h₁ : ∀ a, ∑ b, U a b = 1) (g z : Fin N → A) :
    (canningsFiniteMutationChain M U h₀ h₁).P g z =
      ∑ ω : Ω, M.w ω * ((Fintype.card (Equiv.Perm (Fin N)) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin N), ∏ j, U (g (canningsShuffledParent M ω π j)) (z j)) := by
  change (∑ e : CanningsMutationInnovation N Ω A, if canningsMutationApply M e g = z
    then canningsMutationInnovationMass M U e else 0) = _
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun ω _ => ?_
  rw [← mul_assoc,mul_sum]
  refine sum_congr rfl fun π _ => ?_
  rw [← canningsMutationMapMass_outputs U h₁ (fun j => g (canningsShuffledParent M ω π j)) z,
    mul_sum]
  exact sum_congr rfl fun m _ => by
    change (if (fun j => m j (g (canningsShuffledParent M ω π j))) = z
      then M.w ω * ((Fintype.card (Equiv.Perm (Fin N)) : ℝ)⁻¹ * canningsMutationMapMass U m)
      else 0) = _
    split <;> simp [mul_assoc]

theorem cannings_finiteMutation_sample_trace_duality (M : CanningsModel N Ω) (U : Matrix A A ℝ)
    (h₀ : ∀ a b, 0 ≤ U a b) (h₁ : ∀ a, ∑ b, U a b = 1) (f : (Fin k → A) → ℝ) :
    (canningsFiniteMutationChain M U h₀ h₁).MomentDuality
      (canningsFiniteMutationTraceChain M U h₀ h₁) (fun g s => f (canningsApplyTrace s g)) := by
  apply FinChain.MomentDuality.of_step
  ext g s
  have hF := finiteRandomMapChain_mulVec (canningsMutationInnovationMass M U)
    (canningsMutationInnovationMass_nonneg M U h₀) (sum_canningsMutationInnovationMass M U h₁)
    (canningsMutationApply M) (fun z => f (canningsApplyTrace s z)) g
  have hB := finiteRandomMapChain_mulVec (canningsMutationInnovationMass M U)
    (canningsMutationInnovationMass_nonneg M U h₀) (sum_canningsMutationInnovationMass M U h₁)
    (canningsMutationTraceApply M) (fun z : CanningsSampleTrace N k A =>
      f (canningsApplyTrace z g)) s
  change (∑ z, (canningsFiniteMutationChain M U h₀ h₁).P g z * f (canningsApplyTrace s z)) =
    ∑ z, f (canningsApplyTrace z g) * (canningsFiniteMutationTraceChain M U h₀ h₁).P s z
  simp_rw [mul_comm (f (canningsApplyTrace _ g))]
  change (∑ z, (finiteRandomMapChain ..).P g z * f (canningsApplyTrace s z)) =
    ∑ z, (finiteRandomMapChain ..).P s z * f (canningsApplyTrace z g)
  rw [hF,hB]
  rfl

def canningsInitialTrace {N k : ℕ} {A : Type*} (b : Fin k ↪ Fin N) :
    CanningsSampleTrace N k A := (b,fun _ => id)

theorem canningsFiniteMutation_sampleInj_duality (M : CanningsModel N Ω) (U : Matrix A A ℝ)
    (h₀ : ∀ a b, 0 ≤ U a b) (h₁ : ∀ a, ∑ b, U a b = 1) (t : ℕ)
    (f : (Fin k → A) → ℝ) (g : Fin N → A) :
    (canningsFiniteMutationChain M U h₀ h₁).expectN t (sampleInj N k f) g =
      ((N.descFactorial k : ℝ))⁻¹ * ∑ b : Fin k ↪ Fin N,
        (canningsFiniteMutationTraceChain M U h₀ h₁).expectN t
          (fun s => f (canningsApplyTrace s g)) (canningsInitialTrace b) := by
  let F := canningsFiniteMutationChain M U h₀ h₁
  let c : ℝ := ((N.descFactorial k : ℝ))⁻¹
  calc
    F.expectN t (sampleInj N k f) g =
        c * ∑ z, ∑ b : Fin k ↪ Fin N, F.stepN t g z * f (fun i => z (b i)) := by
      rw [FinChain.expectN_apply,mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [← mul_sum]
      unfold sampleInj
      dsimp [c]
      ring
    _ = c * ∑ b : Fin k ↪ Fin N, F.expectN t (fun z => f (fun i => z (b i))) g := by
      rw [sum_comm]
      rfl
    _ = _ := by
      congr 1
      refine sum_congr rfl fun b _ => ?_
      exact (cannings_finiteMutation_sample_trace_duality M U h₀ h₁ f).expectN_eq t g
        (canningsInitialTrace b)

end Cannings

end Rhone.Coalescent
