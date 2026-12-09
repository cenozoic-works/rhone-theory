/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.FlemingViot.GeneratorLaw
public import Rhone.Coalescent.FlemingViot.CoordinateLaw
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Identification from the polynomial generator equations -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Rhone.MarkovChain Rhone.Probability
open scoped Matrix NNReal ENNReal

namespace Rhone.Coalescent

local notation "I" => Set.Icc (0 : ℝ) 1

noncomputable def lambdaFVMomentDrift (Λ : Measure ℝ) (m : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 n, (n.choose k : ℝ) * lambdaRate Λ n k * (m (n - k + 1) - m n)

theorem lambdaFVMoment_hasDerivWithinAt (Λ : Measure ℝ) (x : ℝ)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ => lambdaFVMoment Λ s.toNNReal x n)
      (lambdaFVMomentDrift Λ (lambdaFVMoment Λ t.toNNReal x) n) (Set.Ici 0) t := by
  let R := lambdaBlockChain Λ n
  let g : Fin (n + 1) → ℝ := fun j => x ^ j.val
  have hd := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (n + 1))))
    (fun j _ => (R.hasDerivAt_semigroup' t (Fin.last n) j).mul_const ((x : ℝ) ^ j.val))
  change HasDerivAt (fun s => (R.semigroup s *ᵥ g) (Fin.last n))
    (((R.Q * R.semigroup t) *ᵥ g) (Fin.last n)) t at hd
  rw [← Matrix.mulVec_mulVec] at hd
  have hg : R.semigroup t *ᵥ g = fun j => lambdaFVMoment Λ t.toNNReal x j.val := by
    funext j
    have hj : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
    have he : Fin.castLE (Nat.succ_le_succ hj) (Fin.last j.val) = j := Fin.ext rfl
    calc
      _ = (R.semigroup t *ᵥ g) (Fin.castLE (Nat.succ_le_succ hj) (Fin.last j.val)) :=
        congrArg _ he.symm
      _ = ((lambdaBlockChain Λ j.val).semigroup t *ᵥ
        (g ∘ Fin.castLE (Nat.succ_le_succ hj))) (Fin.last j.val) :=
        lambdaBlockChain_semigroup_castLE Λ hj t g (Fin.last j.val)
      _ = _ := by
        rw [lambdaFVMoment_eq_blockCountOperator, Real.coe_toNNReal _ ht]
        rfl
  rw [hg] at hd
  have hrate := lambdaBlockChain_generator_eq_mergers Λ n (Fin.last n)
    (lambdaFVMoment Λ t.toNNReal x)
  simp only [Fin.val_last] at hrate
  change (R.Q *ᵥ (fun j => lambdaFVMoment Λ t.toNNReal x j.val)) (Fin.last n) =
    lambdaFVMomentDrift Λ (lambdaFVMoment Λ t.toNNReal x) n at hrate
  rw [hrate] at hd
  refine hd.hasDerivWithinAt.congr_of_mem (fun s hs => ?_) ht
  rw [lambdaFVMoment_eq_blockCountOperator, Real.coe_toNNReal _ hs]

theorem lambdaFVMoment_at_zero (Λ : Measure ℝ) (x : ℝ) (n : ℕ) :
    lambdaFVMoment Λ 0 x n = x ^ n := by
  rw [lambdaFVMoment_eq_blockCountOperator]
  simp [RateChain.semigroup_zero]

theorem lambdaFVMomentDrift_unique (Λ : Measure ℝ) {p q : ℝ → ℕ → ℝ}
    (h0 : p 0 = q 0)
    (hp : ∀ t ≥ 0, ∀ n, HasDerivWithinAt (fun s => p s n)
      (lambdaFVMomentDrift Λ (p t) n) (Set.Ici 0) t)
    (hq : ∀ t ≥ 0, ∀ n, HasDerivWithinAt (fun s => q s n)
      (lambdaFVMomentDrift Λ (q t) n) (Set.Ici 0) t)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) : p t n = q t n := by
  induction n using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    let c := lambdaTotalRate Λ n
    let d (u : ℝ) := p u n - q u n
    have hd (u : ℝ) (hu : 0 ≤ u) :
        HasDerivWithinAt d (-c * d u) (Set.Ici 0) u := by
      have h := (hp u hu n).sub (hq u hu n)
      convert h using 1
      unfold c d lambdaTotalRate lambdaFVMomentDrift
      rw [← Finset.sum_sub_distrib, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : n - k + 1 < n := by
        obtain ⟨_, _⟩ := Finset.mem_Icc.mp hk
        omega
      rw [ih _ hk' u hu]
      ring
    let E (u : ℝ) := Real.exp (c * u) * d u
    have hE (u : ℝ) (hu : u ∈ Set.Ici (0 : ℝ)) :
        HasDerivWithinAt E 0 (Set.Ici 0) u := by
      have h := (((hasDerivWithinAt_id (x := u) (s := Set.Ici 0)).const_mul c).exp).mul (hd u hu)
      convert h using 1
      · funext v
        rfl
      · ring
    have hconst := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun u hu => (hE u hu).differentiableWithinAt) (fun u hu => by
        rw [(hE u hu).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 u hu)]
        simp) ht Set.self_mem_Ici
    have hd0 : d 0 = 0 := sub_eq_zero.mpr (congrFun h0 n)
    have he0 : E t = 0 := by simpa [E, hd0] using hconst
    exact sub_eq_zero.mp ((mul_eq_zero.mp he0).resolve_left (Real.exp_ne_zero _))

theorem lambdaFVMoment_identification (Λ : Measure ℝ) (x : ℝ)
    (p : ℝ → ℕ → ℝ) (h0 : ∀ n, p 0 n = x ^ n)
    (hp : ∀ t ≥ 0, ∀ n, HasDerivWithinAt (fun s => p s n)
      (lambdaFVMomentDrift Λ (p t) n) (Set.Ici 0) t)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    p t n = lambdaFVMoment Λ t.toNNReal x n := by
  apply lambdaFVMomentDrift_unique Λ (q := fun s => lambdaFVMoment Λ s.toNNReal x)
  · funext k
    simp [h0, lambdaFVMoment_at_zero]
  · exact hp
  · exact fun u hu k => lambdaFVMoment_hasDerivWithinAt Λ x k hu
  · exact ht

noncomputable def lambdaFVCandidateMoment (K : ℝ≥0 → Kernel I I)
    (x : I) (t : ℝ) (n : ℕ) : ℝ :=
  ∫ y : I, (y : ℝ) ^ n ∂(K t.toNNReal x)

def LambdaFVPolynomialDynkin (Λ : Measure ℝ) (K : ℝ≥0 → Kernel I I) : Prop :=
  ∀ x : I, ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t →
    lambdaFVCandidateMoment K x t n = (x : ℝ) ^ n +
      ∫ u in 0..t, lambdaFVMomentDrift Λ (lambdaFVCandidateMoment K x u) n

theorem lambdaFVKernel_identification {Λ : Measure ℝ} (hΛ : Λ I ≠ ⊤)
    (K : ℝ≥0 → Kernel I I) [∀ h, IsMarkovKernel (K h)]
    (hCont : ∀ x n, Continuous (fun t => lambdaFVCandidateMoment K x t n))
    (hDynkin : LambdaFVPolynomialDynkin Λ K) :
    K = lambdaFVIntervalTransition hΛ := by
  have hp (x : I) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
      HasDerivWithinAt (fun u => lambdaFVCandidateMoment K x u n)
        (lambdaFVMomentDrift Λ (lambdaFVCandidateMoment K x t) n) (Set.Ici 0) t := by
    let G (u : ℝ) := lambdaFVMomentDrift Λ (lambdaFVCandidateMoment K x u) n
    have hG : Continuous G :=
      continuous_finsetSum _ fun k _ => continuous_const.mul
        ((hCont x (n - k + 1)).sub (hCont x n))
    have hd := (intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable 0 t)
      hG.aestronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt).const_add ((x : ℝ) ^ n)
    exact hd.hasDerivWithinAt.congr_of_mem (fun u hu => hDynkin x n u hu) ht
  have h0 (x : I) (n : ℕ) : lambdaFVCandidateMoment K x 0 n = (x : ℝ) ^ n := by
    simpa using hDynkin x n 0 le_rfl
  funext t
  ext x : 1
  have he := MeasurableEmbedding.subtype_coe (s := I) measurableSet_Icc
  apply he.map_injective
  apply Rhone.Analysis.HausdorffMoment.eq_of_moments_eq
  · rw [he.map_apply, show Subtype.val ⁻¹' Iᶜ = (∅ : Set I) by ext y; simp, measure_empty]
  · rw [he.map_apply, show Subtype.val ⁻¹' Iᶜ = (∅ : Set I) by ext y; simp, measure_empty]
  · intro n
    rw [he.integral_map, he.integral_map, integral_lambdaFVIntervalTransition_pow]
    have h := lambdaFVMoment_identification Λ (x : ℝ) (lambdaFVCandidateMoment K x)
      (h0 x) (hp x) n t t.coe_nonneg
    simpa [lambdaFVCandidateMoment] using h

theorem lambdaFVCoordinateLaw_identification {Λ : Measure ℝ} (hΛ : Λ I ≠ ⊤)
    (K : ℝ≥0 → Kernel I I) [∀ h, IsMarkovKernel (K h)]
    (hCont : ∀ x n, Continuous (fun t => lambdaFVCandidateMoment K x t n))
    (hDynkin : LambdaFVPolynomialDynkin Λ K)
    (x : I) {L : Measure (ℝ≥0 → I)}
    (hL : IsProjectiveLimit (α := fun _ : ℝ≥0 => I) L (kernelFiniteTimeLaw K x)) :
    L = lambdaFVCoordinateLaw hΛ x := by
  rw [lambdaFVKernel_identification hΛ K hCont hDynkin] at hL
  let _ (J : Finset ℝ≥0) :
      IsFiniteMeasure (kernelFiniteTimeLaw (lambdaFVIntervalTransition hΛ) x J) :=
    let _ := isProbabilityMeasure_kernelFiniteTimeLaw (lambdaFVIntervalTransition hΛ) x J
    inferInstance
  exact hL.unique (lambdaFVCoordinateLaw_projective hΛ x)

/-- Source: bertoin_le_gall2003, §5.1–§5.3, pp. 278–283. -/
theorem lambdaFVCoordinateLaw_identification_of_feller {Λ : Measure ℝ} (hΛ : Λ I ≠ ⊤)
    (K : ℝ≥0 → Kernel I I) [∀ h, IsMarkovKernel (K h)]
    (hFeller : ∀ x : I, @Continuous ℝ≥0 (ProbabilityMeasure I) _ _
      (fun t => ⟨K t x, inferInstance⟩))
    (hDynkin : LambdaFVPolynomialDynkin Λ K)
    (x : I) {L : Measure (ℝ≥0 → I)}
    (hL : IsProjectiveLimit (α := fun _ : ℝ≥0 => I) L (kernelFiniteTimeLaw K x)) :
    L = lambdaFVCoordinateLaw hΛ x := by
  refine lambdaFVCoordinateLaw_identification hΛ K (fun y n => ?_) hDynkin x hL
  let g : C(I, ℝ) := ⟨fun z => (z : ℝ) ^ n, continuous_subtype_val.pow n⟩
  exact ((ProbabilityMeasure.continuous_integral_continuousMap g).comp
    (hFeller y)).comp continuous_real_toNNReal

end Rhone.Coalescent
