/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.FiniteHistory.Basic
public import Rhone.Probability.Fisher.DeterministicGap
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Nat.Factorial.Basic

/-! # Score martingale, observable Fisher loss, and finite spine many-to-few identities -/

@[expose] public section

namespace Rhone.Statistics.FiniteHistory

open Finset Rhone.Probability.FiniteDivergence Rhone.Probability.Fisher
open Rhone.Probability.Fisher.DeterministicGap
open scoped BigOperators

noncomputable def centeredScore {C : Type*} [Fintype C]
    (q : FiniteLaw C) (ℓ : C → ℝ) (c : C) : ℝ :=
  ℓ c - ∑ c' : C, q.mass c' * ℓ c'

noncomputable def newbornScoreVar {C : Type*} [Fintype C]
    (q : FiniteLaw C) (ℓ : C → ℝ) : ℝ :=
  ∑ c : C, q.mass c * (centeredScore q ℓ c) ^ 2

theorem centeredScore_mean_zero {C : Type*} [Fintype C]
    (q : FiniteLaw C) (ℓ : C → ℝ) :
    ∑ c : C, q.mass c * centeredScore q ℓ c = 0 := by
  unfold centeredScore
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, q.total, one_mul, sub_self]

def StepKernel.IsSmoothPosAt {H : Type} [Fintype H] [DecidableEq H]
    (step : StepKernel ℝ H) (θ : ℝ) : Prop :=
  ∀ (h : H) (i : Fin (step.census h)) (c : step.Rec),
    0 < step.weight θ h i c ∧ DifferentiableAt ℝ (fun u => step.weight u h i c) θ

def IsSmoothPosAt (θ : ℝ) : ∀ {T : ℕ}, FiniteHistoryModel ℝ T → Prop
  | 0, _ => True
  | _ + 1, ⟨prev, step⟩ => IsSmoothPosAt θ prev ∧ step.IsSmoothPosAt θ

noncomputable def StepKernel.tiltedMarginal {H : Type} [Fintype H] [DecidableEq H]
    (step : StepKernel ℝ H) (θ : ℝ) (h : H) (i : Fin (step.census h)) : FiniteLaw step.Rec :=
  tiltedMarginalLaw (step.neutralNewborn h) (step.weight θ h)
    (step.weight_nonneg θ h) (step.normalizer_pos θ h) i

noncomputable def StepKernel.newbornScore {H : Type} [Fintype H] [DecidableEq H]
    (step : StepKernel ℝ H) (θ : ℝ) (h : H) (i : Fin (step.census h)) (c : step.Rec) : ℝ :=
  deriv (fun u => Real.log (step.weight u h i c)) θ

noncomputable def StepKernel.stepScoreIncrement {H : Type} [Fintype H] [DecidableEq H]
    (step : StepKernel ℝ H) (θ : ℝ) (h : H) (g : Fin (step.census h) → step.Rec) : ℝ :=
  ∑ i : Fin (step.census h),
    centeredScore (step.tiltedMarginal θ h i) (step.newbornScore θ h i) (g i)

noncomputable def StepKernel.stepCondVar {H : Type} [Fintype H] [DecidableEq H]
    (step : StepKernel ℝ H) (θ : ℝ) (h : H) : ℝ :=
  ∑ i : Fin (step.census h),
    newbornScoreVar (step.tiltedMarginal θ h i) (step.newbornScore θ h i)

noncomputable def totalScore :
    ∀ {T : ℕ} (M : FiniteHistoryModel ℝ T), ℝ → Hist M → ℝ
  | 0, _, _, _ => 0
  | _ + 1, ⟨prev, step⟩, θ, ⟨h, g⟩ =>
    totalScore prev θ h + step.stepScoreIncrement θ h g

noncomputable def stepScoreAt :
    ∀ {T : ℕ} (M : FiniteHistoryModel ℝ T), Fin T → ℝ → Hist M → ℝ
  | 0, _, s, _, _ => Fin.elim0 s
  | _ + 1, ⟨prev, step⟩, s, θ, ⟨h, g⟩ =>
    Fin.lastCases (step.stepScoreIncrement θ h g) (fun s' => stepScoreAt prev s' θ h) s

noncomputable def stepCondVarAt :
    ∀ {T : ℕ} (M : FiniteHistoryModel ℝ T), Fin T → ℝ → Hist M → ℝ
  | 0, _, s, _, _ => Fin.elim0 s
  | _ + 1, ⟨prev, step⟩, s, θ, ⟨h, _⟩ =>
    Fin.lastCases (step.stepCondVar θ h) (fun s' => stepCondVarAt prev s' θ h) s

theorem totalScore_eq_sum_steps :
    ∀ {T : ℕ} (M : FiniteHistoryModel ℝ T) (θ : ℝ) (ω : Hist M),
      totalScore M θ ω = ∑ s : Fin T, stepScoreAt M s θ ω
  | 0, _, _, _ => by simp [totalScore]
  | T + 1, ⟨prev, step⟩, θ, ⟨h, g⟩ => by
    rw [Fin.sum_univ_castSucc]
    simp only [totalScore, stepScoreAt, Fin.lastCases_last, Fin.lastCases_castSucc]
    rw [totalScore_eq_sum_steps prev θ h]

private theorem hasDerivAt_log_finset_prod {ι : Type*} (s : Finset ι)
    (F : ι → ℝ → ℝ) (θ : ℝ)
    (hpos : ∀ i ∈ s, 0 < F i θ) (hd : ∀ i ∈ s, DifferentiableAt ℝ (F i) θ) :
    HasDerivAt (fun u => Real.log (∏ i ∈ s, F i u))
      (∑ i ∈ s, deriv (F i) θ / F i θ) θ := by
  classical
  have hprod : HasDerivAt (fun u => ∏ i ∈ s, F i u)
      (∑ i ∈ s, (∏ j ∈ s.erase i, F j θ) * deriv (F i) θ) θ := by
    have h0 := HasDerivAt.finsetProd (u := s) (f := F) (f' := fun i => deriv (F i) θ) (x := θ)
      (fun i hi => (hd i hi).hasDerivAt)
    have hfun : (∏ i ∈ s, F i) = fun u => ∏ i ∈ s, F i u := by
      funext u; exact Finset.prod_apply u s F
    rw [hfun] at h0
    simpa [mul_comm] using h0
  have hppos : 0 < ∏ i ∈ s, F i θ := Finset.prod_pos hpos
  convert hprod.log hppos.ne' using 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hfi : F i θ ≠ 0 := (hpos i hi).ne'
  have hsplit : ∏ j ∈ s, F j θ = F i θ * ∏ j ∈ s.erase i, F j θ :=
    (Finset.mul_prod_erase s (fun j => F j θ) hi).symm
  have herase : ∏ j ∈ s.erase i, F j θ ≠ 0 :=
    (Finset.prod_pos fun j hj => hpos j (Finset.mem_of_mem_erase hj)).ne'
  rw [hsplit]
  field_simp [hfi, herase]

theorem hasDerivAt_log_stepRatio {H : Type} [Fintype H] [DecidableEq H]
    (step : StepKernel ℝ H) (θ : ℝ) (hs : step.IsSmoothPosAt θ)
    (h : H) (g : Fin (step.census h) → step.Rec) :
    HasDerivAt (fun u => Real.log (step.stepRatio u h g))
      (step.stepScoreIncrement θ h g) θ := by
  have hW_pos : 0 < stepWeight (step.weight θ h) g :=
    stepWeight_pos _ (fun i c => (hs h i c).1) g
  have hZ_pos : 0 < stepNormalizer (step.k0 h) (step.weight θ h) := step.normalizer_pos θ h
  have hW_deriv : HasDerivAt (fun u => Real.log (stepWeight (step.weight u h) g))
      (∑ i : Fin (step.census h), step.newbornScore θ h i (g i)) θ := by
    have h0 := hasDerivAt_log_finset_prod Finset.univ
      (fun i u => step.weight u h i (g i)) θ
      (fun i _ => (hs h i (g i)).1) (fun i _ => (hs h i (g i)).2)
    have hsum : (∑ i : Fin (step.census h),
        deriv (fun u => step.weight u h i (g i)) θ / step.weight θ h i (g i)) =
        ∑ i : Fin (step.census h), step.newbornScore θ h i (g i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold StepKernel.newbornScore
      exact ((hs h i (g i)).2.hasDerivAt.log (hs h i (g i)).1.ne').deriv.symm
    rw [← hsum]
    exact h0
  have hZ_eq : ∀ u : ℝ, stepNormalizer (step.k0 h) (step.weight u h) =
      ∏ i : Fin (step.census h),
        ∑ c : step.Rec, step.weight u h i c * (step.neutralNewborn h i).mass c :=
    fun u => stepNormalizer_indep_eq_prod (step.neutralNewborn h) (step.weight u h)
  have hF_diff : ∀ i : Fin (step.census h),
      HasDerivAt (fun u => ∑ c : step.Rec, step.weight u h i c * (step.neutralNewborn h i).mass c)
        (∑ c : step.Rec, deriv (fun u => step.weight u h i c) θ * (step.neutralNewborn h i).mass c)
        θ := fun i =>
    HasDerivAt.fun_sum fun c _ => (hs h i c).2.hasDerivAt.mul_const _
  have hZ_deriv : HasDerivAt (fun u => Real.log (stepNormalizer (step.k0 h) (step.weight u h)))
      (∑ i : Fin (step.census h),
        ∑ c : step.Rec, (step.tiltedMarginal θ h i).mass c * step.newbornScore θ h i c) θ := by
    simp_rw [hZ_eq]
    have h0 := hasDerivAt_log_finset_prod Finset.univ
      (fun i u => ∑ c : step.Rec, step.weight u h i c * (step.neutralNewborn h i).mass c) θ
      (fun i _ => marginalNormalizer_pos (step.neutralNewborn h) (step.weight θ h)
        (step.weight_nonneg θ h) (step.normalizer_pos θ h) i)
      (fun i _ => (hF_diff i).differentiableAt)
    have hsum : (∑ i : Fin (step.census h),
        deriv (fun u => ∑ c : step.Rec, step.weight u h i c * (step.neutralNewborn h i).mass c) θ /
          ∑ c : step.Rec, step.weight θ h i c * (step.neutralNewborn h i).mass c) =
        ∑ i : Fin (step.census h),
          ∑ c : step.Rec, (step.tiltedMarginal θ h i).mass c * step.newbornScore θ h i c := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hF_diff i).deriv, Finset.sum_div]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hfpos : step.weight θ h i c ≠ 0 := (hs h i c).1.ne'
      have hns : step.newbornScore θ h i c =
          deriv (fun u => step.weight u h i c) θ / step.weight θ h i c :=
        ((hs h i c).2.hasDerivAt.log hfpos).deriv
      change _ = (step.weight θ h i c * (step.neutralNewborn h i).mass c /
          ∑ c' : step.Rec, step.weight θ h i c' * (step.neutralNewborn h i).mass c') *
          step.newbornScore θ h i c
      rw [hns]
      field_simp [hfpos]
    rw [← hsum]
    exact h0
  have hW_diff : DifferentiableAt ℝ (fun u => stepWeight (step.weight u h) g) θ := by
    have h0 := HasDerivAt.finsetProd (u := Finset.univ)
      (f := fun i u => step.weight u h i (g i))
      (f' := fun i => deriv (fun u => step.weight u h i (g i)) θ) (x := θ)
      (fun i _ => (hs h i (g i)).2.hasDerivAt)
    have hfun : (∏ i : Fin (step.census h), fun u => step.weight u h i (g i)) =
        fun u => stepWeight (step.weight u h) g := by
      funext u; exact Finset.prod_apply u Finset.univ _
    rw [hfun] at h0
    exact h0.differentiableAt
  have hW_raw : HasDerivAt (fun u => stepWeight (step.weight u h) g)
      (stepWeight (step.weight θ h) g *
        ∑ i : Fin (step.census h), step.newbornScore θ h i (g i)) θ := by
    have heq := (hW_diff.hasDerivAt.log hW_pos.ne').unique hW_deriv
    have hmul : deriv (fun u => stepWeight (step.weight u h) g) θ =
        stepWeight (step.weight θ h) g *
          ∑ i : Fin (step.census h), step.newbornScore θ h i (g i) :=
      ((div_eq_iff hW_pos.ne').mp heq).trans (mul_comm _ _)
    rw [← hmul]
    exact hW_diff.hasDerivAt
  have hZ_diff : DifferentiableAt ℝ (fun u => stepNormalizer (step.k0 h) (step.weight u h)) θ := by
    have h0 := HasDerivAt.finsetProd (u := Finset.univ) (fun i _ => hF_diff i)
    have hfun : (∏ i : Fin (step.census h),
        fun u => ∑ c : step.Rec, step.weight u h i c * (step.neutralNewborn h i).mass c) =
        fun u => stepNormalizer (step.k0 h) (step.weight u h) := by
      funext u; rw [hZ_eq u]; exact Finset.prod_apply u Finset.univ _
    rw [hfun] at h0
    exact h0.differentiableAt
  have hZ_raw : HasDerivAt (fun u => stepNormalizer (step.k0 h) (step.weight u h))
      (stepNormalizer (step.k0 h) (step.weight θ h) *
        ∑ i : Fin (step.census h),
          ∑ c : step.Rec, (step.tiltedMarginal θ h i).mass c * step.newbornScore θ h i c) θ := by
    have heq := (hZ_diff.hasDerivAt.log hZ_pos.ne').unique hZ_deriv
    have hmul : deriv (fun u => stepNormalizer (step.k0 h) (step.weight u h)) θ =
        stepNormalizer (step.k0 h) (step.weight θ h) *
          ∑ i : Fin (step.census h),
            ∑ c : step.Rec, (step.tiltedMarginal θ h i).mass c * step.newbornScore θ h i c :=
      ((div_eq_iff hZ_pos.ne').mp heq).trans (mul_comm _ _)
    rw [← hmul]
    exact hZ_diff.hasDerivAt
  have hratio_raw : HasDerivAt (fun u => step.stepRatio u h g)
      (step.stepRatio θ h g * step.stepScoreIncrement θ h g) θ := by
    unfold StepKernel.stepRatio StepKernel.stepScoreIncrement centeredScore
    convert hW_raw.fun_div hZ_raw hZ_pos.ne' using 1
    rw [Finset.sum_sub_distrib]
    field_simp [hZ_pos.ne']
  have hratio_pos : 0 < step.stepRatio θ h g := div_pos hW_pos hZ_pos
  convert hratio_raw.log hratio_pos.ne' using 1
  field_simp [hratio_pos.ne']

theorem likelihoodRatio_pos_of_smooth :
    ∀ {T : ℕ} (M : FiniteHistoryModel ℝ T) (θ : ℝ),
      IsSmoothPosAt θ M → ∀ ω : Hist M, 0 < likelihoodRatio M θ ω
  | 0, _, _, _, _ => zero_lt_one
  | _ + 1, ⟨prev, step⟩, θ, ⟨hprev, hstep⟩, ⟨h, g⟩ =>
    mul_pos (likelihoodRatio_pos_of_smooth prev θ hprev h)
      (div_pos (stepWeight_pos _ (fun i c => (hstep h i c).1) g) (step.normalizer_pos θ h))

theorem hasDerivAt_likelihoodRatio :
    ∀ {T : ℕ} (M : FiniteHistoryModel ℝ T) (θ : ℝ),
      IsSmoothPosAt θ M → ∀ ω : Hist M,
        HasDerivAt (fun u => likelihoodRatio M u ω)
          (likelihoodRatio M θ ω * totalScore M θ ω) θ
  | 0, _, θ, _, _ => by
    simpa [likelihoodRatio, totalScore] using hasDerivAt_const θ (1 : ℝ)
  | _ + 1, ⟨prev, step⟩, θ, ⟨hprev, hstep⟩, ⟨h, g⟩ => by
    have hih := hasDerivAt_likelihoodRatio prev θ hprev h
    have hlog := hasDerivAt_log_stepRatio step θ hstep h g
    have hrpos : 0 < step.stepRatio θ h g :=
      div_pos (stepWeight_pos _ (fun i c => (hstep h i c).1) g) (step.normalizer_pos θ h)
    have hW_diff : DifferentiableAt ℝ (fun u => stepWeight (step.weight u h) g) θ := by
      have h0 := HasDerivAt.finsetProd (u := Finset.univ)
        (f := fun i u => step.weight u h i (g i))
        (fun i _ => (hstep h i (g i)).2.hasDerivAt)
      have hfun : (∏ i : Fin (step.census h), fun u => step.weight u h i (g i)) =
          fun u => stepWeight (step.weight u h) g := by
        funext u; exact Finset.prod_apply u Finset.univ _
      rw [hfun] at h0
      exact h0.differentiableAt
    have hZ_diff : DifferentiableAt ℝ
        (fun u => stepNormalizer (step.k0 h) (step.weight u h)) θ := by
      have hF : ∀ i : Fin (step.census h),
          HasDerivAt (fun u => ∑ c : step.Rec,
              step.weight u h i c * (step.neutralNewborn h i).mass c)
            (∑ c : step.Rec,
              deriv (fun u => step.weight u h i c) θ * (step.neutralNewborn h i).mass c) θ :=
        fun i => HasDerivAt.fun_sum fun c _ => (hstep h i c).2.hasDerivAt.mul_const _
      have h0 := HasDerivAt.finsetProd (u := Finset.univ) (fun i _ => hF i)
      have hfun : (∏ i : Fin (step.census h),
          fun u => ∑ c : step.Rec, step.weight u h i c * (step.neutralNewborn h i).mass c) =
          fun u => stepNormalizer (step.k0 h) (step.weight u h) := by
        funext u
        unfold StepKernel.k0
        rw [stepNormalizer_indep_eq_prod]
        exact Finset.prod_apply u Finset.univ _
      rw [hfun] at h0
      exact h0.differentiableAt
    have hr_diff : DifferentiableAt ℝ (fun u => step.stepRatio u h g) θ :=
      hW_diff.div hZ_diff (step.normalizer_pos θ h).ne'
    have hr_deriv : HasDerivAt (fun u => step.stepRatio u h g)
        (step.stepRatio θ h g * step.stepScoreIncrement θ h g) θ := by
      have heq := (hr_diff.hasDerivAt.log hrpos.ne').unique hlog
      have hmul : deriv (fun u => step.stepRatio u h g) θ =
          step.stepRatio θ h g * step.stepScoreIncrement θ h g :=
        ((div_eq_iff hrpos.ne').mp heq).trans (mul_comm _ _)
      rw [← hmul]
      exact hr_diff.hasDerivAt
    have hmul := hih.fun_mul hr_deriv
    change HasDerivAt (fun u => likelihoodRatio prev u h * step.stepRatio u h g)
      ((likelihoodRatio prev θ h * step.stepRatio θ h g) *
        (totalScore prev θ h + step.stepScoreIncrement θ h g)) θ
    convert hmul using 1
    ring

theorem score_eq_centered_sum {T : ℕ} (M : FiniteHistoryModel ℝ T) (θ : ℝ)
    (hs : IsSmoothPosAt θ M) (ω : Hist M) :
    HasDerivAt (fun u => Real.log (likelihoodRatio M u ω)) (totalScore M θ ω) θ ∧
      deriv (fun u => Real.log (likelihoodRatio M u ω)) θ = totalScore M θ ω ∧
      totalScore M θ ω = ∑ s : Fin T, stepScoreAt M s θ ω := by
  have hpos := likelihoodRatio_pos_of_smooth M θ hs ω
  have hL := hasDerivAt_likelihoodRatio M θ hs ω
  have hlog : HasDerivAt (fun u => Real.log (likelihoodRatio M u ω)) (totalScore M θ ω) θ := by
    convert hL.log hpos.ne' using 1
    field_simp [hpos.ne']
  exact ⟨hlog, hlog.deriv, totalScore_eq_sum_steps M θ ω⟩

theorem hasDerivAt_pathLawθ_mass {T : ℕ} (M : FiniteHistoryModel ℝ T) (θ : ℝ)
    (hs : IsSmoothPosAt θ M) (ω : Hist M) :
    HasDerivAt (fun u => (pathLawθ M u).mass ω)
      ((pathLawθ M θ).mass ω * totalScore M θ ω) θ := by
  have hfun : (fun u => (pathLawθ M u).mass ω) =
      (fun u => likelihoodRatio M u ω * (pathLaw0 M).mass ω) := by
    funext u; exact likelihoodRatio_density M u ω
  rw [hfun]
  convert (hasDerivAt_likelihoodRatio M θ hs ω).mul_const ((pathLaw0 M).mass ω) using 1
  rw [likelihoodRatio_density M θ ω]
  ring

theorem indepGenLaw_coord_expectation {n : ℕ} {C : Type*} [Fintype C]
    (q : Fin n → FiniteLaw C) (i : Fin n) (φ : C → ℝ) :
    ∑ g : Fin n → C, (indepGenLaw q).mass g * φ (g i) =
      ∑ c : C, (q i).mass c * φ c := by
  classical
  have hrew : ∀ g : Fin n → C,
      (indepGenLaw q).mass g * φ (g i) =
        ∏ r : Fin n, ((q r).mass (g r) * (if r = i then φ (g r) else 1)) := by
    intro g
    rw [Finset.prod_mul_distrib]
    have h1 : (∏ r : Fin n, if r = i then φ (g r) else 1) = φ (g i) := by
      rw [Finset.prod_ite_eq' Finset.univ i]
      simp
    rw [h1]
    rfl
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun (r : Fin n) (c : C) =>
    (q r).mass c * (if r = i then φ c else 1))]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have hrest : (∏ r ∈ Finset.univ.erase i,
      ∑ c : C, (q r).mass c * (if r = i then φ c else 1)) = 1 := by
    refine Finset.prod_eq_one fun r hr => ?_
    have hne : r ≠ i := (Finset.mem_erase.mp hr).1
    simp only [hne, ↓reduceIte, mul_one]
    exact (q r).total
  rw [hrest, mul_one]

theorem indepGenLaw_two_coord_expectation {n : ℕ} {C : Type*} [Fintype C]
    (q : Fin n → FiniteLaw C) {i i' : Fin n} (hne : i ≠ i') (φ ψ : C → ℝ) :
    ∑ g : Fin n → C, (indepGenLaw q).mass g * (φ (g i) * ψ (g i')) =
      (∑ c : C, (q i).mass c * φ c) * (∑ c : C, (q i').mass c * ψ c) := by
  classical
  have hrew : ∀ g : Fin n → C,
      (indepGenLaw q).mass g * (φ (g i) * ψ (g i')) =
        ∏ r : Fin n,
          ((q r).mass (g r) * (if r = i then φ (g r) else 1) *
            (if r = i' then ψ (g r) else 1)) := by
    intro g
    simp only [Finset.prod_mul_distrib]
    have h1 : (∏ r : Fin n, if r = i then φ (g r) else 1) = φ (g i) := by
      rw [Finset.prod_ite_eq' Finset.univ i]; simp
    have h2 : (∏ r : Fin n, if r = i' then ψ (g r) else 1) = ψ (g i') := by
      rw [Finset.prod_ite_eq' Finset.univ i']; simp
    rw [h1, h2]
    change (indepGenLaw q).mass g * (φ (g i) * ψ (g i')) =
      (indepGenLaw q).mass g * φ (g i) * ψ (g i')
    ring
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun (r : Fin n) (c : C) =>
    (q r).mass c * (if r = i then φ c else 1) * (if r = i' then ψ c else 1))]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) _
    (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i'⟩)]
  simp only [↓reduceIte, hne, hne.symm, mul_one]
  have hrest : (∏ r ∈ (Finset.univ.erase i).erase i',
      ∑ c : C, (q r).mass c * (if r = i then φ c else 1) *
        (if r = i' then ψ c else 1)) = 1 := by
    refine Finset.prod_eq_one fun r hr => ?_
    have hr1 : r ≠ i' := (Finset.mem_erase.mp hr).1
    have hr2 : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    simp only [hr1, hr2, ↓reduceIte, mul_one]
    exact (q r).total
  rw [hrest, mul_one]

theorem stepScoreIncrement_condMean_zero {H : Type} [Fintype H] [DecidableEq H]
    (step : StepKernel ℝ H) (θ : ℝ) (h : H) :
    ∑ g : Fin (step.census h) → step.Rec,
      (step.kθ θ h).mass g * step.stepScoreIncrement θ h g = 0 := by
  have hk : step.kθ θ h = indepGenLaw (step.tiltedMarginal θ h) :=
    tiltedKernel_indep_eq_indep (step.neutralNewborn h) (step.weight θ h)
      (step.weight_nonneg θ h) (step.normalizer_pos θ h)
  rw [hk]
  unfold StepKernel.stepScoreIncrement
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [indepGenLaw_coord_expectation]
  exact centeredScore_mean_zero _ _

theorem score_martingale_mean_zero {T : ℕ}
    (prev : FiniteHistoryModel ℝ T) (step : StepKernel ℝ (Hist prev))
    (θ : ℝ) (φ : Hist prev → ℝ) :
    (∑ ω : Hist (prev.snoc step), (pathLawθ (prev.snoc step) θ).mass ω *
        (φ ω.1 * totalScore (prev.snoc step) θ ω) =
      ∑ h : Hist prev, (pathLawθ prev θ).mass h * (φ h * totalScore prev θ h)) ∧
    (∑ ω : Hist (prev.snoc step), (pathLawθ (prev.snoc step) θ).mass ω *
        totalScore (prev.snoc step) θ ω = 0) := by
  have hmart : ∀ (ψ : Hist prev → ℝ),
      ∑ ω : Hist (prev.snoc step), (pathLawθ (prev.snoc step) θ).mass ω *
          (ψ ω.1 * totalScore (prev.snoc step) θ ω) =
        ∑ h : Hist prev, (pathLawθ prev θ).mass h * (ψ h * totalScore prev θ h) := by
    intro ψ
    change ∑ ω : Σ h : Hist prev, Fin (step.census h) → step.Rec,
        ((pathLawθ prev θ).mass ω.1 * (step.kθ θ ω.1).mass ω.2) *
          (ψ ω.1 * (totalScore prev θ ω.1 + step.stepScoreIncrement θ ω.1 ω.2)) = _
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hsplit : ∀ g : Fin (step.census h) → step.Rec,
        ((pathLawθ prev θ).mass h * (step.kθ θ h).mass g) *
          (ψ h * (totalScore prev θ h + step.stepScoreIncrement θ h g)) =
        ((pathLawθ prev θ).mass h * (ψ h * totalScore prev θ h)) * (step.kθ θ h).mass g +
        ((pathLawθ prev θ).mass h * ψ h) *
          ((step.kθ θ h).mass g * step.stepScoreIncrement θ h g) := fun g => by ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      (step.kθ θ h).total, stepScoreIncrement_condMean_zero, mul_one, mul_zero, add_zero]
  have hmean : ∀ {n : ℕ} (M : FiniteHistoryModel ℝ n),
      ∑ ω : Hist M, (pathLawθ M θ).mass ω * totalScore M θ ω = 0 := by
    intro n M
    induction n with
    | zero => simp [totalScore]
    | succ k ih =>
      rcases M with ⟨p, st⟩
      change ∑ ω : Σ h : Hist p, Fin (st.census h) → st.Rec,
          ((pathLawθ p θ).mass ω.1 * (st.kθ θ ω.1).mass ω.2) *
            (totalScore p θ ω.1 + st.stepScoreIncrement θ ω.1 ω.2) = 0
      rw [Fintype.sum_sigma]
      have hterm : ∀ h : Hist p,
          (∑ g : Fin (st.census h) → st.Rec,
            ((pathLawθ p θ).mass h * (st.kθ θ h).mass g) *
              (totalScore p θ h + st.stepScoreIncrement θ h g)) =
          (pathLawθ p θ).mass h * totalScore p θ h := fun h => by
        have hsp : ∀ g, ((pathLawθ p θ).mass h * (st.kθ θ h).mass g) *
            (totalScore p θ h + st.stepScoreIncrement θ h g) =
            ((pathLawθ p θ).mass h * totalScore p θ h) * (st.kθ θ h).mass g +
            (pathLawθ p θ).mass h * ((st.kθ θ h).mass g * st.stepScoreIncrement θ h g) :=
          fun g => by ring
        simp_rw [hsp]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          (st.kθ θ h).total, stepScoreIncrement_condMean_zero, mul_one, mul_zero, add_zero]
      simp_rw [hterm]
      exact ih p
  exact ⟨hmart φ, hmean (prev.snoc step)⟩

theorem newborn_scores_orthogonal {H : Type} [Fintype H] [DecidableEq H]
    (step : StepKernel ℝ H) (θ : ℝ) (h : H)
    {i i' : Fin (step.census h)} (hne : i ≠ i') :
    ∑ g : Fin (step.census h) → step.Rec,
      (step.kθ θ h).mass g *
        (centeredScore (step.tiltedMarginal θ h i) (step.newbornScore θ h i) (g i) *
          centeredScore (step.tiltedMarginal θ h i') (step.newbornScore θ h i') (g i')) = 0 := by
  have hk : step.kθ θ h = indepGenLaw (step.tiltedMarginal θ h) :=
    tiltedKernel_indep_eq_indep (step.neutralNewborn h) (step.weight θ h)
      (step.weight_nonneg θ h) (step.normalizer_pos θ h)
  rw [hk, indepGenLaw_two_coord_expectation _ hne, centeredScore_mean_zero, zero_mul]

theorem stepScoreIncrement_sq_eq_condVar {H : Type} [Fintype H] [DecidableEq H]
    (step : StepKernel ℝ H) (θ : ℝ) (h : H) :
    ∑ g : Fin (step.census h) → step.Rec,
      (step.kθ θ h).mass g * (step.stepScoreIncrement θ h g) ^ 2 =
      step.stepCondVar θ h := by
  have hk : step.kθ θ h = indepGenLaw (step.tiltedMarginal θ h) :=
    tiltedKernel_indep_eq_indep (step.neutralNewborn h) (step.weight θ h)
      (step.weight_nonneg θ h) (step.normalizer_pos θ h)
  have hsq : ∀ g : Fin (step.census h) → step.Rec,
      (step.kθ θ h).mass g * (step.stepScoreIncrement θ h g) ^ 2 =
        ∑ i : Fin (step.census h), ∑ i' : Fin (step.census h),
          (step.kθ θ h).mass g *
            (centeredScore (step.tiltedMarginal θ h i) (step.newbornScore θ h i) (g i) *
              centeredScore (step.tiltedMarginal θ h i') (step.newbornScore θ h i') (g i')) := by
    intro g
    unfold StepKernel.stepScoreIncrement
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  unfold StepKernel.stepCondVar
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single i]
  · rw [hk]
    have hsqi : ∀ g : Fin (step.census h) → step.Rec,
        (indepGenLaw (step.tiltedMarginal θ h)).mass g *
          (centeredScore (step.tiltedMarginal θ h i) (step.newbornScore θ h i) (g i) *
            centeredScore (step.tiltedMarginal θ h i) (step.newbornScore θ h i) (g i)) =
        (indepGenLaw (step.tiltedMarginal θ h)).mass g *
          (centeredScore (step.tiltedMarginal θ h i) (step.newbornScore θ h i) (g i)) ^ 2 :=
      fun g => by ring
    simp_rw [hsqi]
    unfold newbornScoreVar
    exact indepGenLaw_coord_expectation (step.tiltedMarginal θ h) i
      (fun c => (centeredScore (step.tiltedMarginal θ h i) (step.newbornScore θ h i) c) ^ 2)
  · intro i' _ hne
    exact newborn_scores_orthogonal step θ h (Ne.symm hne)
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem score_increments_orthogonal :
    ∀ {T : ℕ} (M : FiniteHistoryModel ℝ T) (θ : ℝ) {s r : Fin T}, s < r →
      ∑ ω : Hist M, (pathLawθ M θ).mass ω *
        (stepScoreAt M s θ ω * stepScoreAt M r θ ω) = 0
  | 0, _, _, s, _, _ => Fin.elim0 s
  | T + 1, ⟨prev, step⟩, θ, s, r, hsr => by
    let M' : FiniteHistoryModel ℝ (T + 1) := ⟨prev, step⟩
    revert hsr
    refine Fin.lastCases ?_ ?_ r
    · intro hsr
      have hs_ne : s ≠ Fin.last T := ne_of_lt hsr
      obtain ⟨s', rfl⟩ := Fin.exists_castSucc_eq.mpr hs_ne
      have hrew : ∀ ω : Σ h : Hist prev, Fin (step.census h) → step.Rec,
          stepScoreAt M' s'.castSucc θ ω * stepScoreAt M' (Fin.last T) θ ω =
          stepScoreAt prev s' θ ω.1 * step.stepScoreIncrement θ ω.1 ω.2 := fun ⟨_, _⟩ => by
        simp [M', stepScoreAt]
      change ∑ ω : Σ h : Hist prev, Fin (step.census h) → step.Rec,
          ((pathLawθ prev θ).mass ω.1 * (step.kθ θ ω.1).mass ω.2) *
            (stepScoreAt M' s'.castSucc θ ω * stepScoreAt M' (Fin.last T) θ ω) = 0
      simp_rw [hrew]
      rw [Fintype.sum_sigma]
      refine Finset.sum_eq_zero fun h _ => ?_
      have hfac : ∀ g, ((pathLawθ prev θ).mass h * (step.kθ θ h).mass g) *
          (stepScoreAt prev s' θ h * step.stepScoreIncrement θ h g) =
          ((pathLawθ prev θ).mass h * stepScoreAt prev s' θ h) *
            ((step.kθ θ h).mass g * step.stepScoreIncrement θ h g) := fun g => by ring
      simp_rw [hfac, ← Finset.mul_sum]
      rw [stepScoreIncrement_condMean_zero, mul_zero]
    · intro r' hsr
      have hs_lt : s.val < r'.val := hsr
      have hs_ne : s ≠ Fin.last T := by
        intro h; rw [h] at hs_lt; exact absurd hs_lt (not_lt.mpr (Nat.le_of_lt r'.isLt))
      obtain ⟨s', rfl⟩ := Fin.exists_castSucc_eq.mpr hs_ne
      have hrew : ∀ ω : Σ h : Hist prev, Fin (step.census h) → step.Rec,
          stepScoreAt M' s'.castSucc θ ω * stepScoreAt M' r'.castSucc θ ω =
          stepScoreAt prev s' θ ω.1 * stepScoreAt prev r' θ ω.1 := fun ⟨_, _⟩ => by
        simp [M', stepScoreAt]
      change ∑ ω : Σ h : Hist prev, Fin (step.census h) → step.Rec,
          ((pathLawθ prev θ).mass ω.1 * (step.kθ θ ω.1).mass ω.2) *
            (stepScoreAt M' s'.castSucc θ ω * stepScoreAt M' r'.castSucc θ ω) = 0
      simp_rw [hrew]
      rw [Fintype.sum_sigma]
      have hinner : ∀ h : Hist prev,
          (∑ g : Fin (step.census h) → step.Rec,
            ((pathLawθ prev θ).mass h * (step.kθ θ h).mass g) *
              (stepScoreAt prev s' θ h * stepScoreAt prev r' θ h)) =
          (pathLawθ prev θ).mass h * (stepScoreAt prev s' θ h * stepScoreAt prev r' θ h) :=
        fun h => by
          have hfac : ∀ g, ((pathLawθ prev θ).mass h * (step.kθ θ h).mass g) *
              (stepScoreAt prev s' θ h * stepScoreAt prev r' θ h) =
              ((pathLawθ prev θ).mass h *
                (stepScoreAt prev s' θ h * stepScoreAt prev r' θ h)) * (step.kθ θ h).mass g :=
            fun g => by ring
          simp_rw [hfac, ← Finset.mul_sum, (step.kθ θ h).total, mul_one]
      simp_rw [hinner]
      exact score_increments_orthogonal prev θ hs_lt

theorem totalScore_sq_eq_sum_condVar :
    ∀ {T : ℕ} (M : FiniteHistoryModel ℝ T) (θ : ℝ),
      ∑ ω : Hist M, (pathLawθ M θ).mass ω * (totalScore M θ ω) ^ 2 =
        ∑ s : Fin T, ∑ ω : Hist M, (pathLawθ M θ).mass ω * stepCondVarAt M s θ ω
  | 0, _, _ => by simp [totalScore]
  | T + 1, ⟨prev, step⟩, θ => by
    rw [Fin.sum_univ_castSucc]
    have hstep_sum :
        (∑ ω : Σ h : Hist prev, Fin (step.census h) → step.Rec,
          ((pathLawθ prev θ).mass ω.1 * (step.kθ θ ω.1).mass ω.2) *
            (totalScore prev θ ω.1 + step.stepScoreIncrement θ ω.1 ω.2) ^ 2) =
        (∑ h : Hist prev, (pathLawθ prev θ).mass h * (totalScore prev θ h) ^ 2) +
        (∑ h : Hist prev, (pathLawθ prev θ).mass h * step.stepCondVar θ h) := by
      rw [Fintype.sum_sigma, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      have hexp : ∀ g : Fin (step.census h) → step.Rec,
          ((pathLawθ prev θ).mass h * (step.kθ θ h).mass g) *
            (totalScore prev θ h + step.stepScoreIncrement θ h g) ^ 2 =
          ((pathLawθ prev θ).mass h * (totalScore prev θ h) ^ 2) * (step.kθ θ h).mass g +
          (2 * (pathLawθ prev θ).mass h * totalScore prev θ h) *
            ((step.kθ θ h).mass g * step.stepScoreIncrement θ h g) +
          (pathLawθ prev θ).mass h *
            ((step.kθ θ h).mass g * (step.stepScoreIncrement θ h g) ^ 2) := fun g => by ring
      simp_rw [hexp]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, (step.kθ θ h).total, stepScoreIncrement_condMean_zero,
        stepScoreIncrement_sq_eq_condVar]
      ring
    have hrhs_prev : ∀ s : Fin T,
        (∑ ω : Σ h : Hist prev, Fin (step.census h) → step.Rec,
          ((pathLawθ prev θ).mass ω.1 * (step.kθ θ ω.1).mass ω.2) *
            stepCondVarAt prev s θ ω.1) =
        ∑ h : Hist prev, (pathLawθ prev θ).mass h * stepCondVarAt prev s θ h := fun s => by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun h _ => ?_
      have hfac : ∀ g, ((pathLawθ prev θ).mass h * (step.kθ θ h).mass g) *
          stepCondVarAt prev s θ h =
          ((pathLawθ prev θ).mass h * stepCondVarAt prev s θ h) * (step.kθ θ h).mass g :=
        fun g => by ring
      simp_rw [hfac, ← Finset.mul_sum, (step.kθ θ h).total, mul_one]
    have hrhs_last :
        (∑ ω : Σ h : Hist prev, Fin (step.census h) → step.Rec,
          ((pathLawθ prev θ).mass ω.1 * (step.kθ θ ω.1).mass ω.2) * step.stepCondVar θ ω.1) =
        ∑ h : Hist prev, (pathLawθ prev θ).mass h * step.stepCondVar θ h := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun h _ => ?_
      have hfac : ∀ g, ((pathLawθ prev θ).mass h * (step.kθ θ h).mass g) * step.stepCondVar θ h =
          ((pathLawθ prev θ).mass h * step.stepCondVar θ h) * (step.kθ θ h).mass g :=
        fun g => by ring
      simp_rw [hfac, ← Finset.mul_sum, (step.kθ θ h).total, mul_one]
    let M' : FiniteHistoryModel ℝ (T + 1) := ⟨prev, step⟩
    have hrew_cv_prev : ∀ (s : Fin T) (ω : Σ h : Hist prev, Fin (step.census h) → step.Rec),
        stepCondVarAt M' s.castSucc θ ω = stepCondVarAt prev s θ ω.1 :=
      fun s ⟨_, _⟩ => by simp [M', stepCondVarAt]
    have hrew_cv_last : ∀ ω : Σ h : Hist prev, Fin (step.census h) → step.Rec,
        stepCondVarAt M' (Fin.last T) θ ω = step.stepCondVar θ ω.1 :=
      fun ⟨_, _⟩ => by simp [M', stepCondVarAt]
    change (∑ ω : Σ h : Hist prev, Fin (step.census h) → step.Rec,
        ((pathLawθ prev θ).mass ω.1 * (step.kθ θ ω.1).mass ω.2) *
          (totalScore prev θ ω.1 + step.stepScoreIncrement θ ω.1 ω.2) ^ 2) =
      (∑ s : Fin T, ∑ ω : Σ h : Hist prev, Fin (step.census h) → step.Rec,
        ((pathLawθ prev θ).mass ω.1 * (step.kθ θ ω.1).mass ω.2) *
          stepCondVarAt M' s.castSucc θ ω) +
      (∑ ω : Σ h : Hist prev, Fin (step.census h) → step.Rec,
        ((pathLawθ prev θ).mass ω.1 * (step.kθ θ ω.1).mass ω.2) *
          stepCondVarAt M' (Fin.last T) θ ω)
    simp_rw [hrew_cv_prev, hrew_cv_last]
    rw [hstep_sum, hrhs_last]
    simp_rw [hrhs_prev]
    rw [totalScore_sq_eq_sum_condVar prev θ]

theorem fisher_info_additive_over_generations_and_newborns {T : ℕ}
    (M : FiniteHistoryModel ℝ T) (θ : ℝ) (hs : IsSmoothPosAt θ M) :
    fisherScore (fun u ω => (pathLawθ M u).mass ω) θ =
      ∑ ω : Hist M, (pathLawθ M θ).mass ω * (totalScore M θ ω) ^ 2 ∧
    ∑ ω : Hist M, (pathLawθ M θ).mass ω * (totalScore M θ ω) ^ 2 =
      ∑ s : Fin T, ∑ ω : Hist M, (pathLawθ M θ).mass ω * stepCondVarAt M s θ ω := by
  refine ⟨?_, totalScore_sq_eq_sum_condVar M θ⟩
  unfold fisherScore
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [(hasDerivAt_pathLawθ_mass M θ hs ω).deriv]
  by_cases hp : (pathLawθ M θ).mass ω = 0
  · simp [hp]
  · field_simp [hp]

theorem bartlett_information_identity {Ω : Type*} [Fintype Ω]
    (p : ℝ → FiniteLaw Ω) (θ : ℝ)
    (hpos : ∀ u ω, 0 < (p u).mass ω)
    (hp1 : ∀ ω, Differentiable ℝ (fun u => (p u).mass ω))
    (hp2 : ∀ ω, DifferentiableAt ℝ (fun s => deriv (fun u => (p u).mass ω) s) θ) :
    ∑ ω : Ω, (p θ).mass ω *
        deriv (fun s => deriv (fun u => Real.log ((p u).mass ω)) s) θ =
      - ∑ ω : Ω, (p θ).mass ω * (deriv (fun u => Real.log ((p u).mass ω)) θ) ^ 2 := by
  have hlog_eq : ∀ ω : Ω,
      (fun s => deriv (fun u => Real.log ((p u).mass ω)) s) =
        (fun s => deriv (fun u => (p u).mass ω) s / (p s).mass ω) := by
    intro ω
    funext s
    exact ((hp1 ω s).hasDerivAt.log (hpos s ω).ne').deriv
  have hterm : ∀ ω : Ω,
      (p θ).mass ω * deriv (fun s => deriv (fun u => Real.log ((p u).mass ω)) s) θ =
        deriv (fun s => deriv (fun u => (p u).mass ω) s) θ -
          (p θ).mass ω * (deriv (fun u => Real.log ((p u).mass ω)) θ) ^ 2 := by
    intro ω
    have hlogθ : deriv (fun u => Real.log ((p u).mass ω)) θ =
        deriv (fun u => (p u).mass ω) θ / (p θ).mass ω := congrFun (hlog_eq ω) θ
    rw [hlog_eq ω, hlogθ]
    have hq := (hp2 ω).hasDerivAt.fun_div (hp1 ω θ).hasDerivAt (hpos θ ω).ne'
    rw [hq.deriv]
    have hpne : (p θ).mass ω ≠ 0 := (hpos θ ω).ne'
    field_simp [hpne]
  have hsum_d1 : (fun s => ∑ ω : Ω, deriv (fun u => (p u).mass ω) s) = fun _ => 0 := by
    funext s
    have h1 : HasDerivAt (fun u => ∑ ω : Ω, (p u).mass ω)
        (∑ ω : Ω, deriv (fun u => (p u).mass ω) s) s :=
      HasDerivAt.fun_sum fun ω _ => (hp1 ω s).hasDerivAt
    have hconst : (fun u => ∑ ω : Ω, (p u).mass ω) = fun _ => 1 := funext fun u => (p u).total
    rw [hconst] at h1
    exact h1.unique (hasDerivAt_const s (1 : ℝ))
  have hsum_d2 : ∑ ω : Ω, deriv (fun s => deriv (fun u => (p u).mass ω) s) θ = 0 := by
    have h2 : HasDerivAt (fun s => ∑ ω : Ω, deriv (fun u => (p u).mass ω) s)
        (∑ ω : Ω, deriv (fun s => deriv (fun u => (p u).mass ω) s) θ) θ :=
      HasDerivAt.fun_sum fun ω _ => (hp2 ω).hasDerivAt
    rw [hsum_d1] at h2
    exact h2.unique (hasDerivAt_const θ (0 : ℝ))
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, hsum_d2, zero_sub]

noncomputable def condScoreVarLoss {Ω D : Type*} [Fintype Ω] [Fintype D]
    (p : ℝ → FiniteLaw Ω) (K : Ω → FiniteLaw D) (θ : ℝ) : ℝ :=
  ∑ ω : Ω, ∑ d : D, (p θ).mass ω * (K ω).mass d *
    (parameterScore p θ ω - channelScore (p θ) K (parameterScore p θ) d) ^ 2

theorem hasDerivAt_log_mixture_mass {Ω D : Type*} [Fintype Ω] [Fintype D]
    (p : ℝ → FiniteLaw Ω) (K : Ω → FiniteLaw D) (θ : ℝ)
    (hd : ∀ ω, DifferentiableAt ℝ (fun u => (p u).mass ω) θ)
    (d : D) (hdpos : 0 < (mixture (p θ) K).mass d) :
    HasDerivAt (fun u => Real.log ((mixture (p u) K).mass d))
      (channelScore (p θ) K (parameterScore p θ) d) θ := by
  have hout : HasDerivAt (fun u => (mixture (p u) K).mass d)
      (∑ ω : Ω, deriv (fun u => (p u).mass ω) θ * (K ω).mass d) θ := by
    change HasDerivAt (fun u => ∑ ω : Ω, (p u).mass ω * (K ω).mass d) _ θ
    exact HasDerivAt.fun_sum fun ω _ => (hd ω).hasDerivAt.mul_const ((K ω).mass d)
  have hrow : ∀ ω : Ω, (p θ).mass ω * parameterScore p θ ω =
      deriv (fun u => (p u).mass ω) θ := by
    intro ω
    by_cases h0 : (p θ).mass ω = 0
    · have hmin : IsLocalMin (fun u => (p u).mass ω) θ :=
        Filter.Eventually.of_forall fun u => by simpa [h0] using (p u).nonneg ω
      simp [parameterScore, h0, hmin.deriv_eq_zero]
    · unfold parameterScore
      field_simp [h0]
  convert hout.log hdpos.ne' using 1
  unfold channelScore
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← hrow ω]
  ring

theorem observable_louis_pythagorean {Ω D : Type*} [Fintype Ω] [Fintype D]
    (p : ℝ → FiniteLaw Ω) (K : Ω → FiniteLaw D) (θ : ℝ)
    (hd : ∀ ω, DifferentiableAt ℝ (fun u => (p u).mass ω) θ) :
    fisherScore (fun u ω => (p u).mass ω) θ =
      fisherScore (fun u d => (mixture (p u) K).mass d) θ + condScoreVarLoss p K θ := by
  have hm : ∀ d : D,
      (∑ ω : Ω, (p θ).mass ω * (K ω).mass d * parameterScore p θ ω) =
        (mixture (p θ) K).mass d * channelScore (p θ) K (parameterScore p θ) d := by
    intro d
    unfold channelScore
    by_cases hd0 : (mixture (p θ) K).mass d = 0
    · have hzero : ∀ ω : Ω, (p θ).mass ω * (K ω).mass d = 0 := fun ω => by
        have hle : (p θ).mass ω * (K ω).mass d ≤ (mixture (p θ) K).mass d :=
          Finset.single_le_sum (f := fun z => (p θ).mass z * (K z).mass d)
            (fun z _ => mul_nonneg ((p θ).nonneg z) ((K z).nonneg d)) (Finset.mem_univ ω)
        exact le_antisymm (hd0 ▸ hle) (mul_nonneg ((p θ).nonneg ω) ((K ω).nonneg d))
      rw [hd0, zero_mul]
      exact Finset.sum_eq_zero fun ω _ => by rw [hzero ω, zero_mul]
    · field_simp [hd0]
  have hquad : ∀ d : D,
      (∑ ω : Ω, (p θ).mass ω * (K ω).mass d *
        (parameterScore p θ ω - channelScore (p θ) K (parameterScore p θ) d) ^ 2) =
      (∑ ω : Ω, (p θ).mass ω * (K ω).mass d * (parameterScore p θ ω) ^ 2) -
        (mixture (p θ) K).mass d * (channelScore (p θ) K (parameterScore p θ) d) ^ 2 := by
    intro d
    have he : ∀ ω : Ω,
        (p θ).mass ω * (K ω).mass d *
          (parameterScore p θ ω - channelScore (p θ) K (parameterScore p θ) d) ^ 2 =
        (p θ).mass ω * (K ω).mass d * (parameterScore p θ ω) ^ 2 -
          (2 * channelScore (p θ) K (parameterScore p θ) d) *
            ((p θ).mass ω * (K ω).mass d * parameterScore p θ ω) +
          (channelScore (p θ) K (parameterScore p θ) d) ^ 2 *
            ((p θ).mass ω * (K ω).mass d) := fun ω => by ring
    simp_rw [he]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hm d]
    change _ - 2 * channelScore (p θ) K (parameterScore p θ) d *
      ((mixture (p θ) K).mass d * channelScore (p θ) K (parameterScore p θ) d) +
      (channelScore (p θ) K (parameterScore p θ) d) ^ 2 * (mixture (p θ) K).mass d = _
    ring
  have hsum_quad : condScoreVarLoss p K θ =
      (∑ ω : Ω, (p θ).mass ω * (parameterScore p θ ω) ^ 2) -
        ∑ d : D, (mixture (p θ) K).mass d *
          (channelScore (p θ) K (parameterScore p θ) d) ^ 2 := by
    unfold condScoreVarLoss
    rw [Finset.sum_comm]
    simp_rw [hquad]
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hfac : ∀ d : D,
        (p θ).mass ω * (K ω).mass d * (parameterScore p θ ω) ^ 2 =
          ((p θ).mass ω * (parameterScore p θ ω) ^ 2) * (K ω).mass d := fun d => by ring
    simp_rw [hfac, ← Finset.mul_sum, (K ω).total, mul_one]
  have hin : fisherScore (fun u ω => (p u).mass ω) θ =
      ∑ ω : Ω, (p θ).mass ω * (parameterScore p θ ω) ^ 2 := by
    unfold fisherScore parameterScore
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h0 : (p θ).mass ω = 0
    · simp [h0]
    · field_simp [h0]
  have hout : fisherScore (fun u d => (mixture (p u) K).mass d) θ =
      ∑ d : D, (mixture (p θ) K).mass d *
        (channelScore (p θ) K (parameterScore p θ) d) ^ 2 := by
    unfold fisherScore
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd0 : (mixture (p θ) K).mass d = 0
    · simp [hd0]
    · have hdp : 0 < (mixture (p θ) K).mass d :=
        lt_of_le_of_ne ((mixture (p θ) K).nonneg d) (Ne.symm hd0)
      have hdm : HasDerivAt (fun u => (mixture (p u) K).mass d)
          (∑ ω : Ω, deriv (fun u => (p u).mass ω) θ * (K ω).mass d) θ := by
        change HasDerivAt (fun u => ∑ ω : Ω, (p u).mass ω * (K ω).mass d) _ θ
        exact HasDerivAt.fun_sum fun ω _ => (hd ω).hasDerivAt.mul_const ((K ω).mass d)
      have hsc : channelScore (p θ) K (parameterScore p θ) d =
          deriv (fun u => (mixture (p u) K).mass d) θ / (mixture (p θ) K).mass d := by
        rw [← (hasDerivAt_log_mixture_mass p K θ hd d hdp).deriv,
          (hdm.log hd0).deriv, hdm.deriv]
      rw [hsc]
      field_simp [hd0]
  rw [hin, hout, hsum_quad]
  ring

theorem observable_info_le_full {Ω D : Type*} [Fintype Ω] [Fintype D]
    (p : ℝ → FiniteLaw Ω) (K : Ω → FiniteLaw D) (θ : ℝ)
    (hd : ∀ ω, DifferentiableAt ℝ (fun u => (p u).mass ω) θ) :
    fisherScore (fun u d => (mixture (p u) K).mass d) θ ≤
      fisherScore (fun u ω => (p u).mass ω) θ := by
  have hloss : 0 ≤ condScoreVarLoss p K θ :=
    Finset.sum_nonneg fun ω _ => Finset.sum_nonneg fun d _ =>
      mul_nonneg (mul_nonneg ((p θ).nonneg ω) ((K ω).nonneg d)) (sq_nonneg _)
  linarith [observable_louis_pythagorean p K θ hd]

theorem deterministic_observable_louis {T : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (M : FiniteHistoryModel ℝ T) (D : Hist M → β) (θ : ℝ) (hs : IsSmoothPosAt θ M) :
    fisherScore (fun u ω => (pathLawθ M u).mass ω) θ =
      fisherScore (fun u y => (push D (pathLawθ M u)).mass y) θ +
        conditionalScoreLoss D (pathLawθ M) θ :=
  fisherScore_eq_push_add_loss D (pathLawθ M) θ
    (fun ω => (hasDerivAt_pathLawθ_mass M θ hs ω).differentiableAt)

theorem two_stage_information_loss {Ω Γ D : Type*} [Fintype Ω] [Fintype Γ] [DecidableEq Γ]
    [Fintype D] (p : ℝ → FiniteLaw Ω) (γ : Ω → Γ) (K_G : Γ → FiniteLaw D) (θ : ℝ)
    (hd : ∀ ω, DifferentiableAt ℝ (fun u => (p u).mass ω) θ) :
    fisherScore (fun u ω => (p u).mass ω) θ =
      fisherScore (fun u d => (mixture (p u) (fun ω => K_G (γ ω))).mass d) θ +
        conditionalScoreLoss γ p θ +
        condScoreVarLoss (fun u => push γ (p u)) K_G θ := by
  have hmix : ∀ u : ℝ,
      mixture (p u) (fun ω => K_G (γ ω)) = mixture (push γ (p u)) K_G := by
    intro u
    apply finiteLaw_ext
    intro d
    change (∑ ω : Ω, (p u).mass ω * (K_G (γ ω)).mass d) =
      ∑ g : Γ, (push γ (p u)).mass g * (K_G g).mass d
    exact sum_mul_comp_eq_sum_push_mul γ (p u) (fun g => (K_G g).mass d)
  have hdG : ∀ g : Γ, DifferentiableAt ℝ (fun u => (push γ (p u)).mass g) θ := by
    intro g
    change DifferentiableAt ℝ (fun u => ∑ ω : Ω, if γ ω = g then (p u).mass ω else 0) θ
    refine DifferentiableAt.fun_sum fun ω _ => ?_
    by_cases h : γ ω = g
    · simpa only [h, ↓reduceIte] using hd ω
    · simp only [h, ↓reduceIte]
      exact differentiableAt_const _
  have h1 := fisherScore_eq_push_add_loss γ p θ hd
  have h2 := observable_louis_pythagorean (fun u => push γ (p u)) K_G θ hdG
  have hfun : (fun u d => (mixture (p u) (fun ω => K_G (γ ω))).mass d) =
      (fun u d => (mixture (push γ (p u)) K_G).mass d) := by
    funext u d
    rw [hmix u]
  rw [hfun, h1, h2]
  ring

noncomputable def f1WitnessMass (θ : ℝ) (b : Bool) : ℝ :=
  if b then 1 / 2 + θ ^ 3 / 4 else 1 / 2 - θ ^ 3 / 4

theorem zero_fisher_not_unidentifiable_witness :
    (∀ θ ∈ Set.Ioo (-1 : ℝ) 1, ∀ b : Bool, 0 < f1WitnessMass θ b) ∧
    (∀ θ : ℝ, ∑ b : Bool, f1WitnessMass θ b = 1) ∧
    Set.InjOn f1WitnessMass (Set.Ioo (-1 : ℝ) 1) ∧
    fisherScore f1WitnessMass 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ hθ b
    rcases hθ with ⟨hlo, hhi⟩
    have hcube_lt : θ ^ 3 < 1 := by nlinarith [sq_nonneg θ]
    have hcube_gt : -1 < θ ^ 3 := by nlinarith [sq_nonneg θ]
    cases b <;> simp only [f1WitnessMass, Bool.false_eq_true, ↓reduceIte] <;> linarith
  · intro θ
    simp only [Fintype.sum_bool, f1WitnessMass, ↓reduceIte, Bool.false_eq_true]
    ring
  · intro θ1 _ θ2 _ heq
    have ht := congrFun heq true
    simp only [f1WitnessMass, ↓reduceIte] at ht
    have hcube : θ1 ^ 3 = θ2 ^ 3 := by linarith
    have hfac : (θ1 - θ2) * (θ1 ^ 2 + θ1 * θ2 + θ2 ^ 2) = 0 := by
      have : (θ1 - θ2) * (θ1 ^ 2 + θ1 * θ2 + θ2 ^ 2) = θ1 ^ 3 - θ2 ^ 3 := by ring
      linarith
    rcases mul_eq_zero.mp hfac with hsub | hquad
    · linarith
    · have hsumsq : (θ1 + θ2 / 2) ^ 2 + 3 / 4 * θ2 ^ 2 = 0 := by linarith
      have h2 : θ2 = 0 := by nlinarith [sq_nonneg (θ1 + θ2 / 2), sq_nonneg θ2]
      have h1 : θ1 = 0 := by nlinarith
      linarith
  · unfold fisherScore
    have hd_true : HasDerivAt (fun t : ℝ => f1WitnessMass t true) 0 0 := by
      have hfun : (fun t : ℝ => f1WitnessMass t true) = fun t => (1 / 2 : ℝ) + t ^ 3 / 4 :=
        funext fun t => rfl
      rw [hfun]
      have hp : HasDerivAt (fun t : ℝ => t ^ 3) 0 0 := by
        simpa using hasDerivAt_pow 3 (0 : ℝ)
      simpa using (hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).fun_add (hp.div_const 4)
    have hd_false : HasDerivAt (fun t : ℝ => f1WitnessMass t false) 0 0 := by
      have hfun : (fun t : ℝ => f1WitnessMass t false) = fun t => (1 / 2 : ℝ) - t ^ 3 / 4 :=
        funext fun t => rfl
      rw [hfun]
      have hp : HasDerivAt (fun t : ℝ => t ^ 3) 0 0 := by
        simpa using hasDerivAt_pow 3 (0 : ℝ)
      simpa using (hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).fun_sub (hp.div_const 4)
    simp [hd_true.deriv, hd_false.deriv]

structure A3Model (E : Type) [Fintype E] [DecidableEq E] (T : ℕ) where
  N : Fin (T + 1) → ℕ
  N_pos : ∀ t, 0 < N t
  μ0 : FiniteLaw (Fin (N 0) → E)
  K : Fin T → E → E → ℝ
  K_nonneg : ∀ t x y, 0 ≤ K t x y
  K_sum_pos : ∀ t x, 0 < ∑ y : E, K t x y

structure GenHistory (E : Type) (T : ℕ) (N : Fin (T + 1) → ℕ) where
  founders : Fin (N 0) → E
  gen : ∀ t : Fin T, Fin (N t.succ) → Fin (N t.castSucc) × E

instance instFintypeGenHistory {E : Type} [Fintype E] {T : ℕ} {N : Fin (T + 1) → ℕ} :
    Fintype (GenHistory E T N) :=
  Fintype.ofEquiv
    ((Fin (N 0) → E) × (∀ t : Fin T, Fin (N t.succ) → Fin (N t.castSucc) × E))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun ω => (ω.founders, ω.gen)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

def GenHistory.roster {E : Type} {T : ℕ} {N : Fin (T + 1) → ℕ}
    (ω : GenHistory E T N) (t : Fin (T + 1)) : Fin (N t) → E :=
  Fin.cases ω.founders (fun s i => (ω.gen s i).2) t

noncomputable def hBack {E : Type} [Fintype E] :
    ∀ {T : ℕ}, (Fin T → E → E → ℝ) → (E → ℝ) → Fin (T + 1) → E → ℝ
  | 0, _, hEnd, _ => hEnd
  | T + 1, K, hEnd, t =>
    Fin.lastCases hEnd
      (hBack (fun s => K s.castSucc) (fun x => ∑ y : E, K (Fin.last T) x y * hEnd y)) t

theorem hBack_last {E : Type} [Fintype E] :
    ∀ {T : ℕ} (K : Fin T → E → E → ℝ) (hEnd : E → ℝ) (x : E),
      hBack K hEnd (Fin.last T) x = hEnd x
  | 0, _, _, _ => rfl
  | _ + 1, _, _, _ => by simp [hBack]

theorem hBack_castSucc {E : Type} [Fintype E] :
    ∀ {T : ℕ} (K : Fin T → E → E → ℝ) (hEnd : E → ℝ) (t : Fin T) (x : E),
      hBack K hEnd t.castSucc x = ∑ y : E, K t x y * hBack K hEnd t.succ y
  | 0, _, _, t, _ => Fin.elim0 t
  | T + 1, K, hEnd, t, x => by
    refine Fin.lastCases ?_ ?_ t
    · rw [Fin.succ_last]
      simp only [hBack, Fin.lastCases_castSucc, Fin.lastCases_last, hBack_last]
    · intro s
      have h1 : s.castSucc.succ = s.succ.castSucc := rfl
      rw [h1]
      simp only [hBack, Fin.lastCases_castSucc]
      exact hBack_castSucc (fun r => K r.castSucc)
        (fun z => ∑ y : E, K (Fin.last T) z y * hEnd y) s x

theorem hBack_pos {E : Type} [Fintype E] :
    ∀ {T : ℕ} (K : Fin T → E → E → ℝ) (hEnd : E → ℝ),
      (∀ t x y, 0 ≤ K t x y) → (∀ t x, 0 < ∑ y : E, K t x y) → (∀ x, 0 < hEnd x) →
      ∀ (t : Fin (T + 1)) (x : E), 0 < hBack K hEnd t x
  | 0, _, _, _, _, hhEnd, _, x => hhEnd x
  | T + 1, K, hEnd, hKnn, hKpos, hhEnd, t, x => by
    refine Fin.lastCases ?_ ?_ t
    · rw [hBack_last]; exact hhEnd x
    · intro s
      simp only [hBack, Fin.lastCases_castSucc]
      refine hBack_pos (fun r => K r.castSucc)
        (fun z => ∑ y : E, K (Fin.last T) z y * hEnd y)
        (fun r => hKnn r.castSucc) (fun r => hKpos r.castSucc) (fun z => ?_) s x
      have hex : ∃ y : E, 0 < K (Fin.last T) z y := by
        by_contra hall
        push Not at hall
        have h0 : ∑ y : E, K (Fin.last T) z y ≤ 0 :=
          Finset.sum_nonpos fun y _ => hall y
        linarith [hKpos (Fin.last T) z]
      rcases hex with ⟨y0, hy0⟩
      exact lt_of_lt_of_le (mul_pos hy0 (hhEnd y0))
        (Finset.single_le_sum (f := fun y => K (Fin.last T) z y * hEnd y)
          (fun y _ => mul_nonneg (hKnn (Fin.last T) z y) (hhEnd y).le) (Finset.mem_univ y0))

noncomputable def zStep {E : Type} [Fintype E] [DecidableEq E] {T : ℕ}
    (M : A3Model E T) (t : Fin T) (ω : GenHistory E T M.N) : ℝ :=
  (1 / (M.N t.castSucc : ℝ)) *
    ∑ j : Fin (M.N t.castSucc), ∑ y : E, M.K t (ω.roster t.castSucc j) y

theorem zStep_pos {E : Type} [Fintype E] [DecidableEq E] {T : ℕ}
    (M : A3Model E T) (t : Fin T) (ω : GenHistory E T M.N) :
    0 < zStep M t ω := by
  unfold zStep
  have hNpos : (0 : ℝ) < M.N t.castSucc := Nat.cast_pos.mpr (M.N_pos t.castSucc)
  have hne : Nonempty (Fin (M.N t.castSucc)) := ⟨⟨0, M.N_pos t.castSucc⟩⟩
  refine mul_pos (div_pos zero_lt_one hNpos) ?_
  exact Finset.sum_pos (fun j _ => M.K_sum_pos t (ω.roster t.castSucc j)) Finset.univ_nonempty

noncomputable def founderHarmonicMean {E : Type} [Fintype E] [DecidableEq E] {T : ℕ}
    (M : A3Model E T) (hEnd : E → ℝ) (ω : GenHistory E T M.N) : ℝ :=
  (1 / (M.N 0 : ℝ)) * ∑ j : Fin (M.N 0), hBack M.K hEnd 0 (ω.founders j)

theorem founderHarmonicMean_pos {E : Type} [Fintype E] [DecidableEq E] {T : ℕ}
    (M : A3Model E T) (hEnd : E → ℝ) (hhEnd : ∀ x, 0 < hEnd x) (ω : GenHistory E T M.N) :
    0 < founderHarmonicMean M hEnd ω := by
  unfold founderHarmonicMean
  have hNpos : (0 : ℝ) < M.N 0 := Nat.cast_pos.mpr (M.N_pos 0)
  have hne : Nonempty (Fin (M.N 0)) := ⟨⟨0, M.N_pos 0⟩⟩
  refine mul_pos (div_pos zero_lt_one hNpos) ?_
  exact Finset.sum_pos
    (fun j _ => hBack_pos M.K hEnd M.K_nonneg M.K_sum_pos hhEnd 0 (ω.founders j))
    Finset.univ_nonempty

noncomputable def spineZeta {E : Type} [Fintype E] [DecidableEq E] {T : ℕ}
    (M : A3Model E T) (ω : GenHistory E T M.N) : ℝ :=
  (∏ t : Fin T, zStep M t ω) / founderHarmonicMean M (fun _ => 1) ω

theorem spineZeta_pos {E : Type} [Fintype E] [DecidableEq E] {T : ℕ}
    (M : A3Model E T) (ω : GenHistory E T M.N) :
    0 < spineZeta M ω :=
  div_pos (Finset.prod_pos fun t _ => zStep_pos M t ω)
    (founderHarmonicMean_pos M (fun _ => 1) (fun _ => zero_lt_one) ω)

noncomputable def a3StepMass {E : Type} [Fintype E] [DecidableEq E] {T : ℕ}
    (M : A3Model E T) (t : Fin T) (x : Fin (M.N t.castSucc) → E)
    (jy : Fin (M.N t.castSucc) × E) : ℝ :=
  M.K t (x jy.1) jy.2 / (∑ j : Fin (M.N t.castSucc), ∑ y : E, M.K t (x j) y)

theorem nat_mul_zStep {E : Type} [Fintype E] [DecidableEq E] {T : ℕ}
    (M : A3Model E T) (t : Fin T) (ω : GenHistory E T M.N) :
    (M.N t.castSucc : ℝ) * zStep M t ω =
      ∑ j : Fin (M.N t.castSucc), ∑ y : E, M.K t (ω.roster t.castSucc j) y := by
  have hN0 : (M.N t.castSucc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M.N_pos t.castSucc).ne'
  unfold zStep
  field_simp [hN0]

noncomputable def genPathMass {E : Type} [Fintype E] [DecidableEq E] {T : ℕ}
    (M : A3Model E T) (ω : GenHistory E T M.N) : ℝ :=
  M.μ0.mass ω.founders *
    ∏ t : Fin T, ∏ i : Fin (M.N t.succ), a3StepMass M t (ω.roster t.castSucc) (ω.gen t i)

abbrev SpineWord {T : ℕ} (N : Fin (T + 1) → ℕ) (k : ℕ) : Type :=
  ∀ t : Fin (T + 1), Fin k → Fin (N t)

def isDistinctSpines {T : ℕ} {N : Fin (T + 1) → ℕ} {k : ℕ} (w : SpineWord N k) : Prop :=
  ∀ t : Fin T, Function.Injective (w t.succ)

def isConsistent {E : Type} {T : ℕ} {N : Fin (T + 1) → ℕ} {k : ℕ}
    (ω : GenHistory E T N) (w : SpineWord N k) : Prop :=
  ∀ (t : Fin T) (m : Fin k), (ω.gen t (w t.succ m)).1 = w t.castSucc m

def ancestorAt {E : Type} :
    ∀ {T : ℕ} {N : Fin (T + 1) → ℕ} (_ω : GenHistory E T N),
      Fin (N (Fin.last T)) → ∀ t : Fin (T + 1), Fin (N t)
  | 0, _, _, ℓ, t => by
    have ht : t = 0 := Fin.eq_zero t
    subst ht; exact ℓ
  | T + 1, N, ω, ℓ, t =>
    Fin.lastCases ℓ
      (ancestorAt
        ({ founders := ω.founders, gen := fun s => ω.gen s.castSucc } :
          GenHistory E T (fun s => N s.castSucc))
        (ω.gen (Fin.last T) ℓ).1) t

def ancestorWord {E : Type} {T : ℕ} {N : Fin (T + 1) → ℕ}
    (ω : GenHistory E T N) {k : ℕ} (u : Fin k → Fin (N (Fin.last T))) : SpineWord N k :=
  fun t m => ancestorAt ω (u m) t

theorem ancestorAt_last {E : Type} :
    ∀ {T : ℕ} {N : Fin (T + 1) → ℕ} (ω : GenHistory E T N) (ℓ : Fin (N (Fin.last T))),
      ancestorAt ω ℓ (Fin.last T) = ℓ
  | 0, _, _, _ => rfl
  | _ + 1, _, _, _ => by simp [ancestorAt]

theorem ancestorAt_consistent {E : Type} :
    ∀ {T : ℕ} {N : Fin (T + 1) → ℕ} (ω : GenHistory E T N) (ℓ : Fin (N (Fin.last T)))
      (t : Fin T),
      (ω.gen t (ancestorAt ω ℓ t.succ)).1 = ancestorAt ω ℓ t.castSucc
  | 0, _, _, _, t => Fin.elim0 t
  | T + 1, N, ω, ℓ, t => by
    refine Fin.lastCases ?_ ?_ t
    · change (ω.gen (Fin.last T) (ancestorAt ω ℓ (Fin.last (T + 1)))).1 =
        ancestorAt ω ℓ (Fin.last T).castSucc
      rw [ancestorAt_last]
      simp only [ancestorAt, Fin.lastCases_castSucc]
      exact (ancestorAt_last
        ({ founders := ω.founders, gen := fun s => ω.gen s.castSucc } :
          GenHistory E T (fun s => N s.castSucc))
        (ω.gen (Fin.last T) ℓ).1).symm
    · intro s
      change (ω.gen s.castSucc (ancestorAt ω ℓ s.succ.castSucc)).1 =
        ancestorAt ω ℓ s.castSucc.castSucc
      simp only [ancestorAt, Fin.lastCases_castSucc]
      exact ancestorAt_consistent
        ({ founders := ω.founders, gen := fun r => ω.gen r.castSucc } :
          GenHistory E T (fun r => N r.castSucc))
        (ω.gen (Fin.last T) ℓ).1 s

theorem isConsistent_iff_eq_ancestorWord {E : Type} :
    ∀ {T : ℕ} {N : Fin (T + 1) → ℕ} {k : ℕ} (ω : GenHistory E T N) (w : SpineWord N k),
      isConsistent ω w ↔ w = ancestorWord ω (w (Fin.last T))
  | 0, N, k, ω, w => by
    constructor
    · intro _
      funext t m
      have ht : t = 0 := Fin.eq_zero t
      subst ht; rfl
    · intro _ t; exact Fin.elim0 t
  | T + 1, N, k, ω, w => by
    constructor
    · intro hc
      let ωPrev : GenHistory E T (fun s => N s.castSucc) :=
        { founders := ω.founders, gen := fun s => ω.gen s.castSucc }
      let wPrev : SpineWord (fun s => N s.castSucc) k := fun s => w s.castSucc
      have hcPrev : isConsistent ωPrev wPrev := fun s m => hc s.castSucc m
      have hih := (isConsistent_iff_eq_ancestorWord ωPrev wPrev).mp hcPrev
      funext t m
      refine Fin.lastCases ?_ ?_ t
      · simp [ancestorWord, ancestorAt]
      · intro s
        have hstep := congrFun (congrFun hih s) m
        have hlink : wPrev (Fin.last T) m = (ω.gen (Fin.last T) (w (Fin.last (T + 1)) m)).1 :=
          (hc (Fin.last T) m).symm
        simpa [wPrev, ancestorWord, ancestorAt, hlink] using hstep
    · intro heq t m
      rw [heq]
      exact ancestorAt_consistent ω (w (Fin.last (T + 1)) m) t

noncomputable def spinePLaw {E : Type} [Fintype E] [DecidableEq E] {T : ℕ}
    (M : A3Model E T) (k : ℕ) (ω : GenHistory E T M.N) (w : SpineWord M.N k) : ℝ :=
  by
    classical
    exact if isConsistent ω w then
      genPathMass M ω * ((M.N (Fin.last T) : ℝ) ^ k)⁻¹
    else 0

noncomputable def spineQLawAux {E : Type} [Fintype E] [DecidableEq E] {T : ℕ}
    (M : A3Model E T) (hEnd : E → ℝ) (k : ℕ)
    (ω : GenHistory E T M.N) (w : SpineWord M.N k) : ℝ :=
  by
    classical
    exact if isDistinctSpines w ∧ isConsistent ω w then
      M.μ0.mass ω.founders *
        (∏ m : Fin k,
          hBack M.K hEnd 0 (ω.founders (w 0 m)) /
            ((M.N 0 : ℝ) * founderHarmonicMean M hEnd ω)) *
        ∏ t : Fin T,
          (((M.N t.succ : ℝ) ^ k)⁻¹ *
          (∏ m : Fin k,
            M.K t (ω.roster t.castSucc (w t.castSucc m)) (ω.roster t.succ (w t.succ m)) *
              hBack M.K hEnd t.succ (ω.roster t.succ (w t.succ m)) /
              hBack M.K hEnd t.castSucc (ω.roster t.castSucc (w t.castSucc m))) *
          (∏ i ∈ Finset.univ.filter (fun i => i ∉ Finset.image (w t.succ) Finset.univ),
            a3StepMass M t (ω.roster t.castSucc) (ω.gen t i)))
    else 0

noncomputable def spineQLaw {E : Type} [Fintype E] [DecidableEq E] {T : ℕ}
    (M : A3Model E T) (k : ℕ) (ω : GenHistory E T M.N) (w : SpineWord M.N k) : ℝ :=
  spineQLawAux M (fun _ => 1) k ω w

private theorem prod_div_telescoping :
    ∀ {T : ℕ} (a : Fin (T + 1) → ℝ), (∀ t, a t ≠ 0) →
      ∏ t : Fin T, a t.succ / a t.castSucc = a (Fin.last T) / a 0
  | 0, a, ha => by simp [div_self (ha 0)]
  | T + 1, a, ha => by
    rw [Fin.prod_univ_castSucc]
    have hih := prod_div_telescoping (fun s : Fin (T + 1) => a s.castSucc) (fun s => ha s.castSucc)
    have hsucc : ∀ s : Fin T, (s.castSucc).succ = (s.succ).castSucc := fun _ => rfl
    simp_rw [hsucc]
    rw [hih, Fin.succ_last, Fin.castSucc_zero]
    have hne : a (Fin.last T).castSucc ≠ 0 := ha (Fin.last T).castSucc
    field_simp [hne, ha 0]

theorem finite_spine_many_to_few {E : Type} [Fintype E] [DecidableEq E] {T : ℕ}
    (M : A3Model E T) (k : ℕ) (ω : GenHistory E T M.N) (w : SpineWord M.N k) :
    spineQLaw M k ω w =
      (spineZeta M ω) ^ k * (by classical exact if isDistinctSpines w then 1 else 0) *
        spinePLaw M k ω w := by
  classical
  unfold spineQLaw spineQLawAux spinePLaw
  by_cases hD : isDistinctSpines w
  · by_cases hC : isConsistent ω w
    · simp only [hD, hC, and_self, ↓reduceIte, mul_one]
      have hsplit_gen : ∀ t : Fin T,
          (∏ i : Fin (M.N t.succ), a3StepMass M t (ω.roster t.castSucc) (ω.gen t i)) =
          (∏ m : Fin k,
            M.K t (ω.roster t.castSucc (w t.castSucc m)) (ω.roster t.succ (w t.succ m)) /
              ((M.N t.castSucc : ℝ) * zStep M t ω)) *
          (∏ i ∈ Finset.univ.filter (fun i => i ∉ Finset.image (w t.succ) Finset.univ),
            a3StepMass M t (ω.roster t.castSucc) (ω.gen t i)) := by
        intro t
        have hpart := (Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun i : Fin (M.N t.succ) => i ∈ Finset.image (w t.succ) Finset.univ)
          (fun i => a3StepMass M t (ω.roster t.castSucc) (ω.gen t i))).symm
        rw [hpart]
        congr 1
        have hfilt : Finset.univ.filter
            (fun i : Fin (M.N t.succ) => i ∈ Finset.image (w t.succ) Finset.univ) =
            Finset.image (w t.succ) Finset.univ := by
          ext i; simp
        rw [hfilt, Finset.prod_image (fun m1 _ m2 _ h => hD t h)]
        refine Finset.prod_congr rfl fun m _ => ?_
        unfold a3StepMass
        rw [← nat_mul_zStep M t ω, hC t m]
        rfl
      have hgen_ratio : ∀ t : Fin T,
          ((M.N t.succ : ℝ) ^ k)⁻¹ *
          (∏ m : Fin k,
            M.K t (ω.roster t.castSucc (w t.castSucc m)) (ω.roster t.succ (w t.succ m)) *
              hBack M.K (fun _ => 1) t.succ (ω.roster t.succ (w t.succ m)) /
              hBack M.K (fun _ => 1) t.castSucc (ω.roster t.castSucc (w t.castSucc m))) *
          (∏ i ∈ Finset.univ.filter (fun i => i ∉ Finset.image (w t.succ) Finset.univ),
            a3StepMass M t (ω.roster t.castSucc) (ω.gen t i)) =
          ((M.N t.castSucc : ℝ) / (M.N t.succ : ℝ)) ^ k * (zStep M t ω) ^ k *
          (∏ m : Fin k,
            hBack M.K (fun _ => 1) t.succ (ω.roster t.succ (w t.succ m)) /
              hBack M.K (fun _ => 1) t.castSucc (ω.roster t.castSucc (w t.castSucc m))) *
          (∏ i : Fin (M.N t.succ), a3StepMass M t (ω.roster t.castSucc) (ω.gen t i)) := by
        intro t
        rw [hsplit_gen t]
        have hN0 : (M.N t.castSucc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M.N_pos t.castSucc).ne'
        have hN1 : (M.N t.succ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M.N_pos t.succ).ne'
        have hz0 : zStep M t ω ≠ 0 := (zStep_pos M t ω).ne'
        have hpm :
            (∏ m : Fin k,
              M.K t (ω.roster t.castSucc (w t.castSucc m)) (ω.roster t.succ (w t.succ m)) *
                hBack M.K (fun _ => 1) t.succ (ω.roster t.succ (w t.succ m)) /
                hBack M.K (fun _ => 1) t.castSucc (ω.roster t.castSucc (w t.castSucc m))) =
            ((M.N t.castSucc : ℝ) * zStep M t ω) ^ k *
            (∏ m : Fin k,
              hBack M.K (fun _ => 1) t.succ (ω.roster t.succ (w t.succ m)) /
                hBack M.K (fun _ => 1) t.castSucc (ω.roster t.castSucc (w t.castSucc m))) *
            (∏ m : Fin k,
              M.K t (ω.roster t.castSucc (w t.castSucc m)) (ω.roster t.succ (w t.succ m)) /
                ((M.N t.castSucc : ℝ) * zStep M t ω)) := by
          have hpow : ((M.N t.castSucc : ℝ) * zStep M t ω) ^ k =
              ∏ _m : Fin k, ((M.N t.castSucc : ℝ) * zStep M t ω) := by
            simp
          rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun m _ => ?_
          field_simp [hN0, hz0]
        rw [hpm]
        simp only [div_pow, mul_pow]
        field_simp [hN0, hN1, hz0]
      simp_rw [hgen_ratio]
      simp only [Finset.prod_mul_distrib]
      have htelN : (∏ t : Fin T, ((M.N t.castSucc : ℝ) / (M.N t.succ : ℝ)) ^ k) =
          ((M.N 0 : ℝ) / (M.N (Fin.last T) : ℝ)) ^ k := by
        rw [Finset.prod_pow]
        congr 1
        have hinv := prod_div_telescoping (fun t : Fin (T + 1) => ((M.N t : ℝ)⁻¹))
          (fun t => inv_ne_zero (Nat.cast_ne_zero.mpr (M.N_pos t).ne'))
        have hrew : ∀ t : Fin T, (M.N t.castSucc : ℝ) / (M.N t.succ : ℝ) =
            (M.N t.succ : ℝ)⁻¹ / (M.N t.castSucc : ℝ)⁻¹ := fun t => by
          have h0 : (M.N t.castSucc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M.N_pos t.castSucc).ne'
          have h1 : (M.N t.succ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M.N_pos t.succ).ne'
          field_simp [h0, h1]
        simp_rw [hrew]
        rw [hinv]
        have h0 : (M.N 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M.N_pos 0).ne'
        have hT : (M.N (Fin.last T) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M.N_pos (Fin.last T)).ne'
        field_simp [h0, hT]
      have htelH : (∏ t : Fin T, ∏ m : Fin k,
          hBack M.K (fun _ => 1) t.succ (ω.roster t.succ (w t.succ m)) /
            hBack M.K (fun _ => 1) t.castSucc (ω.roster t.castSucc (w t.castSucc m))) =
          ∏ m : Fin k, (hBack M.K (fun _ => 1) 0 (ω.founders (w 0 m)))⁻¹ := by
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun m _ => ?_
        have ht := prod_div_telescoping
          (fun t : Fin (T + 1) => hBack M.K (fun _ => 1) t (ω.roster t (w t m)))
          (fun t => (hBack_pos M.K (fun _ => 1) M.K_nonneg M.K_sum_pos
            (fun _ => zero_lt_one) t _).ne')
        rw [ht, hBack_last, one_div]
        rfl
      have hinit :
          (∏ m : Fin k, hBack M.K (fun _ => 1) 0 (ω.founders (w 0 m)) /
            ((M.N 0 : ℝ) * founderHarmonicMean M (fun _ => 1) ω)) *
          (∏ m : Fin k, (hBack M.K (fun _ => 1) 0 (ω.founders (w 0 m)))⁻¹) =
          (((M.N 0 : ℝ) * founderHarmonicMean M (fun _ => 1) ω) ^ k)⁻¹ := by
        rw [← Finset.prod_mul_distrib]
        have hpt : ∀ m : Fin k,
            hBack M.K (fun _ => 1) 0 (ω.founders (w 0 m)) /
              ((M.N 0 : ℝ) * founderHarmonicMean M (fun _ => 1) ω) *
              (hBack M.K (fun _ => 1) 0 (ω.founders (w 0 m)))⁻¹ =
            ((M.N 0 : ℝ) * founderHarmonicMean M (fun _ => 1) ω)⁻¹ := fun m => by
          have hh0 : hBack M.K (fun _ => 1) 0 (ω.founders (w 0 m)) ≠ 0 :=
            (hBack_pos M.K (fun _ => 1) M.K_nonneg M.K_sum_pos (fun _ => zero_lt_one) 0 _).ne'
          field_simp [hh0]
        simp_rw [hpt]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
      rw [htelN, htelH]
      have hzprod : (∏ t : Fin T, (zStep M t ω) ^ k) = (∏ t : Fin T, zStep M t ω) ^ k :=
        Finset.prod_pow _ _ _
      rw [hzprod]
      unfold spineZeta genPathMass
      have hN0 : (M.N 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M.N_pos 0).ne'
      have hNT : (M.N (Fin.last T) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M.N_pos (Fin.last T)).ne'
      have hnu0 : founderHarmonicMean M (fun _ => 1) ω ≠ 0 :=
        (founderHarmonicMean_pos M (fun _ => 1) (fun _ => zero_lt_one) ω).ne'
      calc
        M.μ0.mass ω.founders *
            (∏ m : Fin k, hBack M.K (fun _ => 1) 0 (ω.founders (w 0 m)) /
              ((M.N 0 : ℝ) * founderHarmonicMean M (fun _ => 1) ω)) *
            (((M.N 0 : ℝ) / (M.N (Fin.last T) : ℝ)) ^ k *
              (∏ t : Fin T, zStep M t ω) ^ k *
              (∏ m : Fin k, (hBack M.K (fun _ => 1) 0 (ω.founders (w 0 m)))⁻¹) *
              ∏ t : Fin T, ∏ i : Fin (M.N t.succ),
                a3StepMass M t (ω.roster t.castSucc) (ω.gen t i))
          = M.μ0.mass ω.founders *
            ((∏ m : Fin k, hBack M.K (fun _ => 1) 0 (ω.founders (w 0 m)) /
                ((M.N 0 : ℝ) * founderHarmonicMean M (fun _ => 1) ω)) *
              (∏ m : Fin k, (hBack M.K (fun _ => 1) 0 (ω.founders (w 0 m)))⁻¹)) *
            (((M.N 0 : ℝ) / (M.N (Fin.last T) : ℝ)) ^ k *
              (∏ t : Fin T, zStep M t ω) ^ k *
              ∏ t : Fin T, ∏ i : Fin (M.N t.succ),
                a3StepMass M t (ω.roster t.castSucc) (ω.gen t i)) := by ring
        _ = M.μ0.mass ω.founders *
            (((M.N 0 : ℝ) * founderHarmonicMean M (fun _ => 1) ω) ^ k)⁻¹ *
            (((M.N 0 : ℝ) / (M.N (Fin.last T) : ℝ)) ^ k *
              (∏ t : Fin T, zStep M t ω) ^ k *
              ∏ t : Fin T, ∏ i : Fin (M.N t.succ),
                a3StepMass M t (ω.roster t.castSucc) (ω.gen t i)) := by rw [hinit]
        _ = ((∏ t : Fin T, zStep M t ω) / founderHarmonicMean M (fun _ => 1) ω) ^ k *
            (M.μ0.mass ω.founders *
              (∏ t : Fin T, ∏ i : Fin (M.N t.succ),
                a3StepMass M t (ω.roster t.castSucc) (ω.gen t i)) *
              ((M.N (Fin.last T) : ℝ) ^ k)⁻¹) := by
          simp only [div_pow, mul_pow]
          field_simp [hN0, hNT, hnu0]
    · simp [hD, hC]
  · simp [hD]

private theorem card_injective_fin (k m : ℕ) :
    (Finset.univ.filter (fun f : Fin k → Fin m => Function.Injective f)).card =
      m.descFactorial k := by
  classical
  have heq : Fintype.card {f : Fin k → Fin m // Function.Injective f} =
      Fintype.card (Fin k ↪ Fin m) :=
    Fintype.card_congr
      { toFun := fun f => ⟨f.1, f.2⟩
        invFun := fun e => ⟨e.1, e.2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [← Fintype.card_subtype, heq, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

private theorem spineQLawAux_total_mass {E : Type} [Fintype E] [DecidableEq E] :
    ∀ {T : ℕ} (M : A3Model E T) (hEnd : E → ℝ), (∀ x, 0 < hEnd x) → ∀ (k : ℕ),
      ∑ ω : GenHistory E T M.N, ∑ w : SpineWord M.N k, spineQLawAux M hEnd k ω w =
        ∏ t : Fin T, ((M.N t.succ).descFactorial k : ℝ) / (M.N t.succ : ℝ) ^ k
  | 0, M, hEnd, hhEnd, k => by
    classical
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have hhist : ∀ ω : GenHistory E 0 M.N,
        (∑ w : SpineWord M.N k, spineQLawAux M hEnd k ω w) = M.μ0.mass ω.founders := by
      intro ω
      have hterm : ∀ w : SpineWord M.N k,
          spineQLawAux M hEnd k ω w =
            M.μ0.mass ω.founders *
              ∏ m : Fin k, hBack M.K hEnd 0 (ω.founders (w 0 m)) /
                ((M.N 0 : ℝ) * founderHarmonicMean M hEnd ω) := by
        intro w
        unfold spineQLawAux
        have hD : isDistinctSpines w := fun t => Fin.elim0 t
        have hC : isConsistent ω w := fun t => Fin.elim0 t
        simp [hD, hC]
      simp_rw [hterm, ← Finset.mul_sum]
      let eW : SpineWord M.N k ≃ (Fin k → Fin (M.N 0)) :=
        { toFun := fun w => w 0
          invFun := fun f t => by have ht : t = 0 := Fin.eq_zero t; subst ht; exact f
          left_inv := fun w => by
            funext t m; have ht : t = 0 := Fin.eq_zero t; subst ht; rfl
          right_inv := fun _ => rfl }
      have hsumW : (∑ w : SpineWord M.N k,
          ∏ m : Fin k, hBack M.K hEnd 0 (ω.founders (w 0 m)) /
            ((M.N 0 : ℝ) * founderHarmonicMean M hEnd ω)) =
        ∑ f : Fin k → Fin (M.N 0),
          ∏ m : Fin k, hBack M.K hEnd 0 (ω.founders (f m)) /
            ((M.N 0 : ℝ) * founderHarmonicMean M hEnd ω) :=
        Equiv.sum_comp eW (fun f : Fin k → Fin (M.N 0) =>
          ∏ m : Fin k, hBack M.K hEnd 0 (ω.founders (f m)) /
            ((M.N 0 : ℝ) * founderHarmonicMean M hEnd ω))
      rw [hsumW, ← Fintype.prod_sum (fun (_ : Fin k) (j : Fin (M.N 0)) =>
        hBack M.K hEnd 0 (ω.founders j) / ((M.N 0 : ℝ) * founderHarmonicMean M hEnd ω))]
      have h1 :
          (∑ j : Fin (M.N 0), hBack M.K hEnd 0 (ω.founders j) /
            ((M.N 0 : ℝ) * founderHarmonicMean M hEnd ω)) = 1 := by
        rw [← Finset.sum_div]
        have hN0 : (M.N 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M.N_pos 0).ne'
        have hden : (M.N 0 : ℝ) * founderHarmonicMean M hEnd ω =
            ∑ j : Fin (M.N 0), hBack M.K hEnd 0 (ω.founders j) := by
          unfold founderHarmonicMean; field_simp [hN0]
        have hpos := founderHarmonicMean_pos M hEnd hhEnd ω
        have hden0 : (M.N 0 : ℝ) * founderHarmonicMean M hEnd ω ≠ 0 := mul_ne_zero hN0 hpos.ne'
        rw [← hden, div_self hden0]
      rw [Finset.prod_const, h1, one_pow, mul_one]
    simp_rw [hhist]
    let eH : GenHistory E 0 M.N ≃ (Fin (M.N 0) → E) :=
      { toFun := fun ω => ω.founders
        invFun := fun x => ⟨x, fun t => Fin.elim0 t⟩
        left_inv := fun ⟨_, g⟩ => by dsimp only; congr 1; funext t; exact Fin.elim0 t
        right_inv := fun _ => rfl }
    have hcomp := Equiv.sum_comp eH (fun x => M.μ0.mass x)
    exact hcomp.trans M.μ0.total
  | T + 1, M, hEnd, hhEnd, k => by
    classical
    let MPrev : A3Model E T :=
      { N := fun s => M.N s.castSucc
        N_pos := fun s => M.N_pos s.castSucc
        μ0 := M.μ0
        K := fun s => M.K s.castSucc
        K_nonneg := fun s => M.K_nonneg s.castSucc
        K_sum_pos := fun s => M.K_sum_pos s.castSucc }
    let hPrevEnd : E → ℝ := fun x => ∑ y : E, M.K (Fin.last T) x y * hEnd y
    have hhPrevEnd : ∀ x, 0 < hPrevEnd x := fun x => by
      have hex : ∃ y : E, 0 < M.K (Fin.last T) x y := by
        by_contra hall
        push Not at hall
        have h0 : ∑ y : E, M.K (Fin.last T) x y ≤ 0 := Finset.sum_nonpos fun y _ => hall y
        linarith [M.K_sum_pos (Fin.last T) x]
      rcases hex with ⟨y0, hy0⟩
      exact lt_of_lt_of_le (mul_pos hy0 (hhEnd y0))
        (Finset.single_le_sum (f := fun y => M.K (Fin.last T) x y * hEnd y)
          (fun y _ => mul_nonneg (M.K_nonneg (Fin.last T) x y) (hhEnd y).le) (Finset.mem_univ y0))
    let eH : GenHistory E (T + 1) M.N ≃
        GenHistory E T MPrev.N ×
          (Fin (M.N (Fin.last (T + 1))) → Fin (M.N (Fin.last T).castSucc) × E) :=
      { toFun := fun ω =>
          (⟨ω.founders, fun s => ω.gen s.castSucc⟩, ω.gen (Fin.last T))
        invFun := fun p =>
          ⟨p.1.founders, fun t => Fin.lastCases p.2 (fun s => p.1.gen s) t⟩
        left_inv := fun ⟨f, g⟩ => by
          dsimp only; congr 1; funext t; refine Fin.lastCases ?_ ?_ t <;> simp
        right_inv := fun ⟨⟨f, g⟩, gL⟩ => by
          ext <;> simp }
    let eW : SpineWord M.N k ≃
        SpineWord MPrev.N k × (Fin k → Fin (M.N (Fin.last (T + 1)))) :=
      { toFun := fun w => (fun s => w s.castSucc, w (Fin.last (T + 1)))
        invFun := fun p t => Fin.lastCases p.2 (fun s => p.1 s) t
        left_inv := fun w => by
          funext t m; refine Fin.lastCases ?_ ?_ t <;> simp
        right_inv := fun ⟨wP, wL⟩ => by
          ext <;> simp }
    have hsplit_sum :
        (∑ ω : GenHistory E (T + 1) M.N, ∑ w : SpineWord M.N k, spineQLawAux M hEnd k ω w) =
        ∑ ωP : GenHistory E T MPrev.N, ∑ wP : SpineWord MPrev.N k,
          ∑ wL : Fin k → Fin (M.N (Fin.last (T + 1))),
            ∑ gL : Fin (M.N (Fin.last (T + 1))) → Fin (M.N (Fin.last T).castSucc) × E,
              spineQLawAux M hEnd k (eH.symm (ωP, gL)) (eW.symm (wP, wL)) := by
      rw [← Equiv.sum_comp eH.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ωP _ => ?_
      rw [Finset.sum_comm]
      rw [← Equiv.sum_comp eW.symm, Fintype.sum_prod_type]
    rw [hsplit_sum]
    have hinner : ∀ (ωP : GenHistory E T MPrev.N) (wP : SpineWord MPrev.N k),
        (∑ wL : Fin k → Fin (M.N (Fin.last (T + 1))),
          ∑ gL : Fin (M.N (Fin.last (T + 1))) → Fin (M.N (Fin.last T).castSucc) × E,
            spineQLawAux M hEnd k (eH.symm (ωP, gL)) (eW.symm (wP, wL))) =
        spineQLawAux MPrev hPrevEnd k ωP wP *
          (((M.N (Fin.last (T + 1))).descFactorial k : ℝ) /
            (M.N (Fin.last (T + 1)) : ℝ) ^ k) := by
      intro ωP wP
      have hfactor : ∀ (wL : Fin k → Fin (M.N (Fin.last (T + 1))))
          (gL : Fin (M.N (Fin.last (T + 1))) → Fin (M.N (Fin.last T).castSucc) × E),
          spineQLawAux M hEnd k (eH.symm (ωP, gL)) (eW.symm (wP, wL)) =
            if Function.Injective wL then
              spineQLawAux MPrev hPrevEnd k ωP wP *
                ((M.N (Fin.last (T + 1)) : ℝ) ^ k)⁻¹ *
                (∏ i : Fin (M.N (Fin.last (T + 1))),
                  if hi : ∃ m : Fin k, wL m = i then
                    let m := Classical.choose hi
                    if (gL i).1 = wP (Fin.last T) m then
                      M.K (Fin.last T) (ωP.roster (Fin.last T) (wP (Fin.last T) m)) (gL i).2 *
                        hEnd (gL i).2 / hPrevEnd (ωP.roster (Fin.last T) (wP (Fin.last T) m))
                    else 0
                  else
                    a3StepMass M (Fin.last T) (ωP.roster (Fin.last T)) (gL i))
            else 0 := by
        intro wL gL
        let ω := eH.symm (ωP, gL)
        let w := eW.symm (wP, wL)
        change spineQLawAux M hEnd k ω w = _
        have hwC_eq : ∀ s : Fin (T + 1), w s.castSucc = wP s := fun s => by
          funext m; simp [w, eW]
        have hwL_eq : w (Fin.last (T + 1)) = wL := by
          funext m; simp [w, eW]
        have hD_iff : isDistinctSpines w ↔ isDistinctSpines wP ∧ Function.Injective wL := by
          constructor
          · intro hD
            refine ⟨fun s => ?_, ?_⟩
            · have h := hD s.castSucc
              change Function.Injective (w s.succ.castSucc) at h
              rwa [hwC_eq s.succ] at h
            · have h := hD (Fin.last T)
              change Function.Injective (w (Fin.last (T + 1))) at h
              rwa [hwL_eq] at h
          · rintro ⟨hDP, hDL⟩ t
            refine Fin.lastCases ?_ ?_ t
            · change Function.Injective (w (Fin.last (T + 1)))
              rwa [hwL_eq]
            · intro s
              change Function.Injective (w s.succ.castSucc)
              rw [hwC_eq s.succ]
              exact hDP s
        have hC_iff : isConsistent ω w ↔
            isConsistent ωP wP ∧ ∀ m : Fin k, (gL (wL m)).1 = wP (Fin.last T) m := by
          constructor
          · intro hC
            refine ⟨fun s m => ?_, fun m => ?_⟩
            · have h := hC s.castSucc m
              change ((ω.gen s.castSucc) (w s.succ.castSucc m)).1 = w s.castSucc.castSucc m at h
              rw [hwC_eq s.succ, hwC_eq s.castSucc] at h
              simpa [ω, eH] using h
            · have h := hC (Fin.last T) m
              change ((ω.gen (Fin.last T)) (w (Fin.last (T + 1)) m)).1 =
                w (Fin.last T).castSucc m at h
              rw [hwL_eq, hwC_eq (Fin.last T)] at h
              simpa [ω, eH] using h
          · rintro ⟨hCP, hCL⟩ t m
            refine Fin.lastCases ?_ ?_ t
            · change ((ω.gen (Fin.last T)) (w (Fin.last (T + 1)) m)).1 =
                w (Fin.last T).castSucc m
              rw [hwL_eq, hwC_eq (Fin.last T)]
              simpa [ω, eH] using hCL m
            · intro s
              change ((ω.gen s.castSucc) (w s.succ.castSucc m)).1 = w s.castSucc.castSucc m
              rw [hwC_eq s.succ, hwC_eq s.castSucc]
              simpa [ω, eH] using hCP s m
        by_cases hInj : Function.Injective wL
        · simp only [hInj, ↓reduceIte]
          by_cases hPC : isDistinctSpines wP ∧ isConsistent ωP wP
          · by_cases hCL : ∀ m : Fin k, (gL (wL m)).1 = wP (Fin.last T) m
            · have hDC : isDistinctSpines w ∧ isConsistent ω w :=
                ⟨hD_iff.mpr ⟨hPC.1, hInj⟩, hC_iff.mpr ⟨hPC.2, hCL⟩⟩
              unfold spineQLawAux
              simp only [hDC, hPC, and_self, ↓reduceIte]
              rw [Fin.prod_univ_castSucc]
              have hpart :
                  (∏ i : Fin (M.N (Fin.last (T + 1))),
                    if hi : ∃ m : Fin k, wL m = i then
                      let m := Classical.choose hi
                      if (gL i).1 = wP (Fin.last T) m then
                        M.K (Fin.last T) (ωP.roster (Fin.last T) (wP (Fin.last T) m)) (gL i).2 *
                          hEnd (gL i).2 / hPrevEnd (ωP.roster (Fin.last T) (wP (Fin.last T) m))
                      else 0
                    else
                      a3StepMass M (Fin.last T) (ωP.roster (Fin.last T)) (gL i)) =
                  (∏ m : Fin k,
                    M.K (Fin.last T) (ωP.roster (Fin.last T) (wP (Fin.last T) m)) (gL (wL m)).2 *
                      hEnd (gL (wL m)).2 /
                      hPrevEnd (ωP.roster (Fin.last T) (wP (Fin.last T) m))) *
                  (∏ i ∈ Finset.univ.filter (fun i => i ∉ Finset.image wL Finset.univ),
                    a3StepMass M (Fin.last T) (ωP.roster (Fin.last T)) (gL i)) := by
                rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
                  (fun i : Fin (M.N (Fin.last (T + 1))) => i ∈ Finset.image wL Finset.univ)]
                congr 1
                · have hfilt : Finset.univ.filter
                      (fun i : Fin (M.N (Fin.last (T + 1))) => i ∈ Finset.image wL Finset.univ) =
                      Finset.image wL Finset.univ := by ext i; simp
                  rw [hfilt, Finset.prod_image (fun m1 _ m2 _ h => hInj h)]
                  refine Finset.prod_congr rfl fun m _ => ?_
                  have hex : ∃ m' : Fin k, wL m' = wL m := ⟨m, rfl⟩
                  have hch : Classical.choose hex = m := hInj (Classical.choose_spec hex)
                  simp only [hex, ↓reduceDIte, hch, hCL m, ↓reduceIte]
                · refine Finset.prod_congr rfl fun i hi => ?_
                  have hnot : ¬ ∃ m : Fin k, wL m = i := by
                    intro ⟨m, hm⟩
                    exact (Finset.mem_filter.mp hi).2
                      (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, hm⟩)
                  simp only [hnot, ↓reduceDIte]
              rw [hpart]
              have hros : ∀ s : Fin (T + 1), ω.roster s.castSucc = ωP.roster s := by
                intro s
                refine Fin.cases ?_ ?_ s
                · rfl
                · intro r
                  change ω.roster r.castSucc.succ = ωP.roster r.succ
                  unfold GenHistory.roster
                  rw [Fin.cases_succ, Fin.cases_succ]
                  funext i
                  simp [ω, eH]
              have hrosL : ω.roster (Fin.last (T + 1)) = fun i => (gL i).2 := by
                change ω.roster (Fin.last T).succ = fun i => (gL i).2
                unfold GenHistory.roster
                rw [Fin.cases_succ]
                funext i
                simp [ω, eH]
              have hhL : hBack M.K hEnd (Fin.last (T + 1)) = hEnd := by
                funext x; exact hBack_last M.K hEnd x
              have hhP : ∀ s : Fin (T + 1), hBack M.K hEnd s.castSucc = hBack MPrev.K hPrevEnd s :=
                fun s => by funext x; simp [hBack, MPrev, hPrevEnd]
              have hh0 : hBack M.K hEnd 0 = hBack MPrev.K hPrevEnd 0 := by
                simpa [Fin.castSucc_zero] using hhP 0
              have hw0 : w 0 = wP 0 := by
                simpa [Fin.castSucc_zero] using hwC_eq 0
              have hnu : founderHarmonicMean M hEnd ω = founderHarmonicMean MPrev hPrevEnd ωP := by
                unfold founderHarmonicMean
                rw [hh0]
                rfl
              have hprev_prod :
                  (∏ s : Fin T,
                    ((M.N s.castSucc.succ : ℝ) ^ k)⁻¹ *
                    (∏ m : Fin k,
                      M.K s.castSucc (ω.roster s.castSucc.castSucc (w s.castSucc.castSucc m))
                          (ω.roster s.castSucc.succ (w s.castSucc.succ m)) *
                        hBack M.K hEnd s.castSucc.succ
                          (ω.roster s.castSucc.succ (w s.castSucc.succ m)) /
                        hBack M.K hEnd s.castSucc.castSucc
                          (ω.roster s.castSucc.castSucc (w s.castSucc.castSucc m))) *
                    (∏ i ∈ Finset.univ.filter
                        (fun i => i ∉ Finset.image (w s.castSucc.succ) Finset.univ),
                      a3StepMass M s.castSucc (ω.roster s.castSucc.castSucc)
                        (ω.gen s.castSucc i))) =
                  ∏ s : Fin T,
                    ((MPrev.N s.succ : ℝ) ^ k)⁻¹ *
                    (∏ m : Fin k,
                      MPrev.K s (ωP.roster s.castSucc (wP s.castSucc m))
                          (ωP.roster s.succ (wP s.succ m)) *
                        hBack MPrev.K hPrevEnd s.succ (ωP.roster s.succ (wP s.succ m)) /
                        hBack MPrev.K hPrevEnd s.castSucc
                          (ωP.roster s.castSucc (wP s.castSucc m))) *
                    (∏ i ∈ Finset.univ.filter
                        (fun i => i ∉ Finset.image (wP s.succ) Finset.univ),
                      a3StepMass MPrev s (ωP.roster s.castSucc) (ωP.gen s i)) := by
                refine Finset.prod_congr rfl fun s _ => ?_
                have hgen_s : ω.gen s.castSucc = ωP.gen s := by
                  simp [ω, eH]
                change ((MPrev.N s.succ : ℝ) ^ k)⁻¹ *
                  (∏ m : Fin k,
                    MPrev.K s (ω.roster s.castSucc.castSucc (w s.castSucc.castSucc m))
                        (ω.roster s.succ.castSucc (w s.succ.castSucc m)) *
                      hBack M.K hEnd s.succ.castSucc
                        (ω.roster s.succ.castSucc (w s.succ.castSucc m)) /
                      hBack M.K hEnd s.castSucc.castSucc
                        (ω.roster s.castSucc.castSucc (w s.castSucc.castSucc m))) *
                  (∏ i ∈ Finset.univ.filter
                      (fun i => i ∉ Finset.image (w s.succ.castSucc) Finset.univ),
                    a3StepMass M s.castSucc (ω.roster s.castSucc.castSucc)
                      (ω.gen s.castSucc i)) = _
                rw [hros s.castSucc, hros s.succ, hwC_eq s.castSucc, hwC_eq s.succ,
                  hhP s.castSucc, hhP s.succ, hgen_s]
                rfl
              rw [hprev_prod, hnu]
              have hlast_eq :
                  ((M.N (Fin.last T).succ : ℝ) ^ k)⁻¹ *
                  (∏ m : Fin k,
                    M.K (Fin.last T) (ω.roster (Fin.last T).castSucc (w (Fin.last T).castSucc m))
                        (ω.roster (Fin.last T).succ (w (Fin.last T).succ m)) *
                      hBack M.K hEnd (Fin.last T).succ
                        (ω.roster (Fin.last T).succ (w (Fin.last T).succ m)) /
                      hBack M.K hEnd (Fin.last T).castSucc
                        (ω.roster (Fin.last T).castSucc (w (Fin.last T).castSucc m))) *
                  (∏ i ∈ Finset.univ.filter
                      (fun i => i ∉ Finset.image (w (Fin.last T).succ) Finset.univ),
                    a3StepMass M (Fin.last T) (ω.roster (Fin.last T).castSucc)
                      (ω.gen (Fin.last T) i)) =
                  ((M.N (Fin.last (T + 1)) : ℝ) ^ k)⁻¹ *
                  (∏ m : Fin k,
                    M.K (Fin.last T) (ωP.roster (Fin.last T) (wP (Fin.last T) m)) (gL (wL m)).2 *
                      hEnd (gL (wL m)).2 /
                      hPrevEnd (ωP.roster (Fin.last T) (wP (Fin.last T) m))) *
                  (∏ i ∈ Finset.univ.filter (fun i => i ∉ Finset.image wL Finset.univ),
                    a3StepMass M (Fin.last T) (ωP.roster (Fin.last T)) (gL i)) := by
                have hgenL : ω.gen (Fin.last T) = gL := by simp [ω, eH]
                change ((M.N (Fin.last (T + 1)) : ℝ) ^ k)⁻¹ *
                  (∏ m : Fin k,
                    M.K (Fin.last T) (ω.roster (Fin.last T).castSucc (w (Fin.last T).castSucc m))
                        (ω.roster (Fin.last (T + 1)) (w (Fin.last (T + 1)) m)) *
                      hBack M.K hEnd (Fin.last (T + 1))
                        (ω.roster (Fin.last (T + 1)) (w (Fin.last (T + 1)) m)) /
                      hBack M.K hEnd (Fin.last T).castSucc
                        (ω.roster (Fin.last T).castSucc (w (Fin.last T).castSucc m))) *
                  (∏ i ∈ Finset.univ.filter
                      (fun i => i ∉ Finset.image (w (Fin.last (T + 1))) Finset.univ),
                    a3StepMass M (Fin.last T) (ω.roster (Fin.last T).castSucc)
                      (ω.gen (Fin.last T) i)) = _
                rw [hros (Fin.last T), hrosL, hwL_eq, hwC_eq (Fin.last T), hhL,
                  hhP (Fin.last T), hgenL]
                simp_rw [hBack_last]
              rw [hlast_eq]
              have hf0 : ω.founders = ωP.founders := rfl
              have hN0_eq : (M.N 0 : ℝ) = (MPrev.N 0 : ℝ) := by simp [MPrev]
              have hmu0_eq : M.μ0.mass ωP.founders = MPrev.μ0.mass ωP.founders := rfl
              rw [hf0, hw0, hh0, hN0_eq, hmu0_eq]
              ring
            · have hnotC : ¬ (isDistinctSpines w ∧ isConsistent ω w) :=
                fun h => hCL (hC_iff.mp h.2).2
              unfold spineQLawAux
              simp only [hnotC, hPC, ↓reduceIte]
              push Not at hCL
              rcases hCL with ⟨m0, hm0⟩
              have hprod0 :
                  (∏ i : Fin (M.N (Fin.last (T + 1))),
                    if hi : ∃ m : Fin k, wL m = i then
                      let m := Classical.choose hi
                      if (gL i).1 = wP (Fin.last T) m then
                        M.K (Fin.last T) (ωP.roster (Fin.last T) (wP (Fin.last T) m)) (gL i).2 *
                          hEnd (gL i).2 / hPrevEnd (ωP.roster (Fin.last T) (wP (Fin.last T) m))
                      else 0
                    else
                      a3StepMass M (Fin.last T) (ωP.roster (Fin.last T)) (gL i)) = 0 := by
                refine Finset.prod_eq_zero (Finset.mem_univ (wL m0)) ?_
                have hex : ∃ m : Fin k, wL m = wL m0 := ⟨m0, rfl⟩
                have hch : Classical.choose hex = m0 := hInj (Classical.choose_spec hex)
                simp only [hex, ↓reduceDIte, hch, hm0, ↓reduceIte]
              rw [hprod0, mul_zero]
          · have hnotPC : ¬ (isDistinctSpines w ∧ isConsistent ω w) := by
              intro ⟨hD, hC⟩
              exact hPC ⟨(hD_iff.mp hD).1, (hC_iff.mp hC).1⟩
            unfold spineQLawAux
            simp only [hnotPC, hPC, ↓reduceIte]
            ring
        · have hnotD : ¬ (isDistinctSpines w ∧ isConsistent ω w) :=
            fun h => hInj (hD_iff.mp h.1).2
          unfold spineQLawAux
          simp only [hnotD, hInj, ↓reduceIte]
      simp_rw [hfactor]
      have hsum_wL : ∀ wL : Fin k → Fin (M.N (Fin.last (T + 1))),
          (∑ gL : Fin (M.N (Fin.last (T + 1))) → Fin (M.N (Fin.last T).castSucc) × E,
            if Function.Injective wL then
              spineQLawAux MPrev hPrevEnd k ωP wP *
                ((M.N (Fin.last (T + 1)) : ℝ) ^ k)⁻¹ *
                (∏ i : Fin (M.N (Fin.last (T + 1))),
                  if hi : ∃ m : Fin k, wL m = i then
                    let m := Classical.choose hi
                    if (gL i).1 = wP (Fin.last T) m then
                      M.K (Fin.last T) (ωP.roster (Fin.last T) (wP (Fin.last T) m)) (gL i).2 *
                        hEnd (gL i).2 / hPrevEnd (ωP.roster (Fin.last T) (wP (Fin.last T) m))
                    else 0
                  else
                    a3StepMass M (Fin.last T) (ωP.roster (Fin.last T)) (gL i))
            else 0) =
          if Function.Injective wL then
            spineQLawAux MPrev hPrevEnd k ωP wP * ((M.N (Fin.last (T + 1)) : ℝ) ^ k)⁻¹
          else 0 := by
        intro wL
        by_cases hInj : Function.Injective wL
        · simp only [hInj, ↓reduceIte, ← Finset.mul_sum]
          rw [← Fintype.prod_sum (fun (i : Fin (M.N (Fin.last (T + 1))))
              (jy : Fin (M.N (Fin.last T).castSucc) × E) =>
            if hi : ∃ m : Fin k, wL m = i then
              let m := Classical.choose hi
              if jy.1 = wP (Fin.last T) m then
                M.K (Fin.last T) (ωP.roster (Fin.last T) (wP (Fin.last T) m)) jy.2 *
                  hEnd jy.2 / hPrevEnd (ωP.roster (Fin.last T) (wP (Fin.last T) m))
              else 0
            else
              a3StepMass M (Fin.last T) (ωP.roster (Fin.last T)) jy)]
          have hprod1 : (∏ i : Fin (M.N (Fin.last (T + 1))),
              ∑ jy : Fin (M.N (Fin.last T).castSucc) × E,
                if hi : ∃ m : Fin k, wL m = i then
                  let m := Classical.choose hi
                  if jy.1 = wP (Fin.last T) m then
                    M.K (Fin.last T) (ωP.roster (Fin.last T) (wP (Fin.last T) m)) jy.2 *
                      hEnd jy.2 / hPrevEnd (ωP.roster (Fin.last T) (wP (Fin.last T) m))
                  else 0
                else
                  a3StepMass M (Fin.last T) (ωP.roster (Fin.last T)) jy) = 1 := by
            refine Finset.prod_eq_one fun i _ => ?_
            by_cases hi : ∃ m : Fin k, wL m = i
            · simp only [hi, ↓reduceDIte]
              rw [Fintype.sum_prod_type]
              rw [Finset.sum_eq_single (wP (Fin.last T) (Classical.choose hi))]
              · simp only [↓reduceIte]
                rw [← Finset.sum_div]
                exact div_self (hhPrevEnd _).ne'
              · intro j _ hne
                simp only [hne, ↓reduceIte, Finset.sum_const_zero]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            · simp only [hi, ↓reduceDIte]
              rw [Fintype.sum_prod_type]
              unfold a3StepMass
              simp_rw [← Finset.sum_div]
              have hne : Nonempty (Fin (M.N (Fin.last T).castSucc)) :=
                ⟨⟨0, M.N_pos (Fin.last T).castSucc⟩⟩
              have hpos : 0 < ∑ j : Fin (M.N (Fin.last T).castSucc),
                  ∑ y : E, M.K (Fin.last T) (ωP.roster (Fin.last T) j) y :=
                Finset.sum_pos (fun j _ => M.K_sum_pos (Fin.last T) _) Finset.univ_nonempty
              exact div_self hpos.ne'
          rw [hprod1, mul_one]
        · simp [hInj]
      simp_rw [hsum_wL]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_injective_fin]
      ring
    simp_rw [hinner]
    have hpull : (∑ ωP : GenHistory E T MPrev.N, ∑ wP : SpineWord MPrev.N k,
        spineQLawAux MPrev hPrevEnd k ωP wP *
          (((M.N (Fin.last (T + 1))).descFactorial k : ℝ) /
            (M.N (Fin.last (T + 1)) : ℝ) ^ k)) =
      (∑ ωP : GenHistory E T MPrev.N, ∑ wP : SpineWord MPrev.N k,
        spineQLawAux MPrev hPrevEnd k ωP wP) *
        (((M.N (Fin.last (T + 1))).descFactorial k : ℝ) /
          (M.N (Fin.last (T + 1)) : ℝ) ^ k) := by
      simp_rw [← Finset.sum_mul]
    rw [hpull, spineQLawAux_total_mass MPrev hPrevEnd hhPrevEnd k, Fin.prod_univ_castSucc]
    rfl

theorem finite_spine_total_mass {E : Type} [Fintype E] [DecidableEq E] {T : ℕ}
    (M : A3Model E T) (k : ℕ) :
    ∑ ω : GenHistory E T M.N, ∑ w : SpineWord M.N k, spineQLaw M k ω w =
      ∏ t : Fin T, ((M.N t.succ).descFactorial k : ℝ) / (M.N t.succ : ℝ) ^ k :=
  spineQLawAux_total_mass M (fun _ => 1) (fun _ => zero_lt_one) k

theorem many_to_one_identity {E : Type} [Fintype E] [DecidableEq E] {T : ℕ}
    (M : A3Model E T) (Ψ : GenHistory E T M.N → SpineWord M.N 1 → ℝ) :
    ∑ ω : GenHistory E T M.N,
        genPathMass M ω *
          (∑ ℓ : Fin (M.N (Fin.last T)), Ψ ω (ancestorWord ω (fun _ => ℓ))) =
      (M.N (Fin.last T) : ℝ) *
        ∑ ω : GenHistory E T M.N, ∑ w : SpineWord M.N 1,
          spineQLaw M 1 ω w * (Ψ ω w * (spineZeta M ω)⁻¹) := by
  classical
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hNT0 : (M.N (Fin.last T) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M.N_pos (Fin.last T)).ne'
  have hz0 : spineZeta M ω ≠ 0 := (spineZeta_pos M ω).ne'
  have hterm : ∀ w : SpineWord M.N 1,
      spineQLaw M 1 ω w * (Ψ ω w * (spineZeta M ω)⁻¹) =
        if isConsistent ω w then
          genPathMass M ω * (M.N (Fin.last T) : ℝ)⁻¹ * Ψ ω w
        else 0 := by
    intro w
    rw [finite_spine_many_to_few M 1 ω w]
    have hD : isDistinctSpines w := fun t a b _ => Subsingleton.elim a b
    simp only [hD, ↓reduceIte, pow_one, mul_one, spinePLaw]
    by_cases hC : isConsistent ω w
    · simp only [hC, ↓reduceIte]
      field_simp [hz0]
    · simp [hC]
  simp_rw [hterm]
  have hsumW :
      (∑ w : SpineWord M.N 1,
        if isConsistent ω w then
          genPathMass M ω * (M.N (Fin.last T) : ℝ)⁻¹ * Ψ ω w
        else 0) =
      ∑ ℓ : Fin (M.N (Fin.last T)),
        genPathMass M ω * (M.N (Fin.last T) : ℝ)⁻¹ *
          Ψ ω (ancestorWord ω (fun _ => ℓ)) := by
    have hfilt :
        (Finset.univ.filter (fun w : SpineWord M.N 1 => isConsistent ω w)) =
          Finset.image (fun ℓ : Fin (M.N (Fin.last T)) => ancestorWord ω (fun _ => ℓ))
            Finset.univ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hC
        refine ⟨w (Fin.last T) 0, ?_⟩
        have heq := (isConsistent_iff_eq_ancestorWord ω w).mp hC
        have hconst : (fun _ : Fin 1 => w (Fin.last T) 0) = w (Fin.last T) := by
          funext m; rw [Subsingleton.elim m 0]
        rw [hconst]
        exact heq.symm
      · rintro ⟨ℓ, rfl⟩
        exact (isConsistent_iff_eq_ancestorWord ω _).mpr (by
          funext t m
          simp only [ancestorWord, ancestorAt_last])
    rw [← Finset.sum_filter, hfilt]
    rw [Finset.sum_image]
    intro ℓ1 _ ℓ2 _ heq
    have hlast := congrFun (congrFun heq (Fin.last T)) 0
    simpa [ancestorWord, ancestorAt_last] using hlast
  rw [hsumW]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  field_simp [hNT0]

end Rhone.Statistics.FiniteHistory
