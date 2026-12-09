/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.FiniteDivergence.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Finite-horizon discrete generative core for population genetics -/

@[expose] public section

namespace Rhone.Statistics.FiniteHistory

open Finset Rhone.Probability.FiniteDivergence
open scoped BigOperators

noncomputable def indepGenLaw {n : ℕ} {C : Type*} [Fintype C]
    (q : Fin n → FiniteLaw C) : FiniteLaw (Fin n → C) where
  mass g := ∏ i : Fin n, (q i).mass (g i)
  nonneg g := Finset.prod_nonneg fun i _ => (q i).nonneg (g i)
  total := by
    classical
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => (q i).total

def stepWeight {n : ℕ} {C : Type*} (f : Fin n → C → ℝ) (g : Fin n → C) : ℝ :=
  ∏ i : Fin n, f i (g i)

noncomputable def stepNormalizer {n : ℕ} {C : Type*} [Fintype C]
    (k0 : FiniteLaw (Fin n → C)) (f : Fin n → C → ℝ) : ℝ :=
  ∑ g : Fin n → C, stepWeight f g * k0.mass g

theorem stepWeight_nonneg {n : ℕ} {C : Type*} (f : Fin n → C → ℝ)
    (hf : ∀ i c, 0 ≤ f i c) (g : Fin n → C) : 0 ≤ stepWeight f g :=
  Finset.prod_nonneg fun i _ => hf i (g i)

theorem stepWeight_pos {n : ℕ} {C : Type*} (f : Fin n → C → ℝ)
    (hf : ∀ i c, 0 < f i c) (g : Fin n → C) : 0 < stepWeight f g :=
  Finset.prod_pos fun i _ => hf i (g i)

theorem stepNormalizer_indep_eq_prod {n : ℕ} {C : Type*} [Fintype C]
    (q : Fin n → FiniteLaw C) (f : Fin n → C → ℝ) :
    stepNormalizer (indepGenLaw q) f =
      ∏ i : Fin n, ∑ c : C, f i c * (q i).mass c := by
  classical
  unfold stepNormalizer stepWeight indepGenLaw
  dsimp only
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i c => f i c * (q i).mass c)).symm

theorem marginalNormalizer_pos {n : ℕ} {C : Type*} [Fintype C]
    (q : Fin n → FiniteLaw C) (f : Fin n → C → ℝ)
    (hf : ∀ i c, 0 ≤ f i c) (hZ : 0 < stepNormalizer (indepGenLaw q) f) (i : Fin n) :
    0 < ∑ c : C, f i c * (q i).mass c := by
  have hnn : ∀ j : Fin n, 0 ≤ ∑ c : C, f j c * (q j).mass c := fun j =>
    Finset.sum_nonneg fun c _ => mul_nonneg (hf j c) ((q j).nonneg c)
  have hprod : 0 < ∏ j : Fin n, ∑ c : C, f j c * (q j).mass c := by
    rwa [← stepNormalizer_indep_eq_prod]
  rcases (hnn i).lt_or_eq with hpos | hzero
  · exact hpos
  · exfalso
    have hpeq : (∏ j : Fin n, ∑ c : C, f j c * (q j).mass c) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero.symm
    linarith

noncomputable def tiltedKernel {n : ℕ} {C : Type*} [Fintype C]
    (k0 : FiniteLaw (Fin n → C)) (f : Fin n → C → ℝ)
    (hf : ∀ i c, 0 ≤ f i c) (hZ : 0 < stepNormalizer k0 f) :
    FiniteLaw (Fin n → C) where
  mass g := (stepWeight f g / stepNormalizer k0 f) * k0.mass g
  nonneg g := mul_nonneg (div_nonneg (stepWeight_nonneg f hf g) hZ.le) (k0.nonneg g)
  total := by
    have hrew : ∀ g : Fin n → C,
        (stepWeight f g / stepNormalizer k0 f) * k0.mass g =
          (stepWeight f g * k0.mass g) * (stepNormalizer k0 f)⁻¹ := fun g => by ring
    simp_rw [hrew]
    rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ hZ.ne'

noncomputable def tiltedMarginalLaw {n : ℕ} {C : Type*} [Fintype C]
    (q : Fin n → FiniteLaw C) (f : Fin n → C → ℝ)
    (hf : ∀ i c, 0 ≤ f i c) (hZ : 0 < stepNormalizer (indepGenLaw q) f)
    (i : Fin n) : FiniteLaw C where
  mass c := f i c * (q i).mass c / ∑ c' : C, f i c' * (q i).mass c'
  nonneg c := div_nonneg (mul_nonneg (hf i c) ((q i).nonneg c))
    (marginalNormalizer_pos q f hf hZ i).le
  total := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ (marginalNormalizer_pos q f hf hZ i).ne'

theorem tiltedKernel_indep_eq_indep {n : ℕ} {C : Type*} [Fintype C]
    (q : Fin n → FiniteLaw C) (f : Fin n → C → ℝ)
    (hf : ∀ i c, 0 ≤ f i c) (hZ : 0 < stepNormalizer (indepGenLaw q) f) :
    tiltedKernel (indepGenLaw q) f hf hZ =
      indepGenLaw (tiltedMarginalLaw q f hf hZ) := by
  apply finiteLaw_ext
  intro g
  change (stepWeight f g / stepNormalizer (indepGenLaw q) f) * (indepGenLaw q).mass g =
    ∏ i : Fin n, (f i (g i) * (q i).mass (g i) / ∑ c' : C, f i c' * (q i).mass c')
  rw [stepNormalizer_indep_eq_prod, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  change (stepWeight f g / ∏ i : Fin n, ∑ c : C, f i c * (q i).mass c) *
      (∏ i : Fin n, (q i).mass (g i)) = _
  unfold stepWeight
  ring

theorem productTilt_iff_indep_dominated {n : ℕ} {C : Type*} [Fintype C]
    (q : Fin n → FiniteLaw C) (kθ : FiniteLaw (Fin n → C)) :
    (∃ f : Fin n → C → ℝ, (∀ i c, 0 ≤ f i c) ∧
        0 < stepNormalizer (indepGenLaw q) f ∧
        ∀ g, kθ.mass g =
          (stepWeight f g / stepNormalizer (indepGenLaw q) f) *
            (indepGenLaw q).mass g) ↔
    (∃ qθ : Fin n → FiniteLaw C,
        (∀ i, AbsCont (qθ i) (q i)) ∧
        ∀ g, kθ.mass g = (indepGenLaw qθ).mass g) := by
  classical
  constructor
  · rintro ⟨f, hf, hZ, hk⟩
    refine ⟨tiltedMarginalLaw q f hf hZ, ?_, ?_⟩
    · intro i c hq0
      change f i c * (q i).mass c / ∑ c' : C, f i c' * (q i).mass c' = 0
      simp [hq0]
    · intro g
      have heq := congrArg (fun l => l.mass g) (tiltedKernel_indep_eq_indep q f hf hZ)
      rw [hk g]
      exact heq
  · rintro ⟨qθ, hdom, hk⟩
    let f : Fin n → C → ℝ := fun i c =>
      if (q i).mass c = 0 then 0 else (qθ i).mass c / (q i).mass c
    have hf : ∀ i c, 0 ≤ f i c := by
      intro i c
      dsimp only [f]
      split_ifs
      · exact le_rfl
      · exact div_nonneg ((qθ i).nonneg c) ((q i).nonneg c)
    have hmul : ∀ i c, f i c * (q i).mass c = (qθ i).mass c := by
      intro i c
      dsimp only [f]
      by_cases hq0 : (q i).mass c = 0
      · simp [hq0, hdom i c hq0]
      · simp [hq0, div_mul_cancel₀ _ hq0]
    have hZeq : stepNormalizer (indepGenLaw q) f = 1 := by
      rw [stepNormalizer_indep_eq_prod]
      exact Finset.prod_eq_one fun i _ => by simp_rw [hmul i]; exact (qθ i).total
    refine ⟨f, hf, by linarith, fun g => ?_⟩
    rw [hZeq, div_one, hk g]
    unfold stepWeight indepGenLaw
    dsimp only
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (hmul i (g i)).symm

theorem stepRatio_condMean_one {n : ℕ} {C : Type*} [Fintype C]
    (k0 : FiniteLaw (Fin n → C)) (f : Fin n → C → ℝ)
    (hZ : 0 < stepNormalizer k0 f) :
    ∑ g : Fin n → C, (stepWeight f g / stepNormalizer k0 f) * k0.mass g = 1 := by
  have hrew : ∀ g : Fin n → C,
      (stepWeight f g / stepNormalizer k0 f) * k0.mass g =
        (stepWeight f g * k0.mass g) * (stepNormalizer k0 f)⁻¹ := fun g => by ring
  simp_rw [hrew]
  rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ hZ.ne'

structure BaseModel (Θ : Type) where
  X0 : Type
  [fintypeX0 : Fintype X0]
  [decEqX0 : DecidableEq X0]
  μ0 : FiniteLaw X0

structure StepKernel (Θ : Type) (H : Type) [Fintype H] [DecidableEq H] where
  Rec : Type
  [fintypeRec : Fintype Rec]
  [decEqRec : DecidableEq Rec]
  census : H → ℕ
  neutralNewborn : ∀ h : H, Fin (census h) → FiniteLaw Rec
  weight : Θ → ∀ h : H, Fin (census h) → Rec → ℝ
  weight_nonneg : ∀ θ h i c, 0 ≤ weight θ h i c
  normalizer_pos : ∀ θ h,
    0 < stepNormalizer (indepGenLaw (neutralNewborn h)) (weight θ h)

attribute [instance] BaseModel.fintypeX0 BaseModel.decEqX0
attribute [instance] StepKernel.fintypeRec StepKernel.decEqRec

structure ModelLevel (Θ : Type) where
  Model : Type 1
  Hist : Model → Type
  fintypeHist : ∀ M, Fintype (Hist M)
  decEqHist : ∀ M, DecidableEq (Hist M)

def baseModelLevel (Θ : Type) : ModelLevel Θ where
  Model := BaseModel Θ
  Hist := fun M => M.X0
  fintypeHist := fun M => M.fintypeX0
  decEqHist := fun M => M.decEqX0

def stepModelLevel {Θ : Type} (L : ModelLevel Θ) : ModelLevel Θ where
  Model := Σ' (prev : L.Model),
    @StepKernel Θ (L.Hist prev) (L.fintypeHist prev) (L.decEqHist prev)
  Hist := fun ⟨prev, step⟩ =>
    letI : Fintype (L.Hist prev) := L.fintypeHist prev
    letI : DecidableEq (L.Hist prev) := L.decEqHist prev
    Σ h : L.Hist prev, Fin (step.census h) → step.Rec
  fintypeHist := fun ⟨prev, _step⟩ =>
    letI : Fintype (L.Hist prev) := L.fintypeHist prev
    letI : DecidableEq (L.Hist prev) := L.decEqHist prev
    inferInstance
  decEqHist := fun ⟨prev, _step⟩ =>
    letI : Fintype (L.Hist prev) := L.fintypeHist prev
    letI : DecidableEq (L.Hist prev) := L.decEqHist prev
    inferInstance

def modelLevel (Θ : Type) : ℕ → ModelLevel Θ
  | 0 => baseModelLevel Θ
  | t + 1 => stepModelLevel (modelLevel Θ t)

abbrev FiniteHistoryModel (Θ : Type) (T : ℕ) : Type 1 := (modelLevel Θ T).Model

abbrev Hist {Θ : Type} {T : ℕ} (M : FiniteHistoryModel Θ T) : Type :=
  (modelLevel Θ T).Hist M

instance instFintypeHist {Θ : Type} {T : ℕ} (M : FiniteHistoryModel Θ T) : Fintype (Hist M) :=
  (modelLevel Θ T).fintypeHist M

instance instDecidableEqHist {Θ : Type} {T : ℕ} (M : FiniteHistoryModel Θ T) :
    DecidableEq (Hist M) :=
  (modelLevel Θ T).decEqHist M

def FiniteHistoryModel.snoc {Θ : Type} {T : ℕ}
    (prev : FiniteHistoryModel Θ T) (step : StepKernel Θ (Hist prev)) :
    FiniteHistoryModel Θ (T + 1) :=
  ⟨prev, step⟩

noncomputable def StepKernel.k0 {Θ H : Type} [Fintype H] [DecidableEq H]
    (step : StepKernel Θ H) (h : H) : FiniteLaw (Fin (step.census h) → step.Rec) :=
  indepGenLaw (step.neutralNewborn h)

noncomputable def StepKernel.kθ {Θ H : Type} [Fintype H] [DecidableEq H]
    (step : StepKernel Θ H) (θ : Θ) (h : H) : FiniteLaw (Fin (step.census h) → step.Rec) :=
  tiltedKernel (step.k0 h) (step.weight θ h) (step.weight_nonneg θ h) (step.normalizer_pos θ h)

noncomputable def StepKernel.stepRatio {Θ H : Type} [Fintype H] [DecidableEq H]
    (step : StepKernel Θ H) (θ : Θ) (h : H) (g : Fin (step.census h) → step.Rec) : ℝ :=
  stepWeight (step.weight θ h) g / stepNormalizer (step.k0 h) (step.weight θ h)

noncomputable def extendLaw {H : Type} [Fintype H] {F : H → Type} [∀ h, Fintype (F h)]
    (p : FiniteLaw H) (K : ∀ h : H, FiniteLaw (F h)) : FiniteLaw (Σ h : H, F h) where
  mass ω := p.mass ω.1 * (K ω.1).mass ω.2
  nonneg ω := mul_nonneg (p.nonneg ω.1) ((K ω.1).nonneg ω.2)
  total := by
    rw [Fintype.sum_sigma]
    have hinner : ∀ h : H, (∑ g : F h, p.mass h * (K h).mass g) = p.mass h := fun h => by
      rw [← Finset.mul_sum, (K h).total, mul_one]
    simp_rw [hinner]
    exact p.total

noncomputable def pathLaw0 {Θ : Type} : ∀ {T : ℕ} (M : FiniteHistoryModel Θ T),
    FiniteLaw (Hist M)
  | 0, M => M.μ0
  | _ + 1, ⟨prev, step⟩ => extendLaw (pathLaw0 prev) step.k0

noncomputable def pathLawθ {Θ : Type} : ∀ {T : ℕ} (M : FiniteHistoryModel Θ T) (_θ : Θ),
    FiniteLaw (Hist M)
  | 0, M, _ => M.μ0
  | _ + 1, ⟨prev, step⟩, θ => extendLaw (pathLawθ prev θ) (step.kθ θ)

noncomputable def likelihoodRatio {Θ : Type} :
    ∀ {T : ℕ} (M : FiniteHistoryModel Θ T) (_θ : Θ), Hist M → ℝ
  | 0, _, _, _ => 1
  | _ + 1, ⟨prev, step⟩, θ, ⟨h, g⟩ =>
    likelihoodRatio prev θ h * step.stepRatio θ h g

def prefixModel {Θ : Type} {t : ℕ} :
    ∀ {k : ℕ}, FiniteHistoryModel Θ (t + k) → FiniteHistoryModel Θ t
  | 0, M => M
  | _ + 1, ⟨prev, _⟩ => prefixModel prev

def prefixHist {Θ : Type} {t : ℕ} :
    ∀ {k : ℕ} (M : FiniteHistoryModel Θ (t + k)), Hist M → Hist (prefixModel M)
  | 0, _, ω => ω
  | _ + 1, ⟨prev, _⟩, ⟨h, _⟩ => prefixHist prev h

noncomputable def stepRatioAt {Θ : Type} :
    ∀ {T : ℕ} (M : FiniteHistoryModel Θ T) (_s : Fin T) (_θ : Θ), Hist M → ℝ
  | 0, _, s, _, _ => Fin.elim0 s
  | _ + 1, ⟨prev, step⟩, s, θ, ⟨h, g⟩ =>
    Fin.lastCases (step.stepRatio θ h g) (fun s' => stepRatioAt prev s' θ h) s

theorem likelihoodRatio_eq_prod {Θ : Type} :
    ∀ {T : ℕ} (M : FiniteHistoryModel Θ T) (θ : Θ) (ω : Hist M),
      likelihoodRatio M θ ω = ∏ s : Fin T, stepRatioAt M s θ ω
  | 0, _, _, _ => by simp [likelihoodRatio]
  | T + 1, ⟨prev, step⟩, θ, ⟨h, g⟩ => by
    rw [Fin.prod_univ_castSucc]
    simp only [likelihoodRatio, stepRatioAt, Fin.lastCases_last, Fin.lastCases_castSucc]
    rw [likelihoodRatio_eq_prod prev θ h]

theorem likelihoodRatio_nonneg {Θ : Type} :
    ∀ {T : ℕ} (M : FiniteHistoryModel Θ T) (θ : Θ) (ω : Hist M),
      0 ≤ likelihoodRatio M θ ω
  | 0, _, _, _ => zero_le_one
  | _ + 1, ⟨prev, step⟩, θ, ⟨h, g⟩ =>
    mul_nonneg (likelihoodRatio_nonneg prev θ h)
      (div_nonneg (stepWeight_nonneg _ (step.weight_nonneg θ h) g)
        (step.normalizer_pos θ h).le)

theorem likelihoodRatio_density {Θ : Type} :
    ∀ {T : ℕ} (M : FiniteHistoryModel Θ T) (θ : Θ) (ω : Hist M),
      (pathLawθ M θ).mass ω = likelihoodRatio M θ ω * (pathLaw0 M).mass ω
  | 0, M, _, ω => by
    change (pathLaw0 M).mass ω = 1 * (pathLaw0 M).mass ω
    ring
  | _ + 1, ⟨prev, step⟩, θ, ⟨h, g⟩ => by
    change (pathLawθ prev θ).mass h *
        ((stepWeight (step.weight θ h) g /
          stepNormalizer (step.k0 h) (step.weight θ h)) * (step.k0 h).mass g) =
      (likelihoodRatio prev θ h *
        (stepWeight (step.weight θ h) g /
          stepNormalizer (step.k0 h) (step.weight θ h))) *
        ((pathLaw0 prev).mass h * (step.k0 h).mass g)
    rw [likelihoodRatio_density prev θ h]
    ring

theorem likelihoodRatio_martingale {Θ : Type} {T : ℕ}
    (prev : FiniteHistoryModel Θ T) (step : StepKernel Θ (Hist prev))
    (θ : Θ) (φ : Hist prev → ℝ) :
    ∑ ω : Hist (prev.snoc step),
        (pathLaw0 (prev.snoc step)).mass ω *
          (φ ω.1 * likelihoodRatio (prev.snoc step) θ ω) =
      ∑ h : Hist prev,
        (pathLaw0 prev).mass h * (φ h * likelihoodRatio prev θ h) := by
  change ∑ ω : Σ h : Hist prev, Fin (step.census h) → step.Rec,
      ((pathLaw0 prev).mass ω.1 * (step.k0 ω.1).mass ω.2) *
        (φ ω.1 * (likelihoodRatio prev θ ω.1 * step.stepRatio θ ω.1 ω.2)) = _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hfactor : ∀ g : Fin (step.census h) → step.Rec,
      ((pathLaw0 prev).mass h * (step.k0 h).mass g) *
        (φ h * (likelihoodRatio prev θ h * step.stepRatio θ h g)) =
      ((pathLaw0 prev).mass h * (φ h * likelihoodRatio prev θ h)) *
        (step.stepRatio θ h g * (step.k0 h).mass g) := fun g => by ring
  simp_rw [hfactor, ← Finset.mul_sum]
  unfold StepKernel.stepRatio
  rw [stepRatio_condMean_one (step.k0 h) (step.weight θ h) (step.normalizer_pos θ h), mul_one]

theorem likelihoodRatio_martingale_add {Θ : Type} {t : ℕ} :
    ∀ {k : ℕ} (M : FiniteHistoryModel Θ (t + k)) (θ : Θ)
      (φ : Hist (prefixModel M) → ℝ),
      ∑ ω : Hist M, (pathLaw0 M).mass ω *
          (φ (prefixHist M ω) * likelihoodRatio M θ ω) =
        ∑ h : Hist (prefixModel M), (pathLaw0 (prefixModel M)).mass h *
          (φ h * likelihoodRatio (prefixModel M) θ h)
  | 0, _, _, _ => rfl
  | _ + 1, ⟨prev, step⟩, θ, φ => by
    have hstep := likelihoodRatio_martingale prev step θ (fun h => φ (prefixHist prev h))
    have hih := likelihoodRatio_martingale_add prev θ φ
    exact hstep.trans hih

theorem likelihoodRatio_mean_one {Θ : Type} {T : ℕ}
    (M : FiniteHistoryModel Θ T) (θ : Θ) :
    ∑ ω : Hist M, (pathLaw0 M).mass ω * likelihoodRatio M θ ω = 1 := by
  have hrew : ∀ ω : Hist M,
      (pathLaw0 M).mass ω * likelihoodRatio M θ ω = (pathLawθ M θ).mass ω := fun ω => by
    rw [likelihoodRatio_density M θ ω, mul_comm]
  simp_rw [hrew]
  exact (pathLawθ M θ).total

structure MarkedBase (Θ Mark : Type) [Fintype Mark] [DecidableEq Mark] where
  X0 : Type
  [fintypeX0 : Fintype X0]
  [decEqX0 : DecidableEq X0]
  μ0Bar : FiniteLaw X0
  N0 : ℕ
  μ0Mark : FiniteLaw (Fin N0 → Mark)

attribute [instance] MarkedBase.fintypeX0 MarkedBase.decEqX0

structure MarkedStep (Θ Mark HBar : Type) [Fintype Mark] [DecidableEq Mark]
    [Fintype HBar] [DecidableEq HBar] (prevCensus : HBar → ℕ) where
  CBar : Type
  [fintypeCBar : Fintype CBar]
  [decEqCBar : DecidableEq CBar]
  census : HBar → ℕ
  link : ∀ hBar : HBar, CBar → Fin (prevCensus hBar)
  qBar : ∀ hBar : HBar, Fin (census hBar) → FiniteLaw CBar
  markMut : Mark → FiniteLaw Mark
  weight : Θ → ∀ hBar : HBar, Fin (census hBar) → CBar → ℝ
  weight_nonneg : ∀ θ hBar i c, 0 ≤ weight θ hBar i c
  normalizer_pos : ∀ θ hBar,
    0 < stepNormalizer (indepGenLaw (qBar hBar)) (weight θ hBar)

attribute [instance] MarkedStep.fintypeCBar MarkedStep.decEqCBar

structure MarkedLevel (Θ Mark : Type) [Fintype Mark] [DecidableEq Mark] where
  Model : Type 1
  BarHist : Model → Type
  fintypeBarHist : ∀ M, Fintype (BarHist M)
  decEqBarHist : ∀ M, DecidableEq (BarHist M)
  curCensus : ∀ M, BarHist M → ℕ
  MarkHist : ∀ M, BarHist M → Type
  fintypeMarkHist : ∀ M hBar, Fintype (MarkHist M hBar)
  decEqMarkHist : ∀ M hBar, DecidableEq (MarkHist M hBar)
  lastMarks : ∀ M (hBar : BarHist M), MarkHist M hBar → (Fin (curCensus M hBar) → Mark)

def baseMarkedLevel (Θ Mark : Type) [Fintype Mark] [DecidableEq Mark] :
    MarkedLevel Θ Mark where
  Model := MarkedBase Θ Mark
  BarHist := fun M => M.X0
  fintypeBarHist := fun M => M.fintypeX0
  decEqBarHist := fun M => M.decEqX0
  curCensus := fun M _ => M.N0
  MarkHist := fun M _ => Fin M.N0 → Mark
  fintypeMarkHist := fun _ _ => inferInstance
  decEqMarkHist := fun _ _ => inferInstance
  lastMarks := fun _ _ m => m

def stepMarkedLevel {Θ Mark : Type} [Fintype Mark] [DecidableEq Mark]
    (L : MarkedLevel Θ Mark) : MarkedLevel Θ Mark where
  Model := Σ' (prev : L.Model),
    @MarkedStep Θ Mark (L.BarHist prev) _ _
      (L.fintypeBarHist prev) (L.decEqBarHist prev) (L.curCensus prev)
  BarHist := fun ⟨prev, step⟩ =>
    letI : Fintype (L.BarHist prev) := L.fintypeBarHist prev
    letI : DecidableEq (L.BarHist prev) := L.decEqBarHist prev
    Σ hBar : L.BarHist prev, Fin (step.census hBar) → step.CBar
  fintypeBarHist := fun ⟨prev, _step⟩ =>
    letI : Fintype (L.BarHist prev) := L.fintypeBarHist prev
    letI : DecidableEq (L.BarHist prev) := L.decEqBarHist prev
    inferInstance
  decEqBarHist := fun ⟨prev, _step⟩ =>
    letI : Fintype (L.BarHist prev) := L.fintypeBarHist prev
    letI : DecidableEq (L.BarHist prev) := L.decEqBarHist prev
    inferInstance
  curCensus := fun ⟨prev, step⟩ ⟨hBar, _⟩ =>
    letI : Fintype (L.BarHist prev) := L.fintypeBarHist prev
    letI : DecidableEq (L.BarHist prev) := L.decEqBarHist prev
    step.census hBar
  MarkHist := fun ⟨prev, step⟩ ⟨hBar, _⟩ =>
    letI : Fintype (L.BarHist prev) := L.fintypeBarHist prev
    letI : DecidableEq (L.BarHist prev) := L.decEqBarHist prev
    L.MarkHist prev hBar × (Fin (step.census hBar) → Mark)
  fintypeMarkHist := fun ⟨prev, _step⟩ ⟨hBar, _⟩ =>
    letI : Fintype (L.BarHist prev) := L.fintypeBarHist prev
    letI : DecidableEq (L.BarHist prev) := L.decEqBarHist prev
    letI : Fintype (L.MarkHist prev hBar) := L.fintypeMarkHist prev hBar
    inferInstance
  decEqMarkHist := fun ⟨prev, _step⟩ ⟨hBar, _⟩ =>
    letI : Fintype (L.BarHist prev) := L.fintypeBarHist prev
    letI : DecidableEq (L.BarHist prev) := L.decEqBarHist prev
    letI : DecidableEq (L.MarkHist prev hBar) := L.decEqMarkHist prev hBar
    inferInstance
  lastMarks := fun _ _ nPair => nPair.2

def markedLevel (Θ Mark : Type) [Fintype Mark] [DecidableEq Mark] :
    ℕ → MarkedLevel Θ Mark
  | 0 => baseMarkedLevel Θ Mark
  | t + 1 => stepMarkedLevel (markedLevel Θ Mark t)

abbrev MarkedModel (Θ Mark : Type) [Fintype Mark] [DecidableEq Mark] (T : ℕ) : Type 1 :=
  (markedLevel Θ Mark T).Model

abbrev BarHist {Θ Mark : Type} [Fintype Mark] [DecidableEq Mark] {T : ℕ}
    (M : MarkedModel Θ Mark T) : Type :=
  (markedLevel Θ Mark T).BarHist M

abbrev MarkHist {Θ Mark : Type} [Fintype Mark] [DecidableEq Mark] {T : ℕ}
    (M : MarkedModel Θ Mark T) (ωBar : BarHist M) : Type :=
  (markedLevel Θ Mark T).MarkHist M ωBar

abbrev FullHist {Θ Mark : Type} [Fintype Mark] [DecidableEq Mark] {T : ℕ}
    (M : MarkedModel Θ Mark T) : Type :=
  Σ ωBar : BarHist M, MarkHist M ωBar

instance instFintypeBarHist {Θ Mark : Type} [Fintype Mark] [DecidableEq Mark] {T : ℕ}
    (M : MarkedModel Θ Mark T) : Fintype (BarHist M) :=
  (markedLevel Θ Mark T).fintypeBarHist M

instance instDecEqBarHist {Θ Mark : Type} [Fintype Mark] [DecidableEq Mark] {T : ℕ}
    (M : MarkedModel Θ Mark T) : DecidableEq (BarHist M) :=
  (markedLevel Θ Mark T).decEqBarHist M

instance instFintypeMarkHist {Θ Mark : Type} [Fintype Mark] [DecidableEq Mark] {T : ℕ}
    (M : MarkedModel Θ Mark T) (ωBar : BarHist M) : Fintype (MarkHist M ωBar) :=
  (markedLevel Θ Mark T).fintypeMarkHist M ωBar

instance instDecEqMarkHist {Θ Mark : Type} [Fintype Mark] [DecidableEq Mark] {T : ℕ}
    (M : MarkedModel Θ Mark T) (ωBar : BarHist M) : DecidableEq (MarkHist M ωBar) :=
  (markedLevel Θ Mark T).decEqMarkHist M ωBar

noncomputable def barPathLawθ {Θ Mark : Type} [Fintype Mark] [DecidableEq Mark] :
    ∀ {T : ℕ} (M : MarkedModel Θ Mark T) (_θ : Θ), FiniteLaw (BarHist M)
  | 0, M, _ => M.μ0Bar
  | _ + 1, ⟨prev, step⟩, θ =>
    extendLaw (barPathLawθ prev θ) fun hBar =>
      tiltedKernel (indepGenLaw (step.qBar hBar)) (step.weight θ hBar)
        (step.weight_nonneg θ hBar) (step.normalizer_pos θ hBar)

noncomputable def neutralMarkKernel {Θ Mark : Type} [Fintype Mark] [DecidableEq Mark] :
    ∀ {T : ℕ} (M : MarkedModel Θ Mark T) (ωBar : BarHist M), FiniteLaw (MarkHist M ωBar)
  | 0, M, _ => M.μ0Mark
  | t + 1, ⟨prev, step⟩, ⟨hBar, gBar⟩ =>
    letI : Fintype (MarkHist prev hBar) := instFintypeMarkHist prev hBar
    ({ mass := fun ⟨nPrev, nCur⟩ =>
        (neutralMarkKernel prev hBar).mass nPrev *
          ∏ i : Fin (step.census hBar),
            (step.markMut ((markedLevel Θ Mark t).lastMarks prev hBar nPrev
              (step.link hBar (gBar i)))).mass (nCur i)
       nonneg := fun ⟨nPrev, nCur⟩ =>
        mul_nonneg ((neutralMarkKernel prev hBar).nonneg nPrev)
          (Finset.prod_nonneg fun i _ =>
            (step.markMut _).nonneg (nCur i))
       total := by
        rw [Fintype.sum_prod_type]
        have hinner : ∀ nPrev : MarkHist prev hBar,
            (∑ nCur : Fin (step.census hBar) → Mark,
              (neutralMarkKernel prev hBar).mass nPrev *
                ∏ i : Fin (step.census hBar),
                  (step.markMut ((markedLevel Θ Mark t).lastMarks prev hBar nPrev
                    (step.link hBar (gBar i)))).mass (nCur i)) =
              (neutralMarkKernel prev hBar).mass nPrev := by
          intro nPrev
          rw [← Finset.mul_sum, ← Fintype.prod_sum]
          have h1 : (∏ i : Fin (step.census hBar),
              ∑ m : Mark, (step.markMut ((markedLevel Θ Mark t).lastMarks prev hBar nPrev
                (step.link hBar (gBar i)))).mass m) = 1 :=
            Finset.prod_eq_one fun i _ => (step.markMut _).total
          rw [h1, mul_one]
        simp_rw [hinner]
        exact (neutralMarkKernel prev hBar).total } :
      FiniteLaw (MarkHist prev hBar × (Fin (step.census hBar) → Mark)))

noncomputable def markedNewbornLaw {Θ Mark HBar : Type} [Fintype Mark] [DecidableEq Mark]
    [Fintype HBar] [DecidableEq HBar] {prevCensus : HBar → ℕ}
    (step : MarkedStep Θ Mark HBar prevCensus) (hBar : HBar)
    (prevMarks : Fin (prevCensus hBar) → Mark) (i : Fin (step.census hBar)) :
    FiniteLaw (step.CBar × Mark) where
  mass cm :=
    (step.qBar hBar i).mass cm.1 *
      (step.markMut (prevMarks (step.link hBar cm.1))).mass cm.2
  nonneg cm := mul_nonneg ((step.qBar hBar i).nonneg cm.1) ((step.markMut _).nonneg cm.2)
  total := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ c : step.CBar,
        (∑ m : Mark, (step.qBar hBar i).mass c *
          (step.markMut (prevMarks (step.link hBar c))).mass m) = (step.qBar hBar i).mass c := by
      intro c
      rw [← Finset.mul_sum, (step.markMut _).total, mul_one]
    simp_rw [hinner]
    exact (step.qBar hBar i).total

theorem markedStep_normalizer_eq_base {Θ Mark HBar : Type} [Fintype Mark] [DecidableEq Mark]
    [Fintype HBar] [DecidableEq HBar] {prevCensus : HBar → ℕ}
    (step : MarkedStep Θ Mark HBar prevCensus) (θ : Θ) (hBar : HBar)
    (prevMarks : Fin (prevCensus hBar) → Mark) :
    stepNormalizer (indepGenLaw (markedNewbornLaw step hBar prevMarks))
        (fun i cm => step.weight θ hBar i cm.1) =
      stepNormalizer (indepGenLaw (step.qBar hBar)) (step.weight θ hBar) := by
  rw [stepNormalizer_indep_eq_prod, stepNormalizer_indep_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [markedNewbornLaw]
  have hrew : ∀ m : Mark,
      step.weight θ hBar i c *
        ((step.qBar hBar i).mass c * (step.markMut (prevMarks (step.link hBar c))).mass m) =
      (step.weight θ hBar i c * (step.qBar hBar i).mass c) *
        (step.markMut (prevMarks (step.link hBar c))).mass m := fun m => by ring
  simp_rw [hrew, ← Finset.mul_sum]
  rw [(step.markMut _).total, mul_one]

noncomputable def fullPathLawθ {Θ Mark : Type} [Fintype Mark] [DecidableEq Mark] :
    ∀ {T : ℕ} (M : MarkedModel Θ Mark T) (_θ : Θ), FiniteLaw (FullHist M)
  | 0, M, _ => extendLaw M.μ0Bar (fun _ => M.μ0Mark)
  | t + 1, ⟨prev, step⟩, θ =>
    letI : Fintype (BarHist prev) := instFintypeBarHist prev
    letI : ∀ hBar, Fintype (MarkHist prev hBar) := instFintypeMarkHist prev
    let stepLaw (hFull : FullHist prev) :
        FiniteLaw ((Fin (step.census hFull.1) → step.CBar) ×
          (Fin (step.census hFull.1) → Mark)) :=
      let prevMarks := (markedLevel Θ Mark t).lastMarks prev hFull.1 hFull.2
      let hpos : 0 < stepNormalizer
          (indepGenLaw (markedNewbornLaw step hFull.1 prevMarks))
          (fun i cm => step.weight θ hFull.1 i cm.1) := by
        rw [markedStep_normalizer_eq_base]
        exact step.normalizer_pos θ hFull.1
      let rawLaw := tiltedKernel (indepGenLaw (markedNewbornLaw step hFull.1 prevMarks))
        (fun i cm => step.weight θ hFull.1 i cm.1)
        (fun i cm => step.weight_nonneg θ hFull.1 i cm.1) hpos
      { mass := fun ⟨gBar, nCur⟩ => rawLaw.mass (fun i => (gBar i, nCur i))
        nonneg := fun ⟨gBar, nCur⟩ => rawLaw.nonneg _
        total := by
          let e : ((Fin (step.census hFull.1) → step.CBar) ×
              (Fin (step.census hFull.1) → Mark)) ≃
              (Fin (step.census hFull.1) → step.CBar × Mark) :=
            { toFun := fun p i => (p.1 i, p.2 i)
              invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun _ => rfl }
          have hsum := Equiv.sum_comp e (fun g => rawLaw.mass g)
          simpa [e] using hsum.trans rawLaw.total }
    ({ mass := fun ⟨⟨hBar, gBar⟩, ⟨nPrev, nCur⟩⟩ =>
        (fullPathLawθ prev θ).mass ⟨hBar, nPrev⟩ * (stepLaw ⟨hBar, nPrev⟩).mass ⟨gBar, nCur⟩
       nonneg := fun ⟨⟨hBar, gBar⟩, ⟨nPrev, nCur⟩⟩ =>
        mul_nonneg ((fullPathLawθ prev θ).nonneg _) ((stepLaw _).nonneg _)
       total := by
        let e : (Σ ωBar : (Σ hBar : BarHist prev, Fin (step.census hBar) → step.CBar),
              MarkHist prev ωBar.1 × (Fin (step.census ωBar.1) → Mark)) ≃
            Σ hFull : FullHist prev,
              (Fin (step.census hFull.1) → step.CBar) × (Fin (step.census hFull.1) → Mark) :=
          { toFun := fun ⟨⟨hBar, gBar⟩, ⟨nPrev, nCur⟩⟩ => ⟨⟨hBar, nPrev⟩, ⟨gBar, nCur⟩⟩
            invFun := fun ⟨⟨hBar, nPrev⟩, ⟨gBar, nCur⟩⟩ => ⟨⟨hBar, gBar⟩, ⟨nPrev, nCur⟩⟩
            left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
        have hcomp := Equiv.sum_comp e (fun x =>
          (fullPathLawθ prev θ).mass x.1 * (stepLaw x.1).mass x.2)
        have htot : (∑ x : Σ hFull : FullHist prev,
            (Fin (step.census hFull.1) → step.CBar) × (Fin (step.census hFull.1) → Mark),
            (fullPathLawθ prev θ).mass x.1 * (stepLaw x.1).mass x.2) = 1 :=
          (extendLaw (fullPathLawθ prev θ) stepLaw).total
        simpa [e] using hcomp.trans htot } :
      FiniteLaw (Σ ωBar : (Σ hBar : BarHist prev, Fin (step.census hBar) → step.CBar),
        MarkHist prev ωBar.1 × (Fin (step.census ωBar.1) → Mark)))

theorem neutral_mark_factorization {Θ Mark : Type} [Fintype Mark] [DecidableEq Mark] :
    ∀ {T : ℕ} (M : MarkedModel Θ Mark T) (θ : Θ)
      (ωBar : BarHist M) (nHist : MarkHist M ωBar),
      (fullPathLawθ M θ).mass ⟨ωBar, nHist⟩ =
        (barPathLawθ M θ).mass ωBar * (neutralMarkKernel M ωBar).mass nHist
  | 0, _, _, _, _ => rfl
  | t + 1, M, θ, ωBar, nHist => by
    rcases M with ⟨prev, step⟩
    rcases ωBar with ⟨hBar, gBar⟩
    rcases nHist with ⟨nPrev, nCur⟩
    have hih := neutral_mark_factorization prev θ hBar nPrev
    change (fullPathLawθ prev θ).mass ⟨hBar, nPrev⟩ *
        ((stepWeight (fun i cm => step.weight θ hBar i cm.1) (fun i => (gBar i, nCur i)) /
          stepNormalizer
            (indepGenLaw (markedNewbornLaw step hBar
              ((markedLevel Θ Mark t).lastMarks prev hBar nPrev)))
            (fun i cm => step.weight θ hBar i cm.1)) *
          (indepGenLaw (markedNewbornLaw step hBar
            ((markedLevel Θ Mark t).lastMarks prev hBar nPrev))).mass
            (fun i => (gBar i, nCur i))) =
      ((barPathLawθ prev θ).mass hBar *
        ((stepWeight (step.weight θ hBar) gBar /
          stepNormalizer (indepGenLaw (step.qBar hBar)) (step.weight θ hBar)) *
          (indepGenLaw (step.qBar hBar)).mass gBar)) *
      ((neutralMarkKernel prev hBar).mass nPrev *
        ∏ i : Fin (step.census hBar),
          (step.markMut ((markedLevel Θ Mark t).lastMarks prev hBar nPrev
            (step.link hBar (gBar i)))).mass (nCur i))
    rw [hih, markedStep_normalizer_eq_base]
    have hw : stepWeight (fun i cm => step.weight θ hBar i cm.1) (fun i => (gBar i, nCur i)) =
        stepWeight (step.weight θ hBar) gBar := rfl
    have hprod :
        (indepGenLaw (markedNewbornLaw step hBar
          ((markedLevel Θ Mark t).lastMarks prev hBar nPrev))).mass
          (fun i => (gBar i, nCur i)) =
        (indepGenLaw (step.qBar hBar)).mass gBar *
          ∏ i : Fin (step.census hBar),
            (step.markMut ((markedLevel Θ Mark t).lastMarks prev hBar nPrev
              (step.link hBar (gBar i)))).mass (nCur i) := by
      simp only [indepGenLaw, markedNewbornLaw]
      exact Finset.prod_mul_distrib
    rw [hw, hprod]
    ring

theorem neutral_mark_marginal {Θ Mark : Type} [Fintype Mark] [DecidableEq Mark] {T : ℕ}
    (M : MarkedModel Θ Mark T) (θ : Θ) (ωBar : BarHist M) :
    ∑ nHist : MarkHist M ωBar, (fullPathLawθ M θ).mass ⟨ωBar, nHist⟩ =
      (barPathLawθ M θ).mass ωBar := by
  simp_rw [neutral_mark_factorization M θ ωBar]
  rw [← Finset.mul_sum, (neutralMarkKernel M ωBar).total, mul_one]

def pairCoalescence {N : ℕ} (p : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, (p j) ^ 2

def scaledParentWeight {N : ℕ} (p : Fin N → ℝ) (j : Fin N) : ℝ :=
  (N : ℝ) * p j

noncomputable def parentWeightCVSq {N : ℕ} (p : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ j : Fin N, (scaledParentWeight p j - 1) ^ 2

theorem scaledParentWeight_mean_one {N : ℕ} (hN : 0 < N) (p : Fin N → ℝ)
    (hsum : ∑ j : Fin N, p j = 1) :
    (1 / (N : ℝ)) * ∑ j : Fin N, scaledParentWeight p j = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [scaledParentWeight, ← Finset.mul_sum, hsum, mul_one]
  field_simp [hN0]

theorem exact_pair_coalescence_cv {N : ℕ} (hN : 0 < N) (p : Fin N → ℝ)
    (hsum : ∑ j : Fin N, p j = 1) :
    pairCoalescence p = (1 + parentWeightCVSq p) / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hexp : ∑ j : Fin N, (scaledParentWeight p j - 1) ^ 2 =
      (N : ℝ) ^ 2 * pairCoalescence p - (N : ℝ) := by
    have hpt : ∀ j : Fin N, (scaledParentWeight p j - 1) ^ 2 =
        (N : ℝ) ^ 2 * (p j) ^ 2 - 2 * (N : ℝ) * p j + 1 := fun j => by
      simp only [scaledParentWeight]; ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hsum]
    unfold pairCoalescence
    ring
  unfold parentWeightCVSq
  rw [hexp]
  field_simp [hN0]
  ring

theorem one_div_le_pairCoalescence {N : ℕ} (hN : 0 < N) (p : Fin N → ℝ)
    (hsum : ∑ j : Fin N, p j = 1) :
    1 / (N : ℝ) ≤ pairCoalescence p := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcv : 0 ≤ parentWeightCVSq p :=
    mul_nonneg (div_nonneg zero_le_one hNpos.le)
      (Finset.sum_nonneg fun j _ => sq_nonneg _)
  rw [exact_pair_coalescence_cv hN p hsum]
  exact div_le_div_of_nonneg_right (by linarith) hNpos.le

theorem pairCoalescence_eq_one_div_iff {N : ℕ} (hN : 0 < N) (p : Fin N → ℝ)
    (hsum : ∑ j : Fin N, p j = 1) :
    pairCoalescence p = 1 / (N : ℝ) ↔ ∀ j : Fin N, p j = 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  rw [exact_pair_coalescence_cv hN p hsum]
  constructor
  · intro heq
    have hcv0 : parentWeightCVSq p = 0 := by
      have := (div_left_inj' hN0).mp heq
      linarith
    have hsum0 : ∑ j : Fin N, (scaledParentWeight p j - 1) ^ 2 = 0 := by
      unfold parentWeightCVSq at hcv0
      rcases mul_eq_zero.mp hcv0 with h1 | h2
      · exfalso; exact absurd h1 (div_ne_zero one_ne_zero hN0)
      · exact h2
    intro j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => sq_nonneg (scaledParentWeight p k - 1))).mp hsum0 j (Finset.mem_univ j)
    have hmul : (N : ℝ) * p j = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hj)
    field_simp [hN0]
    linarith
  · intro hunif
    have hcv0 : parentWeightCVSq p = 0 := by
      unfold parentWeightCVSq scaledParentWeight
      have hterm : ∀ j : Fin N, ((N : ℝ) * p j - 1) ^ 2 = 0 := fun j => by
        rw [hunif j]
        field_simp [hN0]
        ring
      simp [hterm]
    rw [hcv0, add_zero]

noncomputable def parentProb {C : Type*} [Fintype C] {N : ℕ}
    (q : FiniteLaw C) (link : C → Fin N) (j : Fin N) : ℝ :=
  ∑ c : C, if link c = j then q.mass c else 0

theorem distinct_newborn_coalescence_prob {n N : ℕ} {C : Type*} [Fintype C]
    (q : Fin n → FiniteLaw C) (link : C → Fin N)
    {i i' : Fin n} (hne : i ≠ i') :
    (∑ g : Fin n → C,
      if link (g i) = link (g i') then (indepGenLaw q).mass g else 0) =
    ∑ j : Fin N, parentProb (q i) link j * parentProb (q i') link j := by
  classical
  have hind : ∀ g : Fin n → C,
      (if link (g i) = link (g i') then (indepGenLaw q).mass g else 0) =
        ∑ j : Fin N,
          ∏ r : Fin n,
            ((if r = i then (if link (g r) = j then (1 : ℝ) else 0) else 1) *
             (if r = i' then (if link (g r) = j then (1 : ℝ) else 0) else 1) *
             (q r).mass (g r)) := by
    intro g
    have hsplit : ∀ j : Fin N,
        (∏ r : Fin n,
          ((if r = i then (if link (g r) = j then (1 : ℝ) else 0) else 1) *
           (if r = i' then (if link (g r) = j then (1 : ℝ) else 0) else 1) *
           (q r).mass (g r))) =
        (if link (g i) = j then (1 : ℝ) else 0) *
        (if link (g i') = j then (1 : ℝ) else 0) * (indepGenLaw q).mass g := by
      intro j
      simp only [Finset.prod_mul_distrib, indepGenLaw]
      have h1 : (∏ r : Fin n, if r = i then (if link (g r) = j then (1 : ℝ) else 0) else 1) =
          if link (g i) = j then 1 else 0 := by
        rw [Finset.prod_ite_eq' Finset.univ i]
        simp
      have h2 : (∏ r : Fin n, if r = i' then (if link (g r) = j then (1 : ℝ) else 0) else 1) =
          if link (g i') = j then 1 else 0 := by
        rw [Finset.prod_ite_eq' Finset.univ i']
        simp
      rw [h1, h2]
    simp_rw [hsplit]
    have hsumj : (∑ j : Fin N,
        (if link (g i) = j then (1 : ℝ) else 0) *
        (if link (g i') = j then (1 : ℝ) else 0) * (indepGenLaw q).mass g) =
      if link (g i) = link (g i') then (indepGenLaw q).mass g else 0 := by
      have hterm : ∀ j : Fin N,
          (if link (g i) = j then (1 : ℝ) else 0) *
          (if link (g i') = j then (1 : ℝ) else 0) * (indepGenLaw q).mass g =
          if j = link (g i) then
            (if link (g i') = link (g i) then (indepGenLaw q).mass g else 0)
          else 0 := by
        intro j
        by_cases hj : j = link (g i)
        · subst hj; by_cases h2 : link (g i') = link (g i) <;> simp [h2]
        · have hj' : link (g i) ≠ j := Ne.symm hj
          simp [hj, hj']
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ (link (g i))]
      simp only [Finset.mem_univ, ↓reduceIte]
      by_cases h : link (g i) = link (g i')
      · simp [h]
      · have h' : link (g i') ≠ link (g i) := Ne.symm h
        simp [h, h']
    exact hsumj.symm
  simp_rw [hind]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fintype.prod_sum (fun (r : Fin n) (c : C) =>
    (if r = i then (if link c = j then (1 : ℝ) else 0) else 1) *
    (if r = i' then (if link c = j then (1 : ℝ) else 0) else 1) *
    (q r).mass c)]
  have hfactor : ∀ r : Fin n,
      (∑ c : C,
        (if r = i then (if link c = j then (1 : ℝ) else 0) else 1) *
        (if r = i' then (if link c = j then (1 : ℝ) else 0) else 1) *
        (q r).mass c) =
      if r = i then parentProb (q i) link j
      else if r = i' then parentProb (q i') link j
      else 1 := by
    intro r
    by_cases hri : r = i
    · subst hri
      simp only [↓reduceIte, hne, mul_one, parentProb]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> ring
    · by_cases hri' : r = i'
      · subst hri'
        simp only [hri, ↓reduceIte, one_mul, parentProb]
        refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs <;> ring
      · simp only [hri, hri', ↓reduceIte, one_mul]
        exact (q r).total
  simp_rw [hfactor]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) _
    (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i'⟩)]
  simp only [hne.symm, ↓reduceIte]
  have hrest : (∏ x ∈ (Finset.univ.erase i).erase i',
      if x = i then parentProb (q i) link j
      else if x = i' then parentProb (q i') link j
      else 1) = 1 := by
    refine Finset.prod_eq_one fun x hx => ?_
    have hx1 : x ≠ i' := (Finset.mem_erase.mp hx).1
    have hx2 : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    simp [hx1, hx2]
  rw [hrest, mul_one]

end Rhone.Statistics.FiniteHistory
