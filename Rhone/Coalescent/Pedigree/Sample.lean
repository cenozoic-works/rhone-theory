/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.MendelianFinitePedigree
public import Mathlib.Probability.Distributions.Uniform
public import Rhone.Probability.ProcessConstruction.NatClockHeadTail
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Pedigree-conditioned Mendelian samples and exact restriction -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory

abbrev SegregationMask (I : Type*) := GeneSlot I → Fin 2

variable {I A B : Type*}

def mendelSampleStep (P : PedigreeLayer I) (x : A → GeneSlot I) (M : SegregationMask I) :
    A → GeneSlot I :=
  fun a => (P (x a), M (x a))

theorem mendelSampleStep_restrict (P : PedigreeLayer I) (x : B → GeneSlot I)
    (M : SegregationMask I) (g : A → B) :
    mendelSampleStep P (x ∘ g) M = mendelSampleStep P x M ∘ g := rfl

def mendelSampleTrace (G : ℕ → PedigreeLayer I) (start : ℕ) (x : A → GeneSlot I)
    (M : ℕ → SegregationMask I) : ℕ → A → GeneSlot I
  | 0 => x
  | t + 1 => mendelSampleStep (G (start + t)) (mendelSampleTrace G start x M t) (M t)

theorem mendelSampleTrace_restrict (G : ℕ → PedigreeLayer I) (start : ℕ)
    (x : B → GeneSlot I) (M : ℕ → SegregationMask I) (g : A → B) (t : ℕ) :
    mendelSampleTrace G start (x ∘ g) M t = mendelSampleTrace G start x M t ∘ g := by
  induction t with
  | zero => rfl
  | succ t ih => rw [mendelSampleTrace, mendelSampleTrace, ih, mendelSampleStep_restrict]

theorem mendelSampleTrace_stays_merged (G : ℕ → PedigreeLayer I) (start : ℕ)
    (x : A → GeneSlot I) (M : ℕ → SegregationMask I) {a b : A} {s t : ℕ} (hst : s ≤ t)
    (h : mendelSampleTrace G start x M s a = mendelSampleTrace G start x M s b) :
    mendelSampleTrace G start x M t a = mendelSampleTrace G start x M t b := by
  induction t, hst using Nat.le_induction with
  | base => exact h
  | succ t _ ih => simp only [mendelSampleTrace, mendelSampleStep, ih]

theorem mendelSampleTrace_succ_headTail (G : ℕ → PedigreeLayer I) (start t : ℕ)
    (x : A → GeneSlot I) (M : ℕ → SegregationMask I) :
    mendelSampleTrace G start x M (t + 1) =
      mendelSampleTrace G (start + 1) (mendelSampleStep (G start) x (M 0))
        (fun j => M (j + 1)) t := by
  induction t with
  | zero => simp [mendelSampleTrace]
  | succ t ih =>
    rw [mendelSampleTrace, ih, mendelSampleTrace, show start + (t + 1) = start + 1 + t by omega]

section PathLaw

variable [Fintype I] [DecidableEq I] [MeasurableSpace I] [DiscreteMeasurableSpace I]

omit [Fintype I] [DecidableEq I] in
theorem measurable_mendelSampleTrace_pedigree_mask [Finite I] [Finite A]
    (start : ℕ) (x : A → GeneSlot I) :
    Measurable (fun p : (ℕ → PedigreeLayer I) × (ℕ → SegregationMask I) =>
      mendelSampleTrace p.1 start x p.2) := by
  have hAt (t : ℕ) : Measurable (fun p : (ℕ → PedigreeLayer I) × (ℕ → SegregationMask I) =>
      mendelSampleTrace p.1 start x p.2 t) := by
    induction t with
    | zero => exact measurable_const
    | succ t ih =>
      have hStep : Measurable (fun p : PedigreeLayer I × (A → GeneSlot I) × SegregationMask I =>
          mendelSampleStep p.1 p.2.1 p.2.2) := Measurable.of_discrete
      exact hStep.comp (((measurable_pi_apply (start + t)).comp measurable_fst).prodMk
        (ih.prodMk ((measurable_pi_apply t).comp measurable_snd)))
  exact Measurable.of_eval hAt

omit [Fintype I] [DecidableEq I] in
theorem measurable_mendelSampleTrace [Finite I] [Finite A] (G : ℕ → PedigreeLayer I) (start : ℕ)
    (x : A → GeneSlot I) : Measurable (mendelSampleTrace G start x) :=
  (measurable_mendelSampleTrace_pedigree_mask start x).comp
    (measurable_const.prodMk measurable_id)

noncomputable def mendelMaskLaw (I : Type*) [Fintype I] [DecidableEq I] :
    Measure (ℕ → SegregationMask I) :=
  Measure.infinitePi fun _ : ℕ => (PMF.uniformOfFintype (SegregationMask I)).toMeasure

noncomputable instance : IsProbabilityMeasure (mendelMaskLaw I) := by
  unfold mendelMaskLaw
  infer_instance

noncomputable def mendelSamplePathLaw [Finite A] (G : ℕ → PedigreeLayer I)
    (start : ℕ) (x : A → GeneSlot I) : Measure (ℕ → A → GeneSlot I) :=
  (mendelMaskLaw I).map (mendelSampleTrace G start x)

theorem isProbabilityMeasure_mendelSamplePathLaw [Finite A] (G : ℕ → PedigreeLayer I)
    (start : ℕ) (x : A → GeneSlot I) : IsProbabilityMeasure (mendelSamplePathLaw G start x) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_mendelSampleTrace G start x).aemeasurable).2
    inferInstance

theorem map_mendelSamplePathLaw_restrict [Finite A] [Finite B] (G : ℕ → PedigreeLayer I)
    (start : ℕ) (x : B → GeneSlot I) (g : A → B) :
    (mendelSamplePathLaw G start x).map (fun w t => w t ∘ g) =
      mendelSamplePathLaw G start (x ∘ g) := by
  have hProj : Measurable (fun w : ℕ → B → GeneSlot I => fun (t : ℕ) (a : A) => w t (g a)) :=
    Measurable.of_eval fun t =>
      Measurable.of_eval fun a => (measurable_pi_apply (g a)).comp (measurable_pi_apply t)
  change ((mendelMaskLaw I).map (mendelSampleTrace G start x)).map
    (fun w t a => w t (g a)) = _
  rw [Measure.map_map hProj (measurable_mendelSampleTrace G start x)]
  apply congrArg ((mendelMaskLaw I).map)
  funext M t
  exact (mendelSampleTrace_restrict G start x M g t).symm

variable {A : Type*} in
theorem ae_mendelSamplePathLaw_stays_merged [Finite A] (G : ℕ → PedigreeLayer I)
    (start : ℕ) (x : A → GeneSlot I) :
    ∀ᵐ w ∂mendelSamplePathLaw G start x, ∀ (s t : ℕ), s ≤ t →
      ∀ a b, w s a = w s b → w t a = w t b := by
  have hTest (s t : ℕ) (a b : A) (hst : s ≤ t) :
      ∀ᵐ w ∂mendelSamplePathLaw G start x, w s a = w s b → w t a = w t b := by
    have hMeas (u : ℕ) (i : A) :
        Measurable (fun w : ℕ → A → GeneSlot I => w u i) :=
      (measurable_pi_apply i).comp (measurable_pi_apply u)
    have hEvent : MeasurableSet {w : ℕ → A → GeneSlot I | w s a = w s b → w t a = w t b} := by
      rw [show {w : ℕ → A → GeneSlot I | w s a = w s b → w t a = w t b} =
        {w | w s a = w s b}ᶜ ∪ {w | w t a = w t b} by
          ext w
          exact imp_iff_not_or]
      exact (measurableSet_eq_fun (hMeas s a) (hMeas s b)).compl.union
        (measurableSet_eq_fun (hMeas t a) (hMeas t b))
    rw [mendelSamplePathLaw, ae_map_iff
      (measurable_mendelSampleTrace G start x).aemeasurable hEvent]
    filter_upwards [] with M h
    exact mendelSampleTrace_stays_merged G start x M hst h
  have hTestAll : ∀ᵐ w ∂mendelSamplePathLaw G start x, ∀ s t a b,
      s ≤ t → w s a = w s b → w t a = w t b :=
    ae_all_iff.mpr fun s => ae_all_iff.mpr fun t => ae_all_iff.mpr fun a =>
      ae_all_iff.mpr fun b => by
        by_cases hst : s ≤ t
        · exact (hTest s t a b hst).mono fun _ hw _ => hw
        · exact Filter.Eventually.of_forall fun _ h => (hst h).elim
  exact hTestAll.mono fun _ hw s t h a b => hw s t a b h

end PathLaw

section Endpoint

variable [Fintype I] [DecidableEq I]

noncomputable def mendelSampleAverage (G : ℕ → PedigreeLayer I)
    (f : (A → GeneSlot I) → ℝ) (start : ℕ) : ℕ → (A → GeneSlot I) → ℝ
  | 0, x => f x
  | t + 1, x => uniformAverage fun M : SegregationMask I =>
      mendelSampleAverage G f (start + 1) t (mendelSampleStep (G start) x M)

theorem mendelSampleAverage_pairSurvives (G : ℕ → PedigreeLayer I) (start t : ℕ)
    (x : A → GeneSlot I) (a b : A) :
    mendelSampleAverage G (fun z => pairSurvives (z a, z b)) start t x =
      pedigreePairSurvival G start t (x a, x b) := by
  induction t generalizing start x with
  | zero => simp [mendelSampleAverage, pedigreePairSurvival_eq_segregationAverage,
      segregationAverage]
  | succ t ih =>
    rw [mendelSampleAverage]
    simp_rw [ih]
    let f := pedigreePairSurvival G (start + 1) t
    change uniformAverage (fun M => f (mendelPairStepMask (G start) (x a, x b) M)) = _
    rw [← mendelPairChain_expect_eq_maskAverage,
      mendelPairChain_expect_eq_coinAverage, pedigreePairSurvival_succ]

variable [MeasurableSpace I] [DiscreteMeasurableSpace I]

omit [MeasurableSpace I] [DiscreteMeasurableSpace I] in
private theorem integral_uniformMask_eq_uniformAverage (f : SegregationMask I → ℝ) :
    (∫ M, f M ∂(PMF.uniformOfFintype (SegregationMask I)).toMeasure) = uniformAverage f := by
  rw [PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, uniformAverage, div_eq_inv_mul, Finset.mul_sum]

theorem integral_mendelSampleTrace_eq_average [Finite A] (G : ℕ → PedigreeLayer I)
    (f : (A → GeneSlot I) → ℝ) (start t : ℕ) (x : A → GeneSlot I) :
    (∫ M, f (mendelSampleTrace G start x M t) ∂mendelMaskLaw I) =
      mendelSampleAverage G f start t x := by
  induction t generalizing start x with
  | zero => simp [mendelSampleTrace, mendelSampleAverage]
  | succ t ih =>
    let ν := (PMF.uniformOfFintype (SegregationMask I)).toMeasure
    let X (p : SegregationMask I × (ℕ → SegregationMask I)) :=
      f (mendelSampleTrace G (start + 1) (mendelSampleStep (G start) x p.1) p.2 t)
    have hTest : Measurable f := Measurable.of_discrete
    have hStart : Measurable (fun m : SegregationMask I => mendelSampleStep (G start) x m) :=
      Measurable.of_discrete
    have hX : Measurable X := by
      have h : Measurable (fun p : (A → GeneSlot I) × (ℕ → SegregationMask I) =>
          mendelSampleTrace G (start + 1) p.1 p.2 t) := by
        apply measurable_from_prod_countable_right
        intro z
        exact (measurable_pi_apply t).comp (measurable_mendelSampleTrace G (start + 1) z)
      exact hTest.comp (h.comp ((hStart.comp measurable_fst).prodMk measurable_snd))
    obtain ⟨D, hD⟩ := Finite.exists_le fun z => ‖f z‖
    have hInt : Integrable X (ν.prod (mendelMaskLaw I)) :=
      Integrable.of_bound hX.aestronglyMeasurable D (ae_of_all _ fun _ => hD _)
    have hMap : MeasurePreserving (fun w : ℕ → SegregationMask I =>
        (w 0, fun j : ℕ => w (j + 1))) (mendelMaskLaw I) (ν.prod (mendelMaskLaw I)) :=
      Rhone.Probability.measurePreserving_natHeadTail_infinitePi ν
    rw [mendelSampleAverage, ← integral_uniformMask_eq_uniformAverage]
    simp_rw [mendelSampleTrace_succ_headTail]
    calc
      _ = ∫ p, X p ∂ν.prod (mendelMaskLaw I) := by
        rw [← hMap.map_eq, integral_map hMap.measurable.aemeasurable hX.aestronglyMeasurable]
      _ = ∫ m, ∫ M, X (m, M) ∂mendelMaskLaw I ∂ν := integral_prod _ hInt
      _ = _ := by simp_rw [X, ih, ν]

theorem mendelSamplePathLaw_real_pair_survival [Finite A] (G : ℕ → PedigreeLayer I)
    (start t : ℕ) (x : A → GeneSlot I) (a b : A) :
    (mendelSamplePathLaw G start x).real {w | w t a ≠ w t b} =
      pedigreePairSurvival G start t (x a, x b) := by
  let E : Set (ℕ → SegregationMask I) := {M |
    mendelSampleTrace G start x M t a ≠ mendelSampleTrace G start x M t b}
  have hAt (u : A) : Measurable (fun w : ℕ → A → GeneSlot I => w t u) :=
    (measurable_pi_apply u).comp (measurable_pi_apply t)
  have hM : MeasurableSet {w : ℕ → A → GeneSlot I | w t a ≠ w t b} :=
    (measurableSet_eq_fun (hAt a) (hAt b)).compl
  have hE : MeasurableSet E := hM.preimage (measurable_mendelSampleTrace G start x)
  rw [mendelSamplePathLaw, map_measureReal_apply (measurable_mendelSampleTrace G start x) hM]
  change (mendelMaskLaw I).real E = _
  have hIndicator : E.indicator (fun _ => (1 : ℝ)) =
      fun M => pairSurvives (mendelSampleTrace G start x M t a,
        mendelSampleTrace G start x M t b) := by
    funext M
    by_cases h : mendelSampleTrace G start x M t a = mendelSampleTrace G start x M t b <;>
      simp [pairSurvives, E, h]
  have hIntegral := integral_indicator_const (μ := mendelMaskLaw I) (1 : ℝ) hE
  rw [smul_eq_mul, mul_one, hIndicator] at hIntegral
  rw [← hIntegral]
  exact (integral_mendelSampleTrace_eq_average G (fun z => pairSurvives (z a, z b)) start t x).trans
    (mendelSampleAverage_pairSurvives G start t x a b)

end Endpoint

end Rhone.Coalescent.PedigreeConditioning
