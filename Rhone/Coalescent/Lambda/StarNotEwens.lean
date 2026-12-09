/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Cannings.FiniteNotEwens
public import Rhone.Coalescent.ContinuousTimeGenealogy.Marks
public import Rhone.Coalescent.Lambda.StarFiniteDimLaw

/-! # The infinite-alleles Ewens counterexample on the three-lineage star -/

@[expose] public section

namespace Rhone.Coalescent.LambdaStarEwens

open MeasureTheory ProbabilityTheory Set CanningsFiniteEwens
open scoped ENNReal

abbrev Clocks := ℝ × (ℝ × (ℝ × ℝ))

noncomputable def clockLaw : Measure Clocks :=
  (expMeasure 1).prod
    ((expMeasure (1 / 2)).prod ((expMeasure (1 / 2)).prod (expMeasure (1 / 2))))

noncomputable def allelicPartition (p : Clocks) : State :=
  freshPartition ![decide (p.2.1 ≤ p.1), decide (p.2.2.1 ≤ p.1), decide (p.2.2.2 ≤ p.1)]

private theorem sameTriple_iff (p : Clocks) :
    sameTriple (allelicPartition p) ↔
      p.1 < p.2.1 ∧ p.1 < p.2.2.1 ∧ p.1 < p.2.2.2 := by
  simp [allelicPartition, freshPartition_triple_iff, not_le]

private theorem clockTail {t : ℝ} (ht : 0 ≤ t) :
    ((expMeasure (1 / 2)).prod ((expMeasure (1 / 2)).prod (expMeasure (1 / 2))))
      (Ioi t ×ˢ (Ioi t ×ˢ Ioi t)) = expMeasure (3 / 2) (Ioi t) := by
  let : IsProbabilityMeasure (expMeasure (1 / 2)) := isProbabilityMeasure_expMeasure (by norm_num)
  rw [Measure.prod_prod, Measure.prod_prod,
    Rhone.Probability.expMeasure_Ioi (by norm_num : (0 : ℝ) < 1 / 2) ht,
    Rhone.Probability.expMeasure_Ioi (by norm_num : (0 : ℝ) < 3 / 2) ht,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- Source: berestycki2009, sec. 3.1.4, 4, pp. 72–73. -/
theorem genealogy_fdd {k : ℕ} (t : Fin k → ℝ) (ht : Monotone t) (h0 : ∀ i, 0 ≤ t i) :
    clockLaw.map (fun p i => starFinitePartition
      (⊥ : Finpartition (Finset.univ : Finset (Fin 3))) p.1 (t i)) =
      (lambdaPartitionChain (Fin 3) (Measure.dirac 1)).fdd ⊥ t := by
  let : IsProbabilityMeasure (expMeasure (1 / 2)) := isProbabilityMeasure_expMeasure (by norm_num)
  let f := fun c : ℝ => fun i => starFinitePartition
    (⊥ : Finpartition (Finset.univ : Finset (Fin 3))) c (t i)
  have hf : Measurable f :=
    measurable_pi_iff.mpr fun i => measurable_starFinitePartition _ (t i)
  change clockLaw.map (f ∘ Prod.fst) = _
  rw [← Measure.map_map hf measurable_fst, clockLaw, Measure.map_fst_prod]
  simp only [measure_univ, one_smul]
  exact starFinitePartition_map_fdd _ t ht h0

theorem sameTriple_probability :
    clockLaw {p | sameTriple (allelicPartition p)} = ENNReal.ofReal (2 / 5) := by
  let : IsProbabilityMeasure (expMeasure (1 / 2)) := isProbabilityMeasure_expMeasure (by norm_num)
  let : IsProbabilityMeasure (expMeasure (3 / 2)) := isProbabilityMeasure_expMeasure (by norm_num)
  let S : Set Clocks := {p | p.1 < p.2.1 ∧ p.1 < p.2.2.1 ∧ p.1 < p.2.2.2}
  let T : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)).inter
      ((measurableSet_lt measurable_fst
        (measurable_fst.comp (measurable_snd.comp measurable_snd))).inter
        (measurableSet_lt measurable_fst
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have hT : MeasurableSet T := measurableSet_lt measurable_fst measurable_snd
  have heq : {p | sameTriple (allelicPartition p)} = S := by
    ext p
    exact sameTriple_iff p
  rw [heq, clockLaw, Measure.prod_apply hS]
  have hSsection (t : ℝ) : (Prod.mk t) ⁻¹' S = Ioi t ×ˢ (Ioi t ×ˢ Ioi t) := by
    ext p
    rfl
  have hTsection (t : ℝ) : (Prod.mk t) ⁻¹' T = Ioi t := by
    ext p
    rfl
  calc
    _ = ∫⁻ t, expMeasure (3 / 2) ((Prod.mk t) ⁻¹' T) ∂expMeasure 1 := by
      apply lintegral_congr_ae
      filter_upwards [ContinuousTimeGenealogy.ae_nonneg_expMeasure (r := 1) (by norm_num)] with t ht
      rw [hSsection, hTsection]
      exact clockTail ht
    _ = ((expMeasure 1).prod (expMeasure (3 / 2))) T := by rw [Measure.prod_apply hT]
    _ = ENNReal.ofReal (2 / 5) := by
      unfold T
      rw [ContinuousTimeGenealogy.prob_first_mark_A (rA := 1) (rB := 3 / 2)
        (by norm_num) (by norm_num)]
      norm_num

/-- Source: ewens1972, eq. (23), p. 95. -/
theorem not_ewens :
    (clockLaw {p | sameTriple (allelicPartition p)}).toReal ≠ ewensOneBlockMass 1 3 := by
  rw [sameTriple_probability, ENNReal.toReal_ofReal (by norm_num),
    ewensOneBlockMass_triple 1 (by norm_num)]
  norm_num

end Rhone.Coalescent.LambdaStarEwens
