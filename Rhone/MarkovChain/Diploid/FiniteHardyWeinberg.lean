/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.MultinomialAllocation
public import Mathlib.Tactic.FinCases

/-!
# Exact finite Hardy–Weinberg genotype counts under random union of gametes

Source: hardy1908, pp. 49–50; ewens2004, sec. 1.2. -/

@[expose] public section

namespace Rhone.MarkovChain

open Finset MeasureTheory
open scoped ENNReal

def diploidZygoteClass (gametes : Fin 2 × Fin 2) : Fin 3 :=
  if gametes.1 = 0 then if gametes.2 = 0 then 0 else 1
  else if gametes.2 = 0 then 1 else 2

private theorem zygoteClass_zero :
    diploidZygoteClass ⁻¹' ({0} : Set (Fin 3)) = ({0} : Set (Fin 2)) ×ˢ {0} := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [diploidZygoteClass]

private theorem zygoteClass_one :
    diploidZygoteClass ⁻¹' ({1} : Set (Fin 3)) =
      (({0} : Set (Fin 2)) ×ˢ {1}) ∪ (({1} : Set (Fin 2)) ×ˢ {0}) := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [diploidZygoteClass]

private theorem zygoteClass_two :
    diploidZygoteClass ⁻¹' ({2} : Set (Fin 3)) = ({1} : Set (Fin 2)) ×ˢ {1} := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [diploidZygoteClass]

private theorem zygote_class_masses (μ : Measure (Fin 2)) [IsProbabilityMeasure μ] :
    (fun i : Fin 3 => (μ.prod μ) (diploidZygoteClass ⁻¹' {i})) =
      ![(μ {0})^2, 2 * μ {0} * μ {1}, (μ {1})^2] := by
  funext i
  fin_cases i
  · change (μ.prod μ) (diploidZygoteClass ⁻¹' {0}) = (μ {0})^2
    rw [zygoteClass_zero, Measure.prod_prod, pow_two]
  · change (μ.prod μ) (diploidZygoteClass ⁻¹' {1}) = 2 * μ {0} * μ {1}
    rw [zygoteClass_one, measure_union]
    · rw [Measure.prod_prod, Measure.prod_prod, two_mul, add_mul, mul_comm (μ {1}) (μ {0})]
    · apply Set.disjoint_left.mpr
      intro ⟨left, right⟩ h₀ h₁
      have e₀ : left = (0 : Fin 2) := h₀.1
      have e₁ : left = (1 : Fin 2) := h₁.1
      exact (by decide : (0 : Fin 2) ≠ 1) (e₀.symm.trans e₁)
    · exact (measurableSet_singleton _).prod (measurableSet_singleton _)
  · change (μ.prod μ) (diploidZygoteClass ⁻¹' {2}) = (μ {1})^2
    rw [zygoteClass_two, Measure.prod_prod, pow_two]

private theorem gamete_mass_complement (μ : Measure (Fin 2)) [IsProbabilityMeasure μ] :
    μ {1} = 1 - μ {0} := by
  have hu : ({0} : Set (Fin 2)) ∪ {1} = Set.univ := by
    ext i
    fin_cases i <;> simp
  have hd : Disjoint ({0} : Set (Fin 2)) {1} := by simp
  have hs : μ {0} + μ {1} = 1 := by
    rw [← measure_union hd (measurableSet_singleton _), hu, measure_univ]
  exact ENNReal.eq_sub_of_add_eq (measure_ne_top μ _) (by simpa [add_comm] using hs)

theorem hardyWeinberg_finite_zygote_counts (μ : Measure (Fin 2)) [IsProbabilityMeasure μ]
    (N : ℕ) (b : AlleleCounts N 3) :
    Measure.pi (fun _ : Fin N => μ.prod μ)
        {z | wfAlleleAllocationCounts N 3 (fun i => diploidZygoteClass (z i)) = b} =
      (Nat.multinomial (Finset.univ : Finset (Fin 3)) b.val : ℝ≥0∞) *
        ∏ i : Fin 3, (![(μ {0})^2, 2 * μ {0} * (1 - μ {0}), (1 - μ {0})^2] : Fin 3 → ℝ≥0∞) i ^ b.val i := by
  rw [pi_allocationCounts (μ.prod μ) N 3 (measurable_of_finite diploidZygoteClass) b]
  have hm := congrFun (zygote_class_masses μ)
  simp only [hm, gamete_mass_complement μ]

theorem hardyWeinberg_finite_zygote_mean (μ : Measure (Fin 2)) [IsProbabilityMeasure μ]
    (N : ℕ) (i : Fin 3) :
    ∫⁻ z : Fin N → Fin 2 × Fin 2,
      ((wfAlleleAllocationCounts N 3 (fun k => diploidZygoteClass (z k))).val i : ℝ≥0∞)
      ∂Measure.pi (fun _ : Fin N => μ.prod μ) =
      (N : ℝ≥0∞) *
        (![(μ {0})^2, 2 * μ {0} * (1 - μ {0}), (1 - μ {0})^2] : Fin 3 → ℝ≥0∞) i := by
  let A := diploidZygoteClass ⁻¹' ({i} : Set (Fin 3))
  have hA : MeasurableSet A := measurable_of_finite diploidZygoteClass (measurableSet_singleton _)
  have hIndicator (k : Fin N) :
      MeasurableSet ((fun z : Fin N → Fin 2 × Fin 2 => z k) ⁻¹' A) :=
    measurable_pi_apply k hA
  have hcount (z : Fin N → Fin 2 × Fin 2) :
      ((wfAlleleAllocationCounts N 3 (fun k => diploidZygoteClass (z k))).val i : ℝ≥0∞)
        = ∑ k : Fin N, (((fun z : Fin N → Fin 2 × Fin 2 => z k) ⁻¹' A).indicator
          (fun _ => (1 : ℝ≥0∞))) z := by
    rw [wfAlleleAllocationCounts_apply, card_eq_sum_ones, sum_filter]
    simp only [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : diploidZygoteClass (z k) = i <;>
      simp [A, h]
  simp only [hcount]
  rw [lintegral_finsetSum]
  · have hterm (k : Fin N) :
        ∫⁻ z, ((fun z : Fin N → Fin 2 × Fin 2 => z k) ⁻¹' A).indicator
          (fun _ => (1 : ℝ≥0∞)) z ∂Measure.pi (fun _ : Fin N => μ.prod μ) =
            (μ.prod μ) A := by
      rw [lintegral_indicator (hIndicator k), lintegral_const, one_mul, Measure.restrict_apply_univ]
      exact (measurePreserving_eval (fun _ : Fin N => μ.prod μ) k).measure_preimage
        hA.nullMeasurableSet
    simp only [hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm := congrFun (zygote_class_masses μ) i
    simp only [A, hm, gamete_mass_complement μ]
  · intro k _
    exact measurable_const.indicator (hIndicator k)

end Rhone.MarkovChain
