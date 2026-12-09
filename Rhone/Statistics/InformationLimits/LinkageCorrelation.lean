/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.DependenceBudget.Transfer
public import Rhone.Statistics.DependentPairedTest.FiniteProbability
public import Rhone.Statistics.DependentPairedTest.FiniteProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Correlated uncertainty quantification under linkage and single-pedigree dependence -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace Rhone.Statistics.InformationLimits

open DependenceBudget DependentPairedTest

section CompositeBudget

variable {X : Type*} [Fintype X]

theorem totalVariation_nonneg (P Q : Law X) : 0 ≤ totalVariation P Q := by
  unfold totalVariation
  apply div_nonneg
  · exact Finset.sum_nonneg fun x _ => abs_nonneg _
  · norm_num

theorem totalVariation_symm (P Q : Law X) : totalVariation P Q = totalVariation Q P := by
  unfold totalVariation
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  exact abs_sub_comm _ _

theorem totalVariation_triangle (P Q R : Law X) :
    totalVariation P R ≤ totalVariation P Q + totalVariation Q R := by
  unfold totalVariation
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro x _
  exact abs_sub_le (P.mass x) (Q.mass x) (R.mass x)

theorem probability_eq_rejection_indicator (P : Law X) (A : X → Prop) :
    probability P A = rejection P (fun x => by classical exact if A x then 1 else 0) := by
  classical
  unfold probability rejection
  apply Finset.sum_congr rfl
  intro x _
  by_cases hA : A x <;> simp [hA]

structure CompositeBudget (P_linked_ped P_ped P_iid : Law X) (Δ_LD Δ_ped : ℝ) where
  tv_ld : totalVariation P_linked_ped P_ped ≤ Δ_LD
  tv_ped : totalVariation P_ped P_iid ≤ Δ_ped

theorem compositeBudget_tv_le {P_linked_ped P_ped P_iid : Law X} {Δ_LD Δ_ped : ℝ}
    (B : CompositeBudget P_linked_ped P_ped P_iid Δ_LD Δ_ped) :
    totalVariation P_linked_ped P_iid ≤ Δ_LD + Δ_ped :=
  (totalVariation_triangle P_linked_ped P_ped P_iid).trans (add_le_add B.tv_ld B.tv_ped)

theorem compositeBudget_size_transfer {P_linked_ped P_ped P_iid : Law X} {Δ_LD Δ_ped : ℝ}
    (B : CompositeBudget P_linked_ped P_ped P_iid Δ_LD Δ_ped)
    (φ : X → ℝ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) {α : ℝ}
    (hsize : rejection P_iid φ ≤ α) :
    rejection P_linked_ped φ ≤ α + (Δ_LD + Δ_ped) :=
  size_transfer P_linked_ped P_iid φ hφ hsize (compositeBudget_tv_le B)

theorem compositeBudget_evalue_threshold {P_linked_ped P_ped P_iid : Law X}
    {Δ_LD Δ_ped α : ℝ}
    (B : CompositeBudget P_linked_ped P_ped P_iid Δ_LD Δ_ped)
    (e : X → ℝ) (he_nonneg : ∀ x, 0 ≤ e x) (he_mean : rejection P_iid e ≤ 1)
    (hα : Δ_LD + Δ_ped < α) :
    probability P_linked_ped (fun x => 1 / (α - (Δ_LD + Δ_ped)) ≤ e x) ≤ α := by
  classical
  set β : ℝ := α - (Δ_LD + Δ_ped) with hβ_def
  have hβ : 0 < β := sub_pos.mpr hα
  have ht : 0 < 1 / β := one_div_pos.mpr hβ
  have hiid : probability P_iid (fun x => 1 / β ≤ e x) ≤ β := by
    have hm := finite_markov P_iid e he_nonneg ht
    have hdiv : rejection P_iid e / (1 / β) ≤ β := by
      rw [one_div, div_inv_eq_mul]
      nlinarith
    exact hm.trans hdiv
  let φ : X → ℝ := fun x => if 1 / β ≤ e x then 1 else 0
  have hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1 := by
    intro x
    simp only [φ]
    split_ifs <;> constructor <;> norm_num
  have hiid' : rejection P_iid φ ≤ β := by
    simpa [φ, probability_eq_rejection_indicator] using hiid
  have htrans := compositeBudget_size_transfer B φ hφ hiid'
  have hlink : probability P_linked_ped (fun x => 1 / β ≤ e x) = rejection P_linked_ped φ := by
    simpa [φ] using probability_eq_rejection_indicator P_linked_ped (fun x => 1 / β ≤ e x)
  rw [hlink]
  linarith [htrans, hβ_def]

end CompositeBudget

section SharedAncestryVariance

variable {X : Type*} [Fintype X]

noncomputable def finiteMean (P : Law X) (f : X → ℝ) : ℝ :=
  rejection P f

noncomputable def finiteCov (P : Law X) (f g : X → ℝ) : ℝ :=
  rejection P (fun x => (f x - finiteMean P f) * (g x - finiteMean P g))

noncomputable def finiteVar (P : Law X) (f : X → ℝ) : ℝ :=
  finiteCov P f f

theorem finiteVar_sum_eq {ι : Type*} [Fintype ι] (P : Law X) (U : ι → X → ℝ) :
    finiteVar P (fun x => ∑ j, U j x) = ∑ i, ∑ j, finiteCov P (U i) (U j) := by
  have hmean : finiteMean P (fun x => ∑ j, U j x) = ∑ j, finiteMean P (U j) :=
    expectation_sum P U
  have hdiff : ∀ x, (∑ j, U j x) - finiteMean P (fun x => ∑ j, U j x) =
      ∑ j, (U j x - finiteMean P (U j)) := by
    intro x
    rw [hmean, Finset.sum_sub_distrib]
  unfold finiteVar finiteCov
  simp_rw [hdiff, Finset.sum_mul_sum]
  rw [expectation_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [expectation_sum]

theorem finiteVar_sum_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Law X) (U : ι → X → ℝ) :
    finiteVar P (fun x => ∑ j, U j x) =
      (∑ j, finiteVar P (U j)) +
        ∑ i, ∑ j ∈ Finset.univ.erase i, finiteCov P (U i) (U j) := by
  rw [finiteVar_sum_eq]
  have hsplit : ∀ i : ι,
      ∑ j : ι, finiteCov P (U i) (U j) =
        finiteVar P (U i) + ∑ j ∈ Finset.univ.erase i, finiteCov P (U i) (U j) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rfl
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]

noncomputable def avgPairCorr {w : ℕ} (P : Law X) (U : Fin w → X → ℝ) (v : ℝ) : ℝ :=
  (∑ i : Fin w, ∑ j ∈ Finset.univ.erase i, finiteCov P (U i) (U j) / v) /
    ((w : ℝ) * ((w : ℝ) - 1))

theorem variance_inflation_ratio {w : ℕ} (hw : 2 ≤ w) (P : Law X) (U : Fin w → X → ℝ)
    {v : ℝ} (hv : 0 < v) (hvar : ∀ j, finiteVar P (U j) = v) :
    finiteVar P (fun x => ∑ j, U j x) / (∑ j, finiteVar P (U j)) =
      1 + ((w : ℝ) - 1) * avgPairCorr P U v := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hw)
  have hw1_pos : (0 : ℝ) < (w : ℝ) - 1 := by
    have hw2 : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    linarith
  have hw_ne : (w : ℝ) ≠ 0 := ne_of_gt hw_pos
  have hw1_ne : (w : ℝ) - 1 ≠ 0 := ne_of_gt hw1_pos
  have hv_ne : v ≠ 0 := ne_of_gt hv
  have hdiag : ∑ j : Fin w, finiteVar P (U j) = (w : ℝ) * v := by
    simp [hvar]
  have hoff : ∑ i : Fin w, ∑ j ∈ Finset.univ.erase i, finiteCov P (U i) (U j) / v =
      (∑ i : Fin w, ∑ j ∈ Finset.univ.erase i, finiteCov P (U i) (U j)) / v := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [finiteVar_sum_split, hdiag]
  unfold avgPairCorr
  rw [hoff]
  field_simp [hw_ne, hw1_ne, hv_ne]

theorem diagonal_variance_strictly_underestimates {w : ℕ} (hw : 2 ≤ w) (P : Law X)
    (U : Fin w → X → ℝ) {v : ℝ} (hv : 0 < v) (hvar : ∀ j, finiteVar P (U j) = v)
    (hcorr : 0 < avgPairCorr P U v) :
    ∑ j, finiteVar P (U j) < finiteVar P (fun x => ∑ j, U j x) := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hw)
  have hw1_pos : (0 : ℝ) < (w : ℝ) - 1 := by
    have hw2 : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    linarith
  have hdiag_pos : 0 < ∑ j : Fin w, finiteVar P (U j) := by
    simp only [hvar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_pos hw_pos hv
  have hratio := variance_inflation_ratio hw P U hv hvar
  have hgt : 1 < finiteVar P (fun x => ∑ j, U j x) / (∑ j, finiteVar P (U j)) := by
    rw [hratio]
    nlinarith [mul_pos hw1_pos hcorr]
  exact (one_lt_div hdiag_pos).mp hgt

noncomputable def sharedAncestryLaw : Law Bool where
  mass := fun _ => (1 / 2 : ℝ)
  nonneg := fun _ => by norm_num
  total := by simp

def sharedAncestryScore (w : ℕ) : Fin w → Bool → ℝ :=
  fun _ b => if b then 1 else -1

theorem shared_ancestry_undercoverage_witness {w : ℕ} (hw : 2 ≤ w) {z : ℝ}
    (hz : z < Real.sqrt (w : ℝ)) :
    (∀ j, finiteMean sharedAncestryLaw (sharedAncestryScore w j) = 0) ∧
    (∀ j, finiteVar sharedAncestryLaw (sharedAncestryScore w j) = 1) ∧
    avgPairCorr sharedAncestryLaw (sharedAncestryScore w) 1 = 1 ∧
    probability sharedAncestryLaw
      (fun b => z ≤ |∑ j : Fin w, sharedAncestryScore w j b| / Real.sqrt (w : ℝ)) = 1 := by
  have hmean : ∀ j, finiteMean sharedAncestryLaw (sharedAncestryScore w j) = 0 := by
    intro j
    unfold finiteMean rejection sharedAncestryLaw sharedAncestryScore
    simp
  have hcov : ∀ i j, finiteCov sharedAncestryLaw
      (sharedAncestryScore w i) (sharedAncestryScore w j) = 1 := by
    intro i j
    unfold finiteCov
    rw [hmean i, hmean j]
    unfold rejection sharedAncestryLaw sharedAncestryScore
    simp
    norm_num
  have hvar : ∀ j, finiteVar sharedAncestryLaw (sharedAncestryScore w j) = 1 :=
    fun j => hcov j j
  have hcorr : avgPairCorr sharedAncestryLaw (sharedAncestryScore w) 1 = 1 := by
    unfold avgPairCorr
    have hw_pos : (0 : ℝ) < (w : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hw)
    have hw1_pos : (0 : ℝ) < (w : ℝ) - 1 := by
      have hw2 : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
      linarith
    have hcard : ∀ i : Fin w, ((Finset.univ.erase i).card : ℝ) = (w : ℝ) - 1 := by
      intro i
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      have hw1 : 1 ≤ w := le_trans (by norm_num : 1 ≤ 2) hw
      rw [Nat.cast_sub hw1]
      simp
    simp only [hcov, div_one, Finset.sum_const, nsmul_eq_mul, mul_one, hcard,
      Finset.card_univ, Fintype.card_fin]
    have hdenom : (w : ℝ) * ((w : ℝ) - 1) ≠ 0 := mul_ne_zero (ne_of_gt hw_pos) (ne_of_gt hw1_pos)
    exact div_self hdenom
  have hprob : probability sharedAncestryLaw
      (fun b => z ≤ |∑ j : Fin w, sharedAncestryScore w j b| / Real.sqrt (w : ℝ)) = 1 := by
    have hw_nonneg : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
    have hsqrt_pos : 0 < Real.sqrt (w : ℝ) := by
      apply Real.sqrt_pos.mpr
      exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hw)
    have hall : ∀ b : Bool,
        z ≤ |∑ j : Fin w, sharedAncestryScore w j b| / Real.sqrt (w : ℝ) := by
      intro b
      have hval : |∑ j : Fin w, sharedAncestryScore w j b| / Real.sqrt (w : ℝ) =
          Real.sqrt (w : ℝ) := by
        cases b
        · simp only [sharedAncestryScore, Bool.false_eq_true, ↓reduceIte,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_neg, mul_one, abs_neg, abs_of_nonneg hw_nonneg]
          rw [div_eq_iff (ne_of_gt hsqrt_pos), Real.mul_self_sqrt hw_nonneg]
        · simp only [sharedAncestryScore, ↓reduceIte, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            abs_of_nonneg hw_nonneg]
          rw [div_eq_iff (ne_of_gt hsqrt_pos), Real.mul_self_sqrt hw_nonneg]
      rw [hval]
      exact le_of_lt hz
    classical
    unfold probability
    simp only [hall, ↓reduceIte]
    exact sharedAncestryLaw.total
  exact ⟨hmean, hvar, hcorr, hprob⟩

end SharedAncestryVariance

section VovkWang

def convexEValue {Ω : Type*} {L : ℕ} (w : Fin L → ℝ) (E : Fin L → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ ℓ, w ℓ * E ℓ ω

theorem vovk_wang_convex_evalue_finite {X : Type*} [Fintype X] {L : ℕ}
    (P : Law X) (w : Fin L → ℝ) (E : Fin L → X → ℝ)
    (hw_nonneg : ∀ ℓ, 0 ≤ w ℓ) (hw_sum : ∑ ℓ, w ℓ = 1)
    (hNonneg : ∀ ℓ x, 0 ≤ E ℓ x) (hMean : ∀ ℓ, rejection P (E ℓ) ≤ 1) :
    (∀ x, 0 ≤ convexEValue w E x) ∧
    rejection P (convexEValue w E) ≤ 1 ∧
    ∀ {α : ℝ}, 0 < α → probability P (fun x => 1 / α ≤ convexEValue w E x) ≤ α := by
  have hcn : ∀ x, 0 ≤ convexEValue w E x := fun x =>
    Finset.sum_nonneg fun ℓ _ => mul_nonneg (hw_nonneg ℓ) (hNonneg ℓ x)
  have hcm : rejection P (convexEValue w E) ≤ 1 := by
    have hlin : rejection P (convexEValue w E) = ∑ ℓ, w ℓ * rejection P (E ℓ) := by
      unfold convexEValue
      rw [expectation_sum]
      apply Finset.sum_congr rfl
      intro ℓ _
      unfold rejection
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [hlin, ← hw_sum]
    apply Finset.sum_le_sum
    intro ℓ _
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hMean ℓ) (hw_nonneg ℓ)
  refine ⟨hcn, hcm, ?_⟩
  intro α hα
  have hm := finite_markov P (convexEValue w E) hcn (one_div_pos.mpr hα)
  have hdiv : rejection P (convexEValue w E) / (1 / α) ≤ α := by
    rw [one_div, div_inv_eq_mul]
    nlinarith
  exact hm.trans hdiv

theorem vovk_wang_convex_evalue_measure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {L : ℕ}
    (w : Fin L → ℝ) (E : Fin L → Ω → ℝ)
    (hw_nonneg : ∀ ℓ, 0 ≤ w ℓ) (hw_sum : ∑ ℓ, w ℓ = 1)
    (hInt : ∀ ℓ, Integrable (E ℓ) μ)
    (hNonneg : ∀ ℓ ω, 0 ≤ E ℓ ω)
    (hMean : ∀ ℓ, ∫ ω, E ℓ ω ∂μ ≤ 1) :
    Integrable (convexEValue w E) μ ∧
    (∀ ω, 0 ≤ convexEValue w E ω) ∧
    (∫ ω, convexEValue w E ω ∂μ ≤ 1) ∧
    ∀ {α : ℝ}, 0 < α → μ.real {ω | 1 / α ≤ convexEValue w E ω} ≤ α := by
  have hInt_term : ∀ ℓ, Integrable (fun ω => w ℓ * E ℓ ω) μ :=
    fun ℓ => (hInt ℓ).const_mul (w ℓ)
  have hInt_avg : Integrable (convexEValue w E) μ :=
    integrable_finsetSum Finset.univ fun ℓ _ => hInt_term ℓ
  have hcn : ∀ ω, 0 ≤ convexEValue w E ω := fun ω =>
    Finset.sum_nonneg fun ℓ _ => mul_nonneg (hw_nonneg ℓ) (hNonneg ℓ ω)
  have hcm : ∫ ω, convexEValue w E ω ∂μ ≤ 1 := by
    have hlin : ∫ ω, convexEValue w E ω ∂μ = ∑ ℓ, w ℓ * ∫ ω, E ℓ ω ∂μ := by
      unfold convexEValue
      rw [integral_finsetSum Finset.univ fun ℓ _ => hInt_term ℓ]
      apply Finset.sum_congr rfl
      intro ℓ _
      exact integral_const_mul (w ℓ) (E ℓ)
    rw [hlin, ← hw_sum]
    apply Finset.sum_le_sum
    intro ℓ _
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hMean ℓ) (hw_nonneg ℓ)
  refine ⟨hInt_avg, hcn, hcm, ?_⟩
  intro α hα
  have hm := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hcn) hInt_avg (1 / α)
  have h1 : (1 / α) * μ.real {ω | 1 / α ≤ convexEValue w E ω} ≤ 1 := hm.trans hcm
  have h2 : μ.real {ω | 1 / α ≤ convexEValue w E ω} ≤ 1 * α := by
    have := (mul_le_mul_iff_of_pos_left hα).mpr h1
    rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hα), one_mul] at this
    linarith
  linarith

noncomputable def topkIndicatorEValue {X : Type*} {L : ℕ}
    (k : ℕ) (t : ℝ) (E : Fin L → X → ℝ) (x : X) : ℝ := by
  classical
  exact if k ≤ (Finset.univ.filter (fun ℓ : Fin L => t ≤ E ℓ x)).card
    then (k : ℝ) * t / (L : ℝ) else 0

theorem vovk_wang_topk_evalue {X : Type*} [Fintype X] {L : ℕ} (hL : 0 < L)
    (P : Law X) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (E : Fin L → X → ℝ)
    (hNonneg : ∀ ℓ x, 0 ≤ E ℓ x) (hMean : ∀ ℓ, rejection P (E ℓ) ≤ 1) :
    (∀ x, 0 ≤ topkIndicatorEValue k t E x) ∧
    rejection P (topkIndicatorEValue k t E) ≤ 1 := by
  classical
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hNonneg_top : ∀ x, 0 ≤ topkIndicatorEValue k t E x := by
    intro x
    unfold topkIndicatorEValue
    split_ifs
    · exact div_nonneg (mul_nonneg (Nat.cast_nonneg k) ht) (le_of_lt hL_pos)
    · exact le_rfl
  let w : Fin L → ℝ := fun _ => (L : ℝ)⁻¹
  have hw_nonneg : ∀ ℓ : Fin L, 0 ≤ w ℓ := fun _ => inv_nonneg.mpr (le_of_lt hL_pos)
  have hw_sum : ∑ ℓ : Fin L, w ℓ = 1 := by
    simp [w, mul_inv_cancel₀ (ne_of_gt hL_pos)]
  have hle : ∀ x, topkIndicatorEValue k t E x ≤ convexEValue w E x := by
    intro x
    unfold topkIndicatorEValue convexEValue
    set S : Finset (Fin L) := Finset.univ.filter (fun ℓ : Fin L => t ≤ E ℓ x)
    have hsum_eq : ∑ ℓ : Fin L, w ℓ * E ℓ x = (∑ ℓ : Fin L, E ℓ x) / (L : ℝ) := by
      simp [w, ← Finset.mul_sum, div_eq_inv_mul]
    rw [hsum_eq]
    split_ifs with hk
    · apply div_le_div_of_nonneg_right _ (le_of_lt hL_pos)
      have hk_real : (k : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hk
      calc
        (k : ℝ) * t ≤ (S.card : ℝ) * t := mul_le_mul_of_nonneg_right hk_real ht
        _ = ∑ _ℓ ∈ S, t := by simp
        _ ≤ ∑ ℓ ∈ S, E ℓ x := by
          apply Finset.sum_le_sum
          intro ℓ hℓ
          exact (Finset.mem_filter.mp hℓ).2
        _ ≤ ∑ ℓ : Fin L, E ℓ x := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro ℓ
          exact hNonneg ℓ x
    · exact div_nonneg (Finset.sum_nonneg fun ℓ _ => hNonneg ℓ x) (le_of_lt hL_pos)
  have hdom : rejection P (topkIndicatorEValue k t E) ≤ rejection P (convexEValue w E) := by
    unfold rejection
    apply Finset.sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_left (hle x) (P.nonneg x)
  have hvw := (vovk_wang_convex_evalue_finite P w E hw_nonneg hw_sum hNonneg hMean).2.1
  exact ⟨hNonneg_top, hdom.trans hvw⟩

theorem vovk_wang_k_of_L_rejection_le {X : Type*} [Fintype X] {L k : ℕ}
    (hk : 1 ≤ k) (hkL : k ≤ L) (P : Law X) (E : Fin L → X → ℝ)
    (hNonneg : ∀ ℓ x, 0 ≤ E ℓ x) (hMean : ∀ ℓ, rejection P (E ℓ) ≤ 1)
    {α : ℝ} (hα : 0 < α) :
    probability P (fun x =>
      k ≤ (Finset.univ.filter (fun ℓ : Fin L => (L : ℝ) / ((k : ℝ) * α) ≤ E ℓ x)).card) ≤ α := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) hk)
  have hL : 0 < L := lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : 0 < 1) hk) hkL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  set t : ℝ := (L : ℝ) / ((k : ℝ) * α) with ht_def
  have ht : 0 ≤ t := div_nonneg (le_of_lt hL_pos) (le_of_lt (mul_pos hk_pos hα))
  have htop := vovk_wang_topk_evalue hL P k ht E hNonneg hMean
  have hkt : (k : ℝ) * t / (L : ℝ) = 1 / α := by
    rw [ht_def]
    field_simp [ne_of_gt hk_pos, ne_of_gt hL_pos, ne_of_gt hα]
  have hmono : ∀ x,
      k ≤ (Finset.univ.filter (fun ℓ : Fin L => t ≤ E ℓ x)).card →
      1 / α ≤ topkIndicatorEValue k t E x := by
    intro x hx
    unfold topkIndicatorEValue
    simp only [hx, ↓reduceIte, hkt, le_rfl]
  have hprob := probability_mono P hmono
  have hmarkov := finite_markov P (topkIndicatorEValue k t E) htop.1 (one_div_pos.mpr hα)
  have hbound : rejection P (topkIndicatorEValue k t E) / (1 / α) ≤ α := by
    rw [one_div, div_inv_eq_mul]
    nlinarith [htop.2]
  exact hprob.trans (hmarkov.trans hbound)

end VovkWang

section BlockThinned

private theorem prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

noncomputable def oddEvenEValue {X : Type*} (K : ℕ) (E : ℕ → X → ℝ) (x : X) : ℝ :=
  (1 / 2 : ℝ) * ((∏ b : Fin K, E (2 * b.1) x) + (∏ b : Fin K, E (2 * b.1 + 1) x))

noncomputable def strideThinnedEValue {X : Type*} (m K_eff : ℕ) (E : ℕ → X → ℝ) (x : X) : ℝ :=
  (m : ℝ)⁻¹ * ∑ r : Fin m, ∏ b : Fin K_eff, E (m * b.1 + r.1) x

theorem oddEvenEValue_eq_strideThinned {X : Type*} (K : ℕ) (E : ℕ → X → ℝ) (x : X) :
    oddEvenEValue K E x = strideThinnedEValue 2 K E x := by
  unfold oddEvenEValue strideThinnedEValue
  rw [Fin.sum_univ_two]
  simp [one_div]

variable {X : Type*} [Fintype X]

theorem stride_thinned_evalue_valid {m K_eff : ℕ} (hm : 0 < m)
    (P : Law X) (E : ℕ → X → ℝ)
    (hNonneg : ∀ i x, 0 ≤ E i x)
    (hMean : ∀ i, rejection P (E i) ≤ 1)
    (hFactor : ∀ r : Fin m,
      rejection P (fun x => ∏ b : Fin K_eff, E (m * b.1 + r.1) x) =
        ∏ b : Fin K_eff, rejection P (E (m * b.1 + r.1))) :
    (∀ x, 0 ≤ strideThinnedEValue m K_eff E x) ∧
    rejection P (strideThinnedEValue m K_eff E) ≤ 1 ∧
    ∀ {α : ℝ}, 0 < α → probability P (fun x => 1 / α ≤ strideThinnedEValue m K_eff E x) ≤ α := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let w : Fin m → ℝ := fun _ => (m : ℝ)⁻¹
  let E_cls : Fin m → X → ℝ := fun r x => ∏ b : Fin K_eff, E (m * b.1 + r.1) x
  have hw_nonneg : ∀ r : Fin m, 0 ≤ w r := fun _ => inv_nonneg.mpr (le_of_lt hm_pos)
  have hw_sum : ∑ r : Fin m, w r = 1 := by
    simp [w, mul_inv_cancel₀ (ne_of_gt hm_pos)]
  have hE_nonneg : ∀ r x, 0 ≤ E_cls r x := fun r x =>
    Finset.prod_nonneg fun b _ => hNonneg (m * b.1 + r.1) x
  have hE_mean : ∀ r : Fin m, rejection P (E_cls r) ≤ 1 := by
    intro r
    rw [hFactor r]
    exact prod_le_one_of_nonneg Finset.univ
      (fun b : Fin K_eff => rejection P (E (m * b.1 + r.1)))
      (fun b _ => Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (hNonneg _ x))
      (fun b _ => hMean (m * b.1 + r.1))
  have hEq : strideThinnedEValue m K_eff E = convexEValue w E_cls := by
    funext x
    unfold strideThinnedEValue convexEValue
    simp [w, E_cls, Finset.mul_sum]
  rw [hEq]
  exact vovk_wang_convex_evalue_finite P w E_cls hw_nonneg hw_sum hE_nonneg hE_mean

theorem odd_even_thinned_evalue_valid {K : ℕ}
    (P : Law X) (E : ℕ → X → ℝ)
    (hNonneg : ∀ i x, 0 ≤ E i x)
    (hMean : ∀ i, rejection P (E i) ≤ 1)
    (hEven : rejection P (fun x => ∏ b : Fin K, E (2 * b.1) x) =
      ∏ b : Fin K, rejection P (E (2 * b.1)))
    (hOdd : rejection P (fun x => ∏ b : Fin K, E (2 * b.1 + 1) x) =
      ∏ b : Fin K, rejection P (E (2 * b.1 + 1))) :
    (∀ x, 0 ≤ oddEvenEValue K E x) ∧
    rejection P (oddEvenEValue K E) ≤ 1 ∧
    ∀ {α : ℝ}, 0 < α → probability P (fun x => 1 / α ≤ oddEvenEValue K E x) ≤ α := by
  have hFactor : ∀ r : Fin 2,
      rejection P (fun x => ∏ b : Fin K, E (2 * b.1 + r.1) x) =
        ∏ b : Fin K, rejection P (E (2 * b.1 + r.1)) := by
    intro r
    fin_cases r
    · simpa using hEven
    · simpa using hOdd
  have hEq : oddEvenEValue K E = strideThinnedEValue 2 K E := by
    funext x
    exact oddEvenEValue_eq_strideThinned K E x
  rw [hEq]
  exact stride_thinned_evalue_valid (by norm_num : 0 < 2) P E hNonneg hMean hFactor

def superblockEValue {B : Type*} (m K_eff : ℕ) (hm : 0 < m)
    (e_sub : Fin K_eff → Fin m → B → ℝ) (i : ℕ) (x : Fin K_eff → B) : ℝ :=
  if h : i / m < K_eff then
    e_sub ⟨i / m, h⟩ ⟨i % m, Nat.mod_lt i hm⟩ (x ⟨i / m, h⟩)
  else 1

theorem superblockEValue_apply {B : Type*} (m K_eff : ℕ) (hm : 0 < m)
    (e_sub : Fin K_eff → Fin m → B → ℝ) (b : Fin K_eff) (r : Fin m) (x : Fin K_eff → B) :
    superblockEValue m K_eff hm e_sub (m * b.1 + r.1) x = e_sub b r (x b) := by
  unfold superblockEValue
  have hdiv : (m * b.1 + r.1) / m = b.1 := by
    rw [Nat.mul_add_div hm, Nat.div_eq_of_lt r.2, add_zero]
  have hmod : (m * b.1 + r.1) % m = r.1 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
  have hlt : (m * b.1 + r.1) / m < K_eff := by
    rw [hdiv]
    exact b.2
  simp only [hlt, ↓reduceDIte]
  have hb : (⟨(m * b.1 + r.1) / m, hlt⟩ : Fin K_eff) = b := Fin.ext hdiv
  have hr : (⟨(m * b.1 + r.1) % m, Nat.mod_lt _ hm⟩ : Fin m) = r := Fin.ext hmod
  simp only [hb, hr]

theorem stride_thinned_product_law_valid {B : Type*} [Fintype B] {m K_eff : ℕ} (hm : 0 < m)
    (P_block : Law B) (e_sub : Fin K_eff → Fin m → B → ℝ)
    (hNonneg : ∀ b r y, 0 ≤ e_sub b r y)
    (hMean : ∀ b r, rejection P_block (e_sub b r) ≤ 1) :
    (∀ x, 0 ≤ strideThinnedEValue m K_eff (superblockEValue m K_eff hm e_sub) x) ∧
    rejection (iid P_block K_eff)
      (strideThinnedEValue m K_eff (superblockEValue m K_eff hm e_sub)) ≤ 1 ∧
    ∀ {α : ℝ}, 0 < α →
      probability (iid P_block K_eff)
        (fun x => 1 / α ≤ strideThinnedEValue m K_eff (superblockEValue m K_eff hm e_sub) x) ≤
        α := by
  let E := superblockEValue m K_eff hm e_sub
  have hE_nonneg : ∀ i x, 0 ≤ E i x := by
    intro i x
    unfold E superblockEValue
    split_ifs with h
    · exact hNonneg _ _ _
    · norm_num
  have hE_mean : ∀ i, rejection (iid P_block K_eff) (E i) ≤ 1 := by
    intro i
    unfold E superblockEValue
    split_ifs with h
    · rw [expectation_coordinate P_block K_eff (e_sub ⟨i / m, h⟩ ⟨i % m, Nat.mod_lt i hm⟩)
        ⟨i / m, h⟩]
      exact hMean _ _
    · rw [expectation_const]
  have hFactor : ∀ r : Fin m,
      rejection (iid P_block K_eff) (fun x => ∏ b : Fin K_eff, E (m * b.1 + r.1) x) =
        ∏ b : Fin K_eff, rejection (iid P_block K_eff) (E (m * b.1 + r.1)) := by
    intro r
    have hfun : (fun x : Fin K_eff → B => ∏ b : Fin K_eff, E (m * b.1 + r.1) x) =
        fun x => ∏ b : Fin K_eff, e_sub b r (x b) := by
      funext x
      apply Finset.prod_congr rfl
      intro b _
      exact superblockEValue_apply m K_eff hm e_sub b r x
    rw [hfun, expectation_product P_block K_eff (fun b => e_sub b r)]
    apply Finset.prod_congr rfl
    intro b _
    have hcoord : E (m * b.1 + r.1) = fun x : Fin K_eff → B => e_sub b r (x b) := by
      funext x
      exact superblockEValue_apply m K_eff hm e_sub b r x
    rw [hcoord, expectation_coordinate P_block K_eff (e_sub b r) b]
  exact stride_thinned_evalue_valid hm (iid P_block K_eff) E hE_nonneg hE_mean hFactor

end BlockThinned

section PossibilityConfidenceSetAndHorizon

variable {X : Type*} [Fintype X]

def possibilitySet {Θ : Type*} (E : Θ → X → ℝ) (α : ℝ) (x : X) : Set Θ :=
  {θ | E θ x < 1 / α}

theorem correlated_confidence_set_soundness {Θ : Type*} (P : Law X) (E : Θ → X → ℝ) (θ₀ : Θ)
    (hNonneg : ∀ x, 0 ≤ E θ₀ x) (hMean : rejection P (E θ₀) ≤ 1)
    {α : ℝ} (hα : 0 < α) :
    1 - α ≤ probability P (fun x => θ₀ ∈ possibilitySet E α x) := by
  have hcomp : probability P (fun x => θ₀ ∈ possibilitySet E α x) =
      1 - probability P (fun x => 1 / α ≤ E θ₀ x) := by
    have heq : (fun x => θ₀ ∈ possibilitySet E α x) = (fun x => ¬ (1 / α ≤ E θ₀ x)) := by
      funext x
      simp [possibilitySet]
    rw [heq, probability_complement]
  rw [hcomp]
  have hm := finite_markov P (E θ₀) hNonneg (one_div_pos.mpr hα)
  have hdiv : rejection P (E θ₀) / (1 / α) ≤ α := by
    rw [one_div, div_inv_eq_mul]
    nlinarith
  have hle : probability P (fun x => 1 / α ≤ E θ₀ x) ≤ α := hm.trans hdiv
  linarith

theorem correlated_confidence_set_soundness_vovk_wang {Θ : Type*} {L : ℕ}
    (P : Law X) (w : Fin L → ℝ) (E_comp : Θ → Fin L → X → ℝ) (θ₀ : Θ)
    (hw_nonneg : ∀ ℓ, 0 ≤ w ℓ) (hw_sum : ∑ ℓ, w ℓ = 1)
    (hNonneg : ∀ ℓ x, 0 ≤ E_comp θ₀ ℓ x) (hMean : ∀ ℓ, rejection P (E_comp θ₀ ℓ) ≤ 1)
    {α : ℝ} (hα : 0 < α) :
    1 - α ≤ probability P (fun x => θ₀ ∈ possibilitySet (fun θ => convexEValue w (E_comp θ)) α x) :=
  let h := vovk_wang_convex_evalue_finite P w (E_comp θ₀) hw_nonneg hw_sum hNonneg hMean
  correlated_confidence_set_soundness P (fun θ => convexEValue w (E_comp θ)) θ₀ h.1 h.2.1 hα

theorem correlated_confidence_set_soundness_stride_thinned {Θ : Type*} {m K_eff : ℕ} (hm : 0 < m)
    (P : Law X) (E_block : Θ → ℕ → X → ℝ) (θ₀ : Θ)
    (hNonneg : ∀ i x, 0 ≤ E_block θ₀ i x)
    (hMean : ∀ i, rejection P (E_block θ₀ i) ≤ 1)
    (hFactor : ∀ r : Fin m,
      rejection P (fun x => ∏ b : Fin K_eff, E_block θ₀ (m * b.1 + r.1) x) =
        ∏ b : Fin K_eff, rejection P (E_block θ₀ (m * b.1 + r.1)))
    {α : ℝ} (hα : 0 < α) :
    1 - α ≤ probability P
      (fun x => θ₀ ∈ possibilitySet (fun θ => strideThinnedEValue m K_eff (E_block θ)) α x) :=
  let h := stride_thinned_evalue_valid hm P (E_block θ₀) hNonneg hMean hFactor
  correlated_confidence_set_soundness P (fun θ => strideThinnedEValue m K_eff (E_block θ)) θ₀ h.1 h.2.1 hα

theorem correlated_confidence_set_soundness_composite_budget {Θ : Type*}
    {P_linked_ped P_ped P_iid : Law X} {Δ_LD Δ_ped α : ℝ}
    (B : CompositeBudget P_linked_ped P_ped P_iid Δ_LD Δ_ped)
    (E : Θ → X → ℝ) (θ₀ : Θ)
    (hNonneg : ∀ x, 0 ≤ E θ₀ x) (hMean : rejection P_iid (E θ₀) ≤ 1)
    (hα : Δ_LD + Δ_ped < α) :
    1 - α ≤ probability P_linked_ped (fun x => θ₀ ∈ possibilitySet E (α - (Δ_LD + Δ_ped)) x) := by
  have hcomp : probability P_linked_ped (fun x => θ₀ ∈ possibilitySet E (α - (Δ_LD + Δ_ped)) x) =
      1 - probability P_linked_ped (fun x => 1 / (α - (Δ_LD + Δ_ped)) ≤ E θ₀ x) := by
    have heq : (fun x => θ₀ ∈ possibilitySet E (α - (Δ_LD + Δ_ped)) x) =
        (fun x => ¬ (1 / (α - (Δ_LD + Δ_ped)) ≤ E θ₀ x)) := by
      funext x
      simp [possibilitySet]
    rw [heq, probability_complement]
  rw [hcomp]
  have hle := compositeBudget_evalue_threshold B (E θ₀) hNonneg hMean hα
  linarith

omit [Fintype X] in
theorem stride_thinned_log_growth_lower {m K_eff : ℕ} (hm : 0 < m)
    (E : ℕ → X → ℝ) (x : X) (g : ℝ)
    (hNonneg : ∀ i, 0 ≤ E i x)
    (hclass : ∃ r₀ : Fin m,
      (∀ b : Fin K_eff, 0 < E (m * b.1 + r₀.1) x) ∧
      (K_eff : ℝ) * g ≤ ∑ b : Fin K_eff, Real.log (E (m * b.1 + r₀.1) x)) :
    (K_eff : ℝ) * g - Real.log (m : ℝ) ≤ Real.log (strideThinnedEValue m K_eff E x) := by
  rcases hclass with ⟨r₀, hpos, hgrowth⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hprod_pos : 0 < ∏ b : Fin K_eff, E (m * b.1 + r₀.1) x :=
    Finset.prod_pos fun b _ => hpos b
  have hsum_ge : ∏ b : Fin K_eff, E (m * b.1 + r₀.1) x ≤
      ∑ r : Fin m, ∏ b : Fin K_eff, E (m * b.1 + r.1) x := by
    exact Finset.single_le_sum
      (f := fun r : Fin m => ∏ b : Fin K_eff, E (m * b.1 + r.1) x)
      (fun r _ => Finset.prod_nonneg fun (b : Fin K_eff) _ => hNonneg (m * b.1 + r.1))
      (Finset.mem_univ r₀)
  have hval_ge : (∏ b : Fin K_eff, E (m * b.1 + r₀.1) x) / (m : ℝ) ≤
      strideThinnedEValue m K_eff E x := by
    unfold strideThinnedEValue
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr (le_of_lt hm_pos))
  have hlog_mono : Real.log ((∏ b : Fin K_eff, E (m * b.1 + r₀.1) x) / (m : ℝ)) ≤
      Real.log (strideThinnedEValue m K_eff E x) :=
    Real.log_le_log (div_pos hprod_pos hm_pos) hval_ge
  have hlog_div : Real.log ((∏ b : Fin K_eff, E (m * b.1 + r₀.1) x) / (m : ℝ)) =
      (∑ b : Fin K_eff, Real.log (E (m * b.1 + r₀.1) x)) - Real.log (m : ℝ) := by
    rw [Real.log_div (ne_of_gt hprod_pos) (ne_of_gt hm_pos),
      Real.log_prod fun b _ => ne_of_gt (hpos b)]
  linarith

theorem pedigree_horizon_saturation {P_linked_ped P_ped P_iid : Law X}
    {Δ_LD Δ_ped α : ℝ}
    (B : CompositeBudget P_linked_ped P_ped P_iid Δ_LD Δ_ped)
    (hped : α ≤ Δ_ped) :
    α - (Δ_LD + Δ_ped) ≤ 0 ∧
      ∀ {α_iid : ℝ}, α_iid + (Δ_LD + Δ_ped) ≤ α → α_iid ≤ 0 := by
  have hld_nonneg : 0 ≤ Δ_LD :=
    (totalVariation_nonneg P_linked_ped P_ped).trans B.tv_ld
  constructor
  · linarith
  · intro α_iid h
    linarith

theorem pedigree_horizon_sharp_witness {α Δ_ped : ℝ}
    (hα : 0 < α) (hped : α ≤ Δ_ped) (hped1 : Δ_ped ≤ 1) :
    ∃ (P_ped P_iid : Law Bool) (A : Bool → Prop),
      totalVariation P_ped P_iid = Δ_ped ∧
      probability P_iid A = 0 ∧
      probability P_ped A = Δ_ped ∧
      α ≤ probability P_ped A := by
  have hΔ0 : 0 ≤ Δ_ped := le_trans (le_of_lt hα) hped
  let P_iid : Law Bool :=
    { mass := fun b => if b then 0 else 1
      nonneg := fun b => by cases b <;> norm_num
      total := by simp }
  let P_ped : Law Bool :=
    { mass := fun b => if b then Δ_ped else 1 - Δ_ped
      nonneg := fun b => by cases b <;> simp <;> linarith
      total := by simp }
  refine ⟨P_ped, P_iid, fun b => b = true, ?_, ?_, ?_, ?_⟩
  · unfold totalVariation
    simp only [Fintype.sum_bool, P_ped, P_iid, ↓reduceIte, Bool.false_eq_true,
      sub_zero, sub_sub_cancel_left, abs_neg, abs_of_nonneg hΔ0]
    ring
  · classical
    unfold probability
    simp [P_iid]
  · classical
    unfold probability
    simp [P_ped]
  · classical
    unfold probability
    simp [P_ped, hped]

end PossibilityConfidenceSetAndHorizon

end Rhone.Statistics.InformationLimits
