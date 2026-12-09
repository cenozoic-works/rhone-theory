/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Dynamics.PedigreeKinship
public import Rhone.Statistics.InfinitesimalPedigree
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Diploid quenched infinitesimal model on unlinked loci

Source: barton_etheridge_veber2017, secs. 2–3. -/

@[expose] public section

namespace Rhone.Statistics.InfinitesimalModel

open MeasureTheory ProbabilityTheory Rhone.Combinatorics Filter Topology
open scoped ENNReal NNReal

/-- Source: barton_etheridge_veber2017, sec. 2. -/
abbrev DiploidGenotype (M : ℕ) : Type := Fin M → ℝ × ℝ

/-- Source: barton_etheridge_veber2017, sec. 2. -/
abbrev MeiosisSpace (M : ℕ) : Type := (Fin M → Bool) × (Fin M → Bool)

/-- Source: barton_etheridge_veber2017, sec. 2. -/
noncomputable def meiosisLaw (M : ℕ) : Measure (MeiosisSpace M) :=
  (PMF.uniformOfFintype (MeiosisSpace M)).toMeasure

instance meiosisLaw_isProbabilityMeasure (M : ℕ) : IsProbabilityMeasure (meiosisLaw M) := by
  unfold meiosisLaw
  infer_instance

/-- Source: barton_etheridge_veber2017, sec. 2. -/
def traitValue {M : ℕ} (α : Fin M → ℝ) (g : DiploidGenotype M) : ℝ :=
  ∑ k, α k * ((g k).1 + (g k).2)

/-- Source: barton_etheridge_veber2017, sec. 2. -/
def offspringGenotype {M : ℕ} (P₁ P₂ : DiploidGenotype M) (ω : MeiosisSpace M) :
    DiploidGenotype M :=
  fun k => (if ω.1 k then (P₁ k).1 else (P₁ k).2, if ω.2 k then (P₂ k).1 else (P₂ k).2)

/-- Source: barton_etheridge_veber2017, sec. 2. -/
def alleleDiff {M : ℕ} (P : DiploidGenotype M) (k : Fin M) : ℝ :=
  (P k).1 - (P k).2

/-- Source: barton_etheridge_veber2017, sec. 2. -/
noncomputable def segregationResidualDip {M : ℕ} (α : Fin M → ℝ) (P₁ P₂ : DiploidGenotype M)
    (ω : MeiosisSpace M) : ℝ :=
  traitValue α (offspringGenotype P₁ P₂ ω) - (traitValue α P₁ + traitValue α P₂) / 2

/-- Source: barton_etheridge_veber2017, sec. 2. -/
noncomputable def condSegVar {M : ℕ} (α : Fin M → ℝ) (P₁ P₂ : DiploidGenotype M) : ℝ :=
  (1 / 4 : ℝ) * ∑ k, α k ^ 2 * (alleleDiff P₁ k ^ 2 + alleleDiff P₂ k ^ 2)

/-- Source: barton_etheridge_veber2017, sec. 2. -/
noncomputable def heterozygosityIndicator {M : ℕ} (P : DiploidGenotype M) (k : Fin M) : ℝ :=
  open Classical in
  if (P k).1 = (P k).2 then 0 else 1

private theorem card_meiosisSpace (M : ℕ) :
    Fintype.card (MeiosisSpace M) = 2 ^ (2 * M) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← pow_add, two_mul]

private theorem integral_meiosisLaw {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : MeiosisSpace M → E) :
    (∫ ω, f ω ∂(meiosisLaw M)) = ((2 ^ (2 * M) : ℝ)⁻¹) • ∑ ω : MeiosisSpace M, f ω := by
  unfold meiosisLaw
  rw [PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply, card_meiosisSpace, ENNReal.toReal_inv,
    Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ← Finset.smul_sum]

theorem segregationResidualDip_eq_sum {M : ℕ} (α : Fin M → ℝ) (P₁ P₂ : DiploidGenotype M)
    (ω : MeiosisSpace M) :
    segregationResidualDip α P₁ P₂ ω =
      ∑ k, (α k * alleleDiff P₁ k / 2 * (if ω.1 k then (1 : ℝ) else -1) +
        α k * alleleDiff P₂ k / 2 * (if ω.2 k then (1 : ℝ) else -1)) := by
  unfold segregationResidualDip traitValue offspringGenotype alleleDiff
  rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases ω.1 k <;> cases ω.2 k <;>
    simp only [ite_true, ite_false, Bool.false_eq_true] <;> ring

theorem segregationResidual_eq_segregationResidualDip {n M : ℕ} (P : Pedigree n) {i : Fin n}
    {p : Fin n × Fin n} (hi : P.parents i = some p) (α : Fin M → ℝ)
    (P₁ P₂ : DiploidGenotype M) (ω : MeiosisSpace M) (z : Fin n → ℝ)
    (hzi : z i = traitValue α (offspringGenotype P₁ P₂ ω))
    (hz₁ : z p.1 = traitValue α P₁) (hz₂ : z p.2 = traitValue α P₂) :
    Rhone.Statistics.segregationResidual P z i = segregationResidualDip α P₁ P₂ ω := by
  simp only [Rhone.Statistics.segregationResidual, hi, hzi, hz₁, hz₂, segregationResidualDip]

private theorem sum_bool_fun_prod {M : ℕ} {R : Type*} [CommSemiring R]
    (F : Fin M → Bool → R) :
    (∑ ξ : Fin M → Bool, ∏ k : Fin M, F k (ξ k)) = ∏ k : Fin M, (F k true + F k false) := by
  rw [← Fintype.prod_sum]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Fintype.sum_bool]

private theorem sum_bool_fun_single {M : ℕ} (k : Fin M) (f : Bool → ℝ) :
    (∑ ξ : Fin M → Bool, f (ξ k)) = (2 ^ (M - 1) : ℝ) * (f true + f false) := by
  classical
  let G : Fin M → Bool → ℝ := fun j b => if j = k then f b else 1
  have hprod : ∀ ξ : Fin M → Bool, (∏ j : Fin M, G j (ξ j)) = f (ξ k) := fun ξ => by
    simp only [G, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  have hsum : (∑ ξ : Fin M → Bool, f (ξ k)) = ∏ j : Fin M, (G j true + G j false) := by
    simp_rw [← hprod]
    exact sum_bool_fun_prod G
  rw [hsum, ← Finset.mul_prod_erase Finset.univ (fun j => G j true + G j false) (Finset.mem_univ k)]
  have hk : G k true + G k false = f true + f false := by simp only [G, ite_true]
  have herase : (∏ j ∈ Finset.univ.erase k, (G j true + G j false)) = (2 ^ (M - 1) : ℝ) := by
    have hconst : ∀ j ∈ Finset.univ.erase k, G j true + G j false = (2 : ℝ) := fun j hj => by
      have hne : j ≠ k := Finset.ne_of_mem_erase hj
      simp only [G, hne, ite_false]
      norm_num
    rw [Finset.prod_congr rfl hconst, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  rw [hk, herase, mul_comm]

private theorem sum_bool_fun_sign {M : ℕ} (k : Fin M) :
    (∑ ξ : Fin M → Bool, (if ξ k then (1 : ℝ) else -1)) = 0 := by
  rw [sum_bool_fun_single k (fun b => if b then (1 : ℝ) else -1)]
  norm_num

private theorem sum_bool_fun_sign_mul_ne {M : ℕ} {k l : Fin M} (hkl : k ≠ l) :
    (∑ ξ : Fin M → Bool, (if ξ k then (1 : ℝ) else -1) * (if ξ l then (1 : ℝ) else -1)) = 0 := by
  classical
  let G : Fin M → Bool → ℝ := fun j b =>
    if j = k ∨ j = l then (if b then (1 : ℝ) else -1) else 1
  have hprod : ∀ ξ : Fin M → Bool,
      (∏ j : Fin M, G j (ξ j)) =
        (if ξ k then (1 : ℝ) else -1) * (if ξ l then (1 : ℝ) else -1) := fun ξ => by
    have h1 : (∏ j : Fin M, G j (ξ j)) =
        G k (ξ k) * (G l (ξ l) * ∏ j ∈ (Finset.univ.erase k).erase l, G j (ξ j)) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => G j (ξ j)) (Finset.mem_univ k),
        ← Finset.mul_prod_erase (Finset.univ.erase k) (fun j => G j (ξ j))
            (Finset.mem_erase.mpr ⟨hkl.symm, Finset.mem_univ l⟩)]
    rw [h1]
    have hrest : (∏ j ∈ (Finset.univ.erase k).erase l, G j (ξ j)) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hjl : j ≠ l := (Finset.mem_erase.mp hj).1
      have hjk : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp only [G, hjk, hjl, or_self, ite_false]
    have hk : G k (ξ k) = if ξ k then (1 : ℝ) else -1 := by simp only [G, true_or, ite_true]
    have hl : G l (ξ l) = if ξ l then (1 : ℝ) else -1 := by simp only [G, or_true, ite_true]
    rw [hk, hl, hrest, mul_one]
  have hsum : (∑ ξ : Fin M → Bool,
      (if ξ k then (1 : ℝ) else -1) * (if ξ l then (1 : ℝ) else -1)) =
      ∏ j : Fin M, (G j true + G j false) := by
    simp_rw [← hprod]
    exact sum_bool_fun_prod G
  rw [hsum]
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  simp only [G, true_or, ite_true]
  norm_num

private theorem integral_meiosisLaw_sign_fst {M : ℕ} (k : Fin M) :
    (∫ ω, (if ω.1 k then (1 : ℝ) else -1) ∂(meiosisLaw M)) = 0 := by
  rw [integral_meiosisLaw, smul_eq_mul, Fintype.sum_prod_type]
  have h : (∑ ξ₁ : Fin M → Bool, ∑ _ξ₂ : Fin M → Bool, (if ξ₁ k then (1 : ℝ) else -1)) = 0 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
      sum_bool_fun_sign, mul_zero]
  rw [h, mul_zero]

private theorem integral_meiosisLaw_sign_snd {M : ℕ} (k : Fin M) :
    (∫ ω, (if ω.2 k then (1 : ℝ) else -1) ∂(meiosisLaw M)) = 0 := by
  rw [integral_meiosisLaw, smul_eq_mul, Fintype.sum_prod_type]
  have h : (∑ _ξ₁ : Fin M → Bool, ∑ ξ₂ : Fin M → Bool, (if ξ₂ k then (1 : ℝ) else -1)) = 0 := by
    simp only [sum_bool_fun_sign, Finset.sum_const_zero]
  rw [h, mul_zero]

private theorem integral_meiosisLaw_sign_fst_snd {M : ℕ} (k l : Fin M) :
    (∫ ω, (if ω.1 k then (1 : ℝ) else -1) * (if ω.2 l then (1 : ℝ) else -1)
      ∂(meiosisLaw M)) = 0 := by
  rw [integral_meiosisLaw, smul_eq_mul, Fintype.sum_prod_type]
  have h : (∑ ξ₁ : Fin M → Bool, ∑ ξ₂ : Fin M → Bool,
      (if ξ₁ k then (1 : ℝ) else -1) * (if ξ₂ l then (1 : ℝ) else -1)) = 0 := by
    simp only [← Finset.mul_sum, sum_bool_fun_sign, mul_zero, Finset.sum_const_zero]
  rw [h, mul_zero]

private theorem integral_meiosisLaw_sign_fst_fst {M : ℕ} (k l : Fin M) :
    (∫ ω, (if ω.1 k then (1 : ℝ) else -1) * (if ω.1 l then (1 : ℝ) else -1)
      ∂(meiosisLaw M)) = if k = l then 1 else 0 := by
  by_cases hkl : k = l
  · subst hkl
    have hsq : (fun ω : MeiosisSpace M =>
        (if ω.1 k then (1 : ℝ) else -1) * (if ω.1 k then (1 : ℝ) else -1)) = fun _ => 1 := by
      funext ω
      cases ω.1 k <;> norm_num
    rw [hsq, integral_const, probReal_univ, one_smul]
    simp only [ite_true]
  · simp only [hkl, ite_false]
    rw [integral_meiosisLaw, smul_eq_mul, Fintype.sum_prod_type]
    have h : (∑ ξ₁ : Fin M → Bool, ∑ _ξ₂ : Fin M → Bool,
        (if ξ₁ k then (1 : ℝ) else -1) * (if ξ₁ l then (1 : ℝ) else -1)) = 0 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
        sum_bool_fun_sign_mul_ne hkl, mul_zero]
    rw [h, mul_zero]

private theorem integral_meiosisLaw_sign_snd_snd {M : ℕ} (k l : Fin M) :
    (∫ ω, (if ω.2 k then (1 : ℝ) else -1) * (if ω.2 l then (1 : ℝ) else -1)
      ∂(meiosisLaw M)) = if k = l then 1 else 0 := by
  by_cases hkl : k = l
  · subst hkl
    have hsq : (fun ω : MeiosisSpace M =>
        (if ω.2 k then (1 : ℝ) else -1) * (if ω.2 k then (1 : ℝ) else -1)) = fun _ => 1 := by
      funext ω
      cases ω.2 k <;> norm_num
    rw [hsq, integral_const, probReal_univ, one_smul]
    simp only [ite_true]
  · simp only [hkl, ite_false]
    rw [integral_meiosisLaw, smul_eq_mul, Fintype.sum_prod_type]
    have h : (∑ _ξ₁ : Fin M → Bool, ∑ ξ₂ : Fin M → Bool,
        (if ξ₂ k then (1 : ℝ) else -1) * (if ξ₂ l then (1 : ℝ) else -1)) = 0 := by
      simp only [sum_bool_fun_sign_mul_ne hkl, Finset.sum_const_zero]
    rw [h, mul_zero]

theorem conditional_segregation_mean_zero {M : ℕ} (α : Fin M → ℝ) (P₁ P₂ : DiploidGenotype M) :
    (∫ ω, segregationResidualDip α P₁ P₂ ω ∂(meiosisLaw M)) = 0 := by
  simp_rw [segregationResidualDip_eq_sum]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_const_mul, integral_const_mul,
    integral_meiosisLaw_sign_fst, integral_meiosisLaw_sign_snd]
  ring

/-- Source: barton_etheridge_veber2017, sec. 2. -/
theorem conditional_offspring_mean {M : ℕ} (α : Fin M → ℝ) (P₁ P₂ : DiploidGenotype M) :
    (∫ ω, traitValue α (offspringGenotype P₁ P₂ ω) ∂(meiosisLaw M)) =
      (traitValue α P₁ + traitValue α P₂) / 2 := by
  have hzero := conditional_segregation_mean_zero α P₁ P₂
  unfold segregationResidualDip at hzero
  rw [integral_sub Integrable.of_finite (integrable_const _), integral_const,
    probReal_univ, one_smul] at hzero
  linarith

theorem conditional_segregation_second_moment {M : ℕ} (α : Fin M → ℝ)
    (P₁ P₂ : DiploidGenotype M) :
    (∫ ω, segregationResidualDip α P₁ P₂ ω ^ 2 ∂(meiosisLaw M)) = condSegVar α P₁ P₂ := by
  let c₁ : Fin M → ℝ := fun k => α k * alleleDiff P₁ k / 2
  let c₂ : Fin M → ℝ := fun k => α k * alleleDiff P₂ k / 2
  have hsq : ∀ ω : MeiosisSpace M,
      segregationResidualDip α P₁ P₂ ω ^ 2 =
        ∑ k : Fin M, ∑ l : Fin M,
          (c₁ k * c₁ l * ((if ω.1 k then (1 : ℝ) else -1) * (if ω.1 l then (1 : ℝ) else -1)) +
           c₁ k * c₂ l * ((if ω.1 k then (1 : ℝ) else -1) * (if ω.2 l then (1 : ℝ) else -1)) +
           c₂ k * c₁ l * ((if ω.2 k then (1 : ℝ) else -1) * (if ω.1 l then (1 : ℝ) else -1)) +
           c₂ k * c₂ l * ((if ω.2 k then (1 : ℝ) else -1) * (if ω.2 l then (1 : ℝ) else -1))) := by
    intro ω
    rw [segregationResidualDip_eq_sum, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [c₁, c₂]
    ring
  simp_rw [hsq]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  have hinner : ∀ k : Fin M,
      (∫ ω, ∑ l : Fin M,
        (c₁ k * c₁ l * ((if ω.1 k then (1 : ℝ) else -1) * (if ω.1 l then (1 : ℝ) else -1)) +
         c₁ k * c₂ l * ((if ω.1 k then (1 : ℝ) else -1) * (if ω.2 l then (1 : ℝ) else -1)) +
         c₂ k * c₁ l * ((if ω.2 k then (1 : ℝ) else -1) * (if ω.1 l then (1 : ℝ) else -1)) +
         c₂ k * c₂ l * ((if ω.2 k then (1 : ℝ) else -1) * (if ω.2 l then (1 : ℝ) else -1)))
        ∂(meiosisLaw M)) = c₁ k ^ 2 + c₂ k ^ 2 := fun k => by
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    have hterm : ∀ l : Fin M,
        (∫ ω,
          (c₁ k * c₁ l * ((if ω.1 k then (1 : ℝ) else -1) * (if ω.1 l then (1 : ℝ) else -1)) +
           c₁ k * c₂ l * ((if ω.1 k then (1 : ℝ) else -1) * (if ω.2 l then (1 : ℝ) else -1)) +
           c₂ k * c₁ l * ((if ω.2 k then (1 : ℝ) else -1) * (if ω.1 l then (1 : ℝ) else -1)) +
           c₂ k * c₂ l * ((if ω.2 k then (1 : ℝ) else -1) * (if ω.2 l then (1 : ℝ) else -1)))
          ∂(meiosisLaw M)) =
          (if k = l then c₁ k * c₁ l + c₂ k * c₂ l else 0) := fun l => by
      rw [integral_add Integrable.of_finite Integrable.of_finite,
        integral_add Integrable.of_finite Integrable.of_finite,
        integral_add Integrable.of_finite Integrable.of_finite,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_meiosisLaw_sign_fst_fst, integral_meiosisLaw_sign_fst_snd,
        integral_meiosisLaw_sign_snd_snd]
      have hcross : (∫ ω, (if ω.2 k then (1 : ℝ) else -1) * (if ω.1 l then (1 : ℝ) else -1)
          ∂(meiosisLaw M)) = 0 := by
        have hcomm : (fun ω : MeiosisSpace M =>
            (if ω.2 k then (1 : ℝ) else -1) * (if ω.1 l then (1 : ℝ) else -1)) =
            (fun ω : MeiosisSpace M =>
            (if ω.1 l then (1 : ℝ) else -1) * (if ω.2 k then (1 : ℝ) else -1)) := by
          funext ω; ring
        rw [hcomm, integral_meiosisLaw_sign_fst_snd]
      rw [hcross]
      split_ifs <;> ring
    simp_rw [hterm]
    rw [Finset.sum_ite_eq Finset.univ k (fun l => c₁ k * c₁ l + c₂ k * c₂ l)]
    simp only [Finset.mem_univ, ite_true]
    ring
  simp_rw [hinner]
  unfold condSegVar
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [c₁, c₂]
  ring

/-- Source: barton_etheridge_veber2017, sec. 2. -/
theorem conditional_segregation_variance {M : ℕ} (α : Fin M → ℝ) (P₁ P₂ : DiploidGenotype M) :
    variance (fun ω => traitValue α (offspringGenotype P₁ P₂ ω)) (meiosisLaw M) =
      condSegVar α P₁ P₂ := by
  have hmem : MemLp (fun ω => traitValue α (offspringGenotype P₁ P₂ ω)) 2 (meiosisLaw M) :=
    MemLp.of_discrete
  rw [variance_eq_integral hmem.aemeasurable, conditional_offspring_mean]
  exact conditional_segregation_second_moment α P₁ P₂

/-- Source: barton_etheridge_veber2017, sec. 2. -/
theorem conditional_segregation_variance_biallelic {M : ℕ} (α : Fin M → ℝ)
    (P₁ P₂ : DiploidGenotype M)
    (h₁ : ∀ k, ((P₁ k).1 = 0 ∨ (P₁ k).1 = 1) ∧ ((P₁ k).2 = 0 ∨ (P₁ k).2 = 1))
    (h₂ : ∀ k, ((P₂ k).1 = 0 ∨ (P₂ k).1 = 1) ∧ ((P₂ k).2 = 0 ∨ (P₂ k).2 = 1)) :
    variance (fun ω => traitValue α (offspringGenotype P₁ P₂ ω)) (meiosisLaw M) =
      (1 / 4 : ℝ) * ∑ k, α k ^ 2 *
        (heterozygosityIndicator P₁ k + heterozygosityIndicator P₂ k) := by
  rw [conditional_segregation_variance]
  unfold condSegVar
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsq₁ : alleleDiff P₁ k ^ 2 = heterozygosityIndicator P₁ k := by
    unfold alleleDiff heterozygosityIndicator
    rcases (h₁ k).1 with ha | ha <;> rcases (h₁ k).2 with hb | hb <;>
      simp [ha, hb]
  have hsq₂ : alleleDiff P₂ k ^ 2 = heterozygosityIndicator P₂ k := by
    unfold alleleDiff heterozygosityIndicator
    rcases (h₂ k).1 with ha | ha <;> rcases (h₂ k).2 with hb | hb <;>
      simp [ha, hb]
  rw [hsq₁, hsq₂]

private theorem exp_neg_le_quadratic {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hderiv : ∀ t : ℝ, HasDerivAt f (t - 1 + Real.exp (-t)) t := fun t => by
    have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
      ((hasDerivAt_id' t).const_sub 1)
    have hpoly : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t :=
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t :=
      ((hasDerivAt_id' t).neg.exp).congr_deriv (by dsimp only [Pi.neg_apply]; ring)
    exact ((hlin.add hpoly).sub hexp).congr_deriv (by ring)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hderiv t).deriv]
      linarith [Real.add_one_le_exp (-t)]
  have h0 : f 0 ≤ f u := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hu hu
  dsimp only [f] at h0
  rw [neg_zero, Real.exp_zero] at h0
  linarith

private theorem one_sub_sq_div_two_le_cos (x : ℝ) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y → 1 - y ^ 2 / 2 ≤ Real.cos y by
    rcases le_total 0 x with hx | hx
    · exact hnonneg x hx
    · have := hnonneg (-x) (neg_nonneg.mpr hx)
      rw [Real.cos_neg, neg_sq] at this
      exact this
  intro y hy
  let g : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
  have hderiv : ∀ t : ℝ, HasDerivAt g (t - Real.sin t) t := fun t => by
    have h1 : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
    have hsq : HasDerivAt (fun z : ℝ => z ^ 2 / 2) t t :=
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun z : ℝ => 1 - z ^ 2 / 2) (-t) t := hsq.const_sub 1
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t).deriv]
      rw [interior_Ici] at ht
      linarith [Real.sin_le (le_of_lt ht)]
  have h0 : g 0 ≤ g y := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hy hy
  dsimp only [g] at h0
  rw [Real.cos_zero] at h0
  linarith

private theorem cos_le_quartic (x : ℝ) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y → Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 by
    rcases le_total 0 x with hx | hx
    · exact hnonneg x hx
    · have := hnonneg (-x) (neg_nonneg.mpr hx)
      rw [Real.cos_neg, neg_sq] at this
      have h4 : (-x) ^ 4 = x ^ 4 := by ring
      rw [h4] at this
      exact this
  intro y hy
  let h : ℝ → ℝ := fun t => Real.sin t - t + t ^ 3 / 6
  have hhderiv : ∀ t : ℝ, HasDerivAt h (Real.cos t - (1 - t ^ 2 / 2)) t := fun t => by
    have h1 : HasDerivAt (fun z : ℝ => Real.sin z - z) (Real.cos t - 1) t :=
      (Real.hasDerivAt_sin t).sub (hasDerivAt_id' t)
    have h2 : HasDerivAt (fun z : ℝ => z ^ 3 / 6) (t ^ 2 / 2) t :=
      ((hasDerivAt_pow 3 t).div_const 6).congr_deriv (by ring)
    exact (h1.add h2).congr_deriv (by ring)
  have hh_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ h t := fun t ht => by
    have hmono : MonotoneOn h (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact (continuous_iff_continuousAt.mpr fun z => (hhderiv z).continuousAt).continuousOn
      · exact fun z _ => (hhderiv z).differentiableAt.differentiableWithinAt
      · intro z _
        rw [(hhderiv z).deriv]
        linarith [one_sub_sq_div_two_le_cos z]
    have h0 : h 0 ≤ h t := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
    dsimp only [h] at h0 ⊢
    rw [Real.sin_zero] at h0
    linarith
  let g : ℝ → ℝ := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hgderiv : ∀ t : ℝ, HasDerivAt g (h t) t := fun t => by
    have hsq : HasDerivAt (fun z : ℝ => z ^ 2 / 2) t t :=
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    have h1 : HasDerivAt (fun z : ℝ => 1 - z ^ 2 / 2) (-t) t := hsq.const_sub 1
    have h2 : HasDerivAt (fun z : ℝ => z ^ 4 / 24) (t ^ 3 / 6) t :=
      ((hasDerivAt_pow 4 t).div_const 24).congr_deriv (by ring)
    have h3 : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
    refine ((h1.add h2).sub h3).congr_deriv ?_
    dsimp only [h]
    ring
  have hgmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun z => (hgderiv z).continuousAt).continuousOn
    · exact fun z _ => (hgderiv z).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [(hgderiv z).deriv]
      rw [interior_Ici] at hz
      exact hh_nonneg z (le_of_lt hz)
  have h0 : g 0 ≤ g y := hgmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hy hy
  dsimp only [g] at h0
  rw [Real.cos_zero] at h0
  linarith

/-- Source: barton_etheridge_veber2017, sec. 2. -/
theorem cos_sub_exp_neg_sq_div_two_le (x : ℝ) :
    |Real.cos x - Real.exp (-(x ^ 2 / 2))| ≤ x ^ 4 / 8 := by
  have hexp_lo : 1 - x ^ 2 / 2 ≤ Real.exp (-(x ^ 2 / 2)) := by
    linarith [Real.add_one_le_exp (-(x ^ 2 / 2))]
  have hexp_hi : Real.exp (-(x ^ 2 / 2)) ≤ 1 - x ^ 2 / 2 + x ^ 4 / 8 := by
    have h := exp_neg_le_quadratic (u := x ^ 2 / 2) (by positivity)
    linarith
  have hcos_lo : 1 - x ^ 2 / 2 ≤ Real.cos x := one_sub_sq_div_two_le_cos x
  have hcos_hi : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 8 := by
    have h := cos_le_quartic x
    have hx4 : 0 ≤ x ^ 4 := by positivity
    linarith
  rw [abs_le]
  constructor <;> linarith

private theorem complex_exp_sign_avg (u : ℝ) :
    (Complex.exp (Complex.I * (u : ℂ)) + Complex.exp (Complex.I * (-u : ℂ))) / 2 =
      ((Real.cos u : ℝ) : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos]
  congr 1
  congr 1
  · congr 1; ring
  · congr 1; ring

/-- Source: barton_etheridge_veber2017, sec. 2. -/
theorem segregation_charFun_eq_prod {M : ℕ} (α : Fin M → ℝ) (P₁ P₂ : DiploidGenotype M)
    (t : ℝ) :
    charFun ((meiosisLaw M).map (segregationResidualDip α P₁ P₂)) t =
      ((∏ k : Fin M,
        Real.cos (t * α k * alleleDiff P₁ k / 2) *
          Real.cos (t * α k * alleleDiff P₂ k / 2) : ℝ) : ℂ) := by
  have hmeas : Measurable (segregationResidualDip α P₁ P₂) := measurable_of_finite _
  have hcont : Continuous fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) := by fun_prop
  rw [charFun_apply_real, integral_map hmeas.aemeasurable hcont.aestronglyMeasurable,
    integral_meiosisLaw, Complex.real_smul, Fintype.sum_prod_type]
  let F₁ : Fin M → Bool → ℂ := fun k b =>
    Complex.exp (Complex.I * ((t * α k * alleleDiff P₁ k / 2 *
      (if b then (1 : ℝ) else -1) : ℝ) : ℂ))
  let F₂ : Fin M → Bool → ℂ := fun k b =>
    Complex.exp (Complex.I * ((t * α k * alleleDiff P₂ k / 2 *
      (if b then (1 : ℝ) else -1) : ℝ) : ℂ))
  have hintegrand : ∀ ξ₁ ξ₂ : Fin M → Bool,
      Complex.exp ((t : ℂ) * (segregationResidualDip α P₁ P₂ (ξ₁, ξ₂) : ℂ) * Complex.I) =
        (∏ k : Fin M, F₁ k (ξ₁ k)) * (∏ k : Fin M, F₂ k (ξ₂ k)) := fun ξ₁ ξ₂ => by
    rw [segregationResidualDip_eq_sum]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    dsimp only [F₁, F₂]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hintegrand, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_bool_fun_prod F₁, sum_bool_fun_prod F₂]
  have hpow : (((2 ^ (2 * M) : ℝ)⁻¹ : ℝ) : ℂ) =
      (∏ _k : Fin M, (2 : ℂ)⁻¹) * (∏ _k : Fin M, (2 : ℂ)⁻¹) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_add, ← two_mul]
    push_cast
    rw [inv_pow]
  rw [hpow]
  have hmul :
      ((∏ _k : Fin M, (2 : ℂ)⁻¹) * (∏ _k : Fin M, (2 : ℂ)⁻¹)) *
        ((∏ k : Fin M, (F₁ k true + F₁ k false)) * (∏ k : Fin M, (F₂ k true + F₂ k false))) =
      ∏ k : Fin M,
        (((F₁ k true + F₁ k false) / 2) * ((F₂ k true + F₂ k false) / 2)) := by
    calc
      ((∏ _k : Fin M, (2 : ℂ)⁻¹) * (∏ _k : Fin M, (2 : ℂ)⁻¹)) *
          ((∏ k : Fin M, (F₁ k true + F₁ k false)) * (∏ k : Fin M, (F₂ k true + F₂ k false)))
        = ((∏ _k : Fin M, (2 : ℂ)⁻¹) * ∏ k : Fin M, (F₁ k true + F₁ k false)) *
          ((∏ _k : Fin M, (2 : ℂ)⁻¹) * ∏ k : Fin M, (F₂ k true + F₂ k false)) := by ring
      _ = (∏ k : Fin M, ((F₁ k true + F₁ k false) / 2)) *
          (∏ k : Fin M, ((F₂ k true + F₂ k false) / 2)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        congr 1 <;> refine Finset.prod_congr rfl fun k _ => by ring
      _ = _ := by rw [← Finset.prod_mul_distrib]
  rw [hmul, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Complex.ofReal_mul]
  have hc₁ : (F₁ k true + F₁ k false) / 2 =
      ((Real.cos (t * α k * alleleDiff P₁ k / 2) : ℝ) : ℂ) := by
    dsimp only [F₁]
    simp only [ite_true, ite_false, Bool.false_eq_true, mul_one, mul_neg]
    rw [Complex.ofReal_neg]
    exact complex_exp_sign_avg (t * α k * alleleDiff P₁ k / 2)
  have hc₂ : (F₂ k true + F₂ k false) / 2 =
      ((Real.cos (t * α k * alleleDiff P₂ k / 2) : ℝ) : ℂ) := by
    dsimp only [F₂]
    simp only [ite_true, ite_false, Bool.false_eq_true, mul_one, mul_neg]
    rw [Complex.ofReal_neg]
    exact complex_exp_sign_avg (t * α k * alleleDiff P₂ k / 2)
  rw [hc₁, hc₂]

private theorem abs_prod_le_one {ι : Type*} (s : Finset ι) (b : ι → ℝ)
    (hb : ∀ i ∈ s, |b i| ≤ 1) :
    |∏ i ∈ s, b i| ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, abs_mul]
    have hbx : |b x| ≤ 1 := hb x (Finset.mem_insert_self x s)
    have hprod : |∏ i ∈ s, b i| ≤ 1 := ih fun i hi => hb i (Finset.mem_insert_of_mem hi)
    nlinarith [abs_nonneg (b x), abs_nonneg (∏ i ∈ s, b i)]

private theorem abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, |a i| ≤ 1) (hb : ∀ i ∈ s, |b i| ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have hax : |a x| ≤ 1 := ha x (Finset.mem_insert_self x s)
    have hprod_b : |∏ i ∈ s, b i| ≤ 1 :=
      abs_prod_le_one s b fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hsplit : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        a x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a x - b x) * ∏ i ∈ s, b i := by ring
    rw [hsplit]
    calc
      |a x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a x - b x) * ∏ i ∈ s, b i|
        ≤ |a x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| + |(a x - b x) * ∏ i ∈ s, b i| := abs_add_le _ _
      _ = |a x| * |∏ i ∈ s, a i - ∏ i ∈ s, b i| + |a x - b x| * |∏ i ∈ s, b i| := by
        rw [abs_mul, abs_mul]
      _ ≤ 1 * |∏ i ∈ s, a i - ∏ i ∈ s, b i| + |a x - b x| * 1 := by
        gcongr
      _ = |∏ i ∈ s, a i - ∏ i ∈ s, b i| + |a x - b x| := by ring
      _ ≤ (∑ i ∈ s, |a i - b i|) + |a x - b x| := by
        gcongr
        exact ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
          (fun i hi => hb i (Finset.mem_insert_of_mem hi))
      _ = |a x - b x| + ∑ i ∈ s, |a i - b i| := add_comm _ _

/-- Source: barton_etheridge_veber2017, sec. 2. -/
theorem segregation_charFun_gaussian_bound {M : ℕ} (α : Fin M → ℝ) (P₁ P₂ : DiploidGenotype M)
    (t : ℝ) :
    ‖charFun ((meiosisLaw M).map (segregationResidualDip α P₁ P₂)) t -
        Complex.exp ((-(t ^ 2 * condSegVar α P₁ P₂ / 2) : ℝ) : ℂ)‖ ≤
      t ^ 4 / 128 * ∑ k : Fin M, α k ^ 4 * (alleleDiff P₁ k ^ 4 + alleleDiff P₂ k ^ 4) := by
  rw [segregation_charFun_eq_prod, ← Complex.ofReal_exp, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  let x₁ : Fin M → ℝ := fun k => t * α k * alleleDiff P₁ k / 2
  let x₂ : Fin M → ℝ := fun k => t * α k * alleleDiff P₂ k / 2
  have hexp_prod : Real.exp (-(t ^ 2 * condSegVar α P₁ P₂ / 2)) =
      ∏ k : Fin M, (Real.exp (-(x₁ k ^ 2 / 2)) * Real.exp (-(x₂ k ^ 2 / 2))) := by
    simp_rw [← Real.exp_add]
    rw [← Real.exp_sum]
    congr 1
    unfold condSegVar
    rw [show -(t ^ 2 * (1 / 4 *
        ∑ k : Fin M, α k ^ 2 * (alleleDiff P₁ k ^ 2 + alleleDiff P₂ k ^ 2)) / 2) =
        ∑ k : Fin M, (-(t ^ 2 * (1 / 4 * (α k ^ 2 *
          (alleleDiff P₁ k ^ 2 + alleleDiff P₂ k ^ 2))) / 2)) by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [x₁, x₂]
    ring
  rw [hexp_prod]
  have hprod := abs_prod_sub_prod_le Finset.univ
    (fun k => Real.cos (x₁ k) * Real.cos (x₂ k))
    (fun k => Real.exp (-(x₁ k ^ 2 / 2)) * Real.exp (-(x₂ k ^ 2 / 2)))
    (fun k _ => by
      rw [abs_mul]
      have h1 := Real.abs_cos_le_one (x₁ k)
      have h2 := Real.abs_cos_le_one (x₂ k)
      nlinarith [abs_nonneg (Real.cos (x₁ k)), abs_nonneg (Real.cos (x₂ k))])
    (fun k _ => by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      have h1 : Real.exp (-(x₁ k ^ 2 / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x₁ k)])
      have h2 : Real.exp (-(x₂ k ^ 2 / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x₂ k)])
      nlinarith [Real.exp_pos (-(x₁ k ^ 2 / 2)), Real.exp_pos (-(x₂ k ^ 2 / 2))])
  refine le_trans hprod ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hpair :
      |Real.cos (x₁ k) * Real.cos (x₂ k) -
        Real.exp (-(x₁ k ^ 2 / 2)) * Real.exp (-(x₂ k ^ 2 / 2))| ≤
      |Real.cos (x₁ k) - Real.exp (-(x₁ k ^ 2 / 2))| +
        |Real.cos (x₂ k) - Real.exp (-(x₂ k ^ 2 / 2))| := by
    have hsplit : Real.cos (x₁ k) * Real.cos (x₂ k) -
        Real.exp (-(x₁ k ^ 2 / 2)) * Real.exp (-(x₂ k ^ 2 / 2)) =
        (Real.cos (x₁ k) - Real.exp (-(x₁ k ^ 2 / 2))) * Real.cos (x₂ k) +
        Real.exp (-(x₁ k ^ 2 / 2)) * (Real.cos (x₂ k) - Real.exp (-(x₂ k ^ 2 / 2))) := by ring
    rw [hsplit]
    calc
      |(Real.cos (x₁ k) - Real.exp (-(x₁ k ^ 2 / 2))) * Real.cos (x₂ k) +
          Real.exp (-(x₁ k ^ 2 / 2)) * (Real.cos (x₂ k) - Real.exp (-(x₂ k ^ 2 / 2)))|
        ≤ |(Real.cos (x₁ k) - Real.exp (-(x₁ k ^ 2 / 2))) * Real.cos (x₂ k)| +
          |Real.exp (-(x₁ k ^ 2 / 2)) * (Real.cos (x₂ k) - Real.exp (-(x₂ k ^ 2 / 2)))| :=
            abs_add_le _ _
      _ = |Real.cos (x₁ k) - Real.exp (-(x₁ k ^ 2 / 2))| * |Real.cos (x₂ k)| +
          |Real.exp (-(x₁ k ^ 2 / 2))| * |Real.cos (x₂ k) - Real.exp (-(x₂ k ^ 2 / 2))| := by
            rw [abs_mul, abs_mul]
      _ ≤ |Real.cos (x₁ k) - Real.exp (-(x₁ k ^ 2 / 2))| * 1 +
          1 * |Real.cos (x₂ k) - Real.exp (-(x₂ k ^ 2 / 2))| := by
            gcongr
            · exact Real.abs_cos_le_one _
            · rw [abs_of_pos (Real.exp_pos _)]
              exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x₁ k)])
      _ = _ := by ring
  have h1 := cos_sub_exp_neg_sq_div_two_le (x₁ k)
  have h2 := cos_sub_exp_neg_sq_div_two_le (x₂ k)
  calc
    |Real.cos (x₁ k) * Real.cos (x₂ k) -
        Real.exp (-(x₁ k ^ 2 / 2)) * Real.exp (-(x₂ k ^ 2 / 2))|
      ≤ x₁ k ^ 4 / 8 + x₂ k ^ 4 / 8 := le_trans hpair (add_le_add h1 h2)
    _ = t ^ 4 / 128 * (α k ^ 4 * (alleleDiff P₁ k ^ 4 + alleleDiff P₂ k ^ 4)) := by
      dsimp only [x₁, x₂]
      ring

/-- Source: barton_etheridge_veber2017, sec. 2. -/
theorem segregation_charFun_gaussian_rate {M : ℕ} (α : Fin M → ℝ) (P₁ P₂ : DiploidGenotype M)
    {C B : ℝ} (hα : ∀ k, |α k| ≤ C / Real.sqrt M)
    (hδ₁ : ∀ k, |alleleDiff P₁ k| ≤ B) (hδ₂ : ∀ k, |alleleDiff P₂ k| ≤ B) (t : ℝ) :
    ‖charFun ((meiosisLaw M).map (segregationResidualDip α P₁ P₂)) t -
        Complex.exp ((-(t ^ 2 * condSegVar α P₁ P₂ / 2) : ℝ) : ℂ)‖ ≤
      t ^ 4 * C ^ 4 * B ^ 4 / (64 * (M : ℝ)) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have h := segregation_charFun_gaussian_bound α P₁ P₂ t
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Nat.cast_zero, div_zero] at h ⊢
    exact h
  · have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    refine le_trans (segregation_charFun_gaussian_bound α P₁ P₂ t) ?_
    have hterm : ∀ k : Fin M,
        α k ^ 4 * (alleleDiff P₁ k ^ 4 + alleleDiff P₂ k ^ 4) ≤
          (C ^ 4 / (M : ℝ) ^ 2) * (2 * B ^ 4) := fun k => by
      have ha4 : α k ^ 4 ≤ C ^ 4 / (M : ℝ) ^ 2 := by
        have h1 : |α k| ^ 4 ≤ (C / Real.sqrt M) ^ 4 :=
          pow_le_pow_left₀ (abs_nonneg _) (hα k) 4
        have h2 : |α k| ^ 4 = α k ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
        have h3 : (C / Real.sqrt M) ^ 4 = C ^ 4 / (M : ℝ) ^ 2 := by
          rw [div_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul,
            Real.sq_sqrt (le_of_lt hMpos)]
        linarith
      have hd1 : alleleDiff P₁ k ^ 4 ≤ B ^ 4 := by
        have h1 : |alleleDiff P₁ k| ^ 4 ≤ B ^ 4 :=
          pow_le_pow_left₀ (abs_nonneg _) (hδ₁ k) 4
        have h2 : |alleleDiff P₁ k| ^ 4 = alleleDiff P₁ k ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
        linarith
      have hd2 : alleleDiff P₂ k ^ 4 ≤ B ^ 4 := by
        have h1 : |alleleDiff P₂ k| ^ 4 ≤ B ^ 4 :=
          pow_le_pow_left₀ (abs_nonneg _) (hδ₂ k) 4
        have h2 : |alleleDiff P₂ k| ^ 4 = alleleDiff P₂ k ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
        linarith
      have hnonneg_d : 0 ≤ alleleDiff P₁ k ^ 4 + alleleDiff P₂ k ^ 4 := by positivity
      have hnonneg_c : 0 ≤ C ^ 4 / (M : ℝ) ^ 2 := by positivity
      exact mul_le_mul ha4 (by linarith) hnonneg_d hnonneg_c
    have hsum : (∑ k : Fin M, α k ^ 4 * (alleleDiff P₁ k ^ 4 + alleleDiff P₂ k ^ 4)) ≤
        (M : ℝ) * ((C ^ 4 / (M : ℝ) ^ 2) * (2 * B ^ 4)) := by
      calc
        (∑ k : Fin M, α k ^ 4 * (alleleDiff P₁ k ^ 4 + alleleDiff P₂ k ^ 4))
          ≤ ∑ _k : Fin M, (C ^ 4 / (M : ℝ) ^ 2) * (2 * B ^ 4) :=
            Finset.sum_le_sum fun k _ => hterm k
        _ = (M : ℝ) * ((C ^ 4 / (M : ℝ) ^ 2) * (2 * B ^ 4)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have ht4 : 0 ≤ t ^ 4 / 128 := by positivity
    calc
      t ^ 4 / 128 * ∑ k : Fin M, α k ^ 4 * (alleleDiff P₁ k ^ 4 + alleleDiff P₂ k ^ 4)
        ≤ t ^ 4 / 128 * ((M : ℝ) * ((C ^ 4 / (M : ℝ) ^ 2) * (2 * B ^ 4))) :=
          mul_le_mul_of_nonneg_left hsum ht4
      _ = t ^ 4 * C ^ 4 * B ^ 4 / (64 * (M : ℝ)) := by
          field_simp [ne_of_gt hMpos]
          ring

/-- Source: barton_etheridge_veber2017, sec. 2. -/
theorem charFun_gaussianReal_half_eq {V_A : ℝ} (hVA : 0 ≤ V_A) (t : ℝ) :
    charFun (gaussianReal 0 (V_A / 2).toNNReal) t =
      Complex.exp ((-(t ^ 2 * V_A / 4) : ℝ) : ℂ) := by
  rw [charFun_gaussianReal]
  congr 1
  have hcoe : (((V_A / 2).toNNReal : ℝ≥0) : ℝ) = V_A / 2 := Real.coe_toNNReal _ (by linarith)
  simp only [hcoe]
  push_cast
  ring

/-- Source: barton_etheridge_veber2017, sec. 2. -/
theorem segregation_charFun_tendsto_gaussian
    (α : ∀ M : ℕ, Fin M → ℝ) (P₁ P₂ : ∀ M : ℕ, DiploidGenotype M)
    {C B V_A : ℝ} (hVA : 0 ≤ V_A)
    (hα : ∀ M k, |α M k| ≤ C / Real.sqrt M)
    (hδ₁ : ∀ M k, |alleleDiff (P₁ M) k| ≤ B)
    (hδ₂ : ∀ M k, |alleleDiff (P₂ M) k| ≤ B)
    (hvar : Tendsto (fun M => condSegVar (α M) (P₁ M) (P₂ M)) atTop (𝓝 (V_A / 2)))
    (t : ℝ) :
    Tendsto
      (fun M => charFun ((meiosisLaw M).map (segregationResidualDip (α M) (P₁ M) (P₂ M))) t)
      atTop (𝓝 (charFun (gaussianReal 0 (V_A / 2).toNNReal) t)) := by
  rw [charFun_gaussianReal_half_eq hVA t]
  have hgauss : Tendsto
      (fun M => Complex.exp ((-(t ^ 2 * condSegVar (α M) (P₁ M) (P₂ M) / 2) : ℝ) : ℂ))
      atTop (𝓝 (Complex.exp ((-(t ^ 2 * V_A / 4) : ℝ) : ℂ))) := by
    have harg : Tendsto (fun M => -(t ^ 2 * condSegVar (α M) (P₁ M) (P₂ M) / 2))
        atTop (𝓝 (-(t ^ 2 * V_A / 4))) := by
      have h1 := ((hvar.const_mul (t ^ 2)).div_const 2).neg
      rw [show -(t ^ 2 * (V_A / 2) / 2) = -(t ^ 2 * V_A / 4) by ring] at h1
      exact h1
    exact (Complex.continuous_exp.comp Complex.continuous_ofReal).continuousAt.tendsto.comp harg
  have hdiff : Tendsto
      (fun M => charFun ((meiosisLaw M).map (segregationResidualDip (α M) (P₁ M) (P₂ M))) t -
        Complex.exp ((-(t ^ 2 * condSegVar (α M) (P₁ M) (P₂ M) / 2) : ℝ) : ℂ))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : Tendsto (fun M : ℕ => t ^ 4 * C ^ 4 * B ^ 4 / (64 * (M : ℝ))) atTop (𝓝 0) := by
      have hinv : Tendsto (fun M : ℕ => (M : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hscaled := hinv.const_mul (t ^ 4 * C ^ 4 * B ^ 4 / 64)
      rw [mul_zero] at hscaled
      refine hscaled.congr fun M => ?_
      ring
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun M => segregation_charFun_gaussian_rate (α M) (P₁ M) (P₂ M) (hα M) (hδ₁ M) (hδ₂ M) t)
      hbound
  have hadd := hdiff.add hgauss
  rw [zero_add] at hadd
  exact hadd.congr fun M => sub_add_cancel _ _

/-- Source: barton_etheridge_veber2017, sec. 2. -/
noncomputable def pedigreeSegVar {n : ℕ} (P : Pedigree n) (V₀ : ℝ) (i : Fin n) : ℝ :=
  match P.parents i with
  | none => V₀
  | some p => V₀ / 2 * (1 - ((P.inbreeding p.1 : ℝ) + (P.inbreeding p.2 : ℝ)) / 2)

theorem pedigreeSegVar_of_parents {n : ℕ} (P : Pedigree n) (V₀ : ℝ) {i : Fin n}
    {p : Fin n × Fin n} (hi : P.parents i = some p) :
    pedigreeSegVar P V₀ i =
      V₀ / 2 * (1 - ((P.inbreeding p.1 : ℝ) + (P.inbreeding p.2 : ℝ)) / 2) := by
  simp only [pedigreeSegVar, hi]

theorem pedigreeSegVar_nonneg {n : ℕ} (P : Pedigree n) {V₀ : ℝ} (hV₀ : 0 ≤ V₀) (i : Fin n) :
    0 ≤ pedigreeSegVar P V₀ i := by
  unfold pedigreeSegVar
  split
  · exact hV₀
  · rename_i p _
    have h1 : (P.inbreeding p.1 : ℝ) ≤ 1 := by exact_mod_cast P.inbreeding_le_one p.1
    have h2 : (P.inbreeding p.2 : ℝ) ≤ 1 := by exact_mod_cast P.inbreeding_le_one p.2
    exact mul_nonneg (by linarith) (by linarith)

theorem pedigreeSegVar_le_half {n : ℕ} (P : Pedigree n) {V₀ : ℝ} (hV₀ : 0 ≤ V₀) {i : Fin n}
    {p : Fin n × Fin n} (hi : P.parents i = some p) :
    pedigreeSegVar P V₀ i ≤ V₀ / 2 := by
  rw [pedigreeSegVar_of_parents P V₀ hi]
  have h1 : (0 : ℝ) ≤ (P.inbreeding p.1 : ℝ) := by exact_mod_cast P.inbreeding_nonneg p.1
  have h2 : (0 : ℝ) ≤ (P.inbreeding p.2 : ℝ) := by exact_mod_cast P.inbreeding_nonneg p.2
  nlinarith

theorem pedigreeSegVar_founders {n : ℕ} (P : Pedigree n) (V₀ : ℝ) {i : Fin n}
    {p : Fin n × Fin n} (hi : P.parents i = some p)
    (hp₁ : P.parents p.1 = none) (hp₂ : P.parents p.2 = none) :
    pedigreeSegVar P V₀ i = V₀ / 2 := by
  rw [pedigreeSegVar_of_parents P V₀ hi,
    Pedigree.inbreeding_founder P hp₁, Pedigree.inbreeding_founder P hp₂]
  push_cast
  ring

theorem pedigreeSegVar_eq_segregationVariance_of_founders {n : ℕ} (P : Pedigree n) (V₀ : ℝ)
    {i : Fin n} {p : Fin n × Fin n} (hi : P.parents i = some p) (hne : p.1 ≠ p.2)
    (hp₁ : P.parents p.1 = none) (hp₂ : P.parents p.2 = none) :
    pedigreeSegVar P V₀ i = Rhone.Statistics.segregationVariance P V₀ i := by
  rw [pedigreeSegVar_founders P V₀ hi hp₁ hp₂]
  simp only [Rhone.Statistics.segregationVariance, hi,
    Rhone.Statistics.identityByDescent_of_founders P hp₁ hp₂ hne]
  ring

theorem pedigreeSegVar_selfed {n : ℕ} (P : Pedigree n) (V₀ : ℝ) {i f : Fin n}
    (hi : P.parents i = some (f, f)) :
    pedigreeSegVar P V₀ i = V₀ / 2 * (1 - (P.inbreeding f : ℝ)) := by
  rw [pedigreeSegVar_of_parents P V₀ hi]
  ring

/-- Source: barton_etheridge_veber2017, sec. 2. -/
theorem pedigree_inbreeding_segregation_variance
    {n M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : Pedigree n) {i : Fin n} {p : Fin n × Fin n} (hi : P.parents i = some p)
    (α v : Fin M → ℝ) (V₀ : ℝ) (hV₀ : V₀ = 2 * ∑ k, α k ^ 2 * v k)
    (G₁ G₂ : Ω → DiploidGenotype M)
    (hInt₁ : ∀ k, Integrable (fun ω => alleleDiff (G₁ ω) k ^ 2) μ)
    (hInt₂ : ∀ k, Integrable (fun ω => alleleDiff (G₂ ω) k ^ 2) μ)
    (h₁ : ∀ k, (∫ ω, alleleDiff (G₁ ω) k ^ 2 ∂μ) =
      (1 - (P.inbreeding p.1 : ℝ)) * (2 * v k))
    (h₂ : ∀ k, (∫ ω, alleleDiff (G₂ ω) k ^ 2 ∂μ) =
      (1 - (P.inbreeding p.2 : ℝ)) * (2 * v k)) :
    (∫ ω, condSegVar α (G₁ ω) (G₂ ω) ∂μ) = pedigreeSegVar P V₀ i := by
  unfold condSegVar
  have hInt : ∀ k ∈ (Finset.univ : Finset (Fin M)),
      Integrable (fun ω => α k ^ 2 * (alleleDiff (G₁ ω) k ^ 2 + alleleDiff (G₂ ω) k ^ 2)) μ :=
    fun k _ => ((hInt₁ k).add (hInt₂ k)).const_mul (α k ^ 2)
  rw [integral_const_mul, integral_finsetSum Finset.univ hInt]
  have hterm : ∀ k : Fin M,
      (∫ ω, α k ^ 2 * (alleleDiff (G₁ ω) k ^ 2 + alleleDiff (G₂ ω) k ^ 2) ∂μ) =
        α k ^ 2 * (v k * (4 - 2 * ((P.inbreeding p.1 : ℝ) + (P.inbreeding p.2 : ℝ)))) := fun k => by
    rw [integral_const_mul, integral_add (hInt₁ k) (hInt₂ k), h₁ k, h₂ k]
    ring
  simp_rw [hterm]
  rw [pedigreeSegVar_of_parents P V₀ hi, hV₀]
  have hfactor :
      (∑ k : Fin M,
        α k ^ 2 * (v k * (4 - 2 * ((P.inbreeding p.1 : ℝ) + (P.inbreeding p.2 : ℝ))))) =
      (4 - 2 * ((P.inbreeding p.1 : ℝ) + (P.inbreeding p.2 : ℝ))) *
        ∑ k : Fin M, α k ^ 2 * v k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hfactor]
  ring

theorem pedigreeSegVar_selfingLine_two (V₀ : ℝ) :
    pedigreeSegVar Pedigree.selfingLine V₀ 2 = V₀ / 4 := by
  rw [pedigreeSegVar_selfed Pedigree.selfingLine V₀ (i := 2) (f := 1) rfl,
    Pedigree.selfingLine_inbreeding_one]
  push_cast
  ring

theorem pedigreeSegVar_sibMating_four (V₀ : ℝ) :
    pedigreeSegVar Pedigree.sibMating V₀ 4 = V₀ / 2 := by
  rw [pedigreeSegVar_of_parents Pedigree.sibMating V₀ (i := 4) (p := (2, 3)) rfl,
    Pedigree.inbreeding_of_parents Pedigree.sibMating (i := 2) (p := (0, 1)) rfl,
    Pedigree.inbreeding_of_parents Pedigree.sibMating (i := 3) (p := (0, 1)) rfl,
    Pedigree.kinship_founders Pedigree.sibMating (i := 0) (j := 1) (by decide) rfl rfl]
  push_cast
  ring

end Rhone.Statistics.InfinitesimalModel
