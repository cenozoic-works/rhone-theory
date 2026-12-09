/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.XiGenerator.AssemblyGeneralScale
public import Rhone.Coalescent.Xi.Uniqueness
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Finite coordinate measures induced by Xi -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.MohleSagitov

open MeasureTheory ProbabilityTheory Finset Filter Topology
open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition Rhone.MarkovChain XiExpansion
open scoped ENNReal

/-- Source: schweinsberg2000, sec. 3, eq. (14)--(18). -/
abbrev XiCoordinateInjection (r : ℕ) := {j : Fin r → ℕ // Function.Injective j}

/-- Source: schweinsberg2000, sec. 3, eq. (14)--(18). -/
theorem tsum_xiCoordinatePower (x : RankedSimplex) {r : ℕ}
    (k : Fin r → ℕ) (hk : ∀ j, 2 ≤ k j) :
    (∑' c : XiCoordinateInjection r, ∏ j, ((simplexToMass x).1 (c.1 j + 1)) ^ k j) =
      ENNReal.ofReal (rankedSimplexDistinctPower k x) := by
  classical
  unfold rankedSimplexDistinctPower
  rw [ENNReal.ofReal_tsum_of_nonneg (fun c => by
    split_ifs
    · exact Finset.prod_nonneg fun j _ => pow_nonneg (x.property.1 _) _
    · exact le_rfl) (summable_distinct_terms k hk x)]
  refine (tsum_subtype {c : Fin r → ℕ | Function.Injective c}
    (fun c => ∏ j, ((simplexToMass x).1 (c j + 1)) ^ k j)).trans ?_
  apply tsum_congr
  intro c
  by_cases hc : Function.Injective c
  · rw [Set.indicator_of_mem hc]
    simp only [hc, ↓reduceIte]
    rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => pow_nonneg (x.property.1 _) _)]
    apply Finset.prod_congr rfl
    intro j _
    rw [ENNReal.ofReal_pow (x.property.1 _)]
    rfl
  · rw [Set.indicator_of_notMem hc]
    simp [hc]

/-- Source: schweinsberg2000, sec. 3, pp. 10--11. -/
def xiCoordinateWeight {r : ℕ} (p : RankedMass) (c : XiCoordinateInjection r) : ℝ≥0∞ :=
  (∏ j, p.1 (c.1 j + 1) ^ 2) / paintboxCollisionMass p

/-- Source: schweinsberg2000, sec. 3, pp. 10--11. -/
theorem tsum_xiCoordinateWeight_le_one {r : ℕ} (hr : 0 < r) (p : RankedMass)
    (hp : paintboxCollisionMass p ≠ 0) :
    ∑' c : XiCoordinateInjection r, xiCoordinateWeight p c ≤ 1 := by
  let x := massToSimplex p
  have hmass : paintboxCollisionMass p = ENNReal.ofReal (rankedSimplexPowerSum 2 x) := by
    simpa only [x, simplexToMass_massToSimplex] using paintboxCollisionMass_simplexToMass x
  have hpfin : paintboxCollisionMass p ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (paintboxCollisionMass_le_one p)
  simp_rw [xiCoordinateWeight, ENNReal.div_eq_inv_mul, ENNReal.tsum_mul_left]
  rw [← ENNReal.div_eq_inv_mul]
  apply (ENNReal.div_le_iff_le_mul (Or.inl hp) (Or.inl hpfin)).2
  rw [one_mul]
  calc
    (∑' c : XiCoordinateInjection r, ∏ j, p.1 (c.1 j + 1) ^ 2) =
        ENNReal.ofReal (rankedSimplexDistinctPower (fun _ : Fin r => 2) x) := by
      simpa only [x, simplexToMass_massToSimplex] using
        tsum_xiCoordinatePower x (fun _ : Fin r => 2) (fun _ => le_rfl)
    _ ≤ ENNReal.ofReal (rankedSimplexPowerSum 2 x ^ r) :=
      ENNReal.ofReal_le_ofReal (rankedSimplexDistinctPower_le_pow _ (fun _ => le_rfl) x)
    _ ≤ paintboxCollisionMass p := by
      rw [ENNReal.ofReal_pow (rankedSimplexPowerSum_nonneg 2 x), ← hmass]
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
      rw [pow_succ]
      calc
        paintboxCollisionMass p ^ n * paintboxCollisionMass p ≤
          1 * paintboxCollisionMass p := by
            gcongr
            exact pow_le_one₀ (show 0 ≤ paintboxCollisionMass p from zero_le)
              (paintboxCollisionMass_le_one p)
        _ = paintboxCollisionMass p := one_mul _

/-- Source: schweinsberg2000, sec. 3, pp. 10--11. -/
def xiCoordinateMeasure (r : ℕ) (p : RankedMass) : Measure (FiniteCoalescentSimplex r) :=
  if paintboxCollisionMass p = 0 then
    if r = 1 then Measure.dirac (simplexOrigin r) else 0
  else Measure.sum (fun c : XiCoordinateInjection r =>
    xiCoordinateWeight p c • Measure.dirac (xiSimplexPoint p c.1 c.2))

/-- Source: schweinsberg2000, sec. 3, pp. 10--11. -/
theorem xiCoordinateMeasure_mass_le_one {r : ℕ} (hr : 0 < r) (p : RankedMass) :
    xiCoordinateMeasure r p Set.univ ≤ 1 := by
  by_cases hp : paintboxCollisionMass p = 0
  · simp [xiCoordinateMeasure, hp]
    split_ifs <;> simp
  · simp only [xiCoordinateMeasure, hp, ↓reduceIte, Measure.sum_apply _ MeasurableSet.univ,
      Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact tsum_xiCoordinateWeight_le_one hr p hp

/-- Source: schweinsberg2000, sec. 3, pp. 10--11. -/
theorem measurable_xiSimplexPoint {r : ℕ} (c : XiCoordinateInjection r) :
    Measurable (fun p => xiSimplexPoint p c.1 c.2) := by
  apply Measurable.subtype_mk
  refine Measurable.of_eval fun i => ?_
  exact (measurable_rankedMass_apply (c.1 i + 1)).ennreal_toReal.subtype_mk

/-- Source: schweinsberg2000, sec. 3, pp. 10--11. -/
theorem measurable_xiCoordinateWeight {r : ℕ} (c : XiCoordinateInjection r) :
    Measurable (fun p => xiCoordinateWeight p c) := by
  unfold xiCoordinateWeight
  exact (Finset.measurable_fun_prod _ (fun j _ =>
    (measurable_rankedMass_apply (c.1 j + 1)).pow_const 2)).div
      measurable_paintboxCollisionMass

/-- Source: schweinsberg2000, sec. 3, pp. 10--11. -/
theorem measurable_xiCoordinateMeasure (r : ℕ) : Measurable (xiCoordinateMeasure r) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have heq : (fun p => xiCoordinateMeasure r p s) = fun p =>
      if paintboxCollisionMass p = 0 then (if r = 1 then Measure.dirac (simplexOrigin r) else 0) s
      else ∑' c : XiCoordinateInjection r,
        xiCoordinateWeight p c * Measure.dirac (xiSimplexPoint p c.1 c.2) s := by
    funext p
    by_cases h : paintboxCollisionMass p = 0
    · simp [xiCoordinateMeasure, h]
    · rw [xiCoordinateMeasure, ite_eq_right h, ite_eq_right h, Measure.sum_apply _ hs]
      rfl
  rw [heq]
  refine Measurable.ite
    (measurable_paintboxCollisionMass (measurableSet_singleton 0)) measurable_const ?_
  refine Measurable.tsum fun c => ?_
  exact (measurable_xiCoordinateWeight c).mul
    ((Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp (measurable_xiSimplexPoint c)))

/-- Source: schweinsberg2000, sec. 3, pp. 10--11. -/
def xiCoordinateKernel (r : ℕ) : Kernel RankedMass (FiniteCoalescentSimplex r) :=
  ⟨xiCoordinateMeasure r, measurable_xiCoordinateMeasure r⟩

/-- Source: schweinsberg2000, sec. 3, pp. 10--11. -/
theorem isFiniteKernel_xiCoordinateKernel {r : ℕ} (hr : 0 < r) :
    IsFiniteKernel (xiCoordinateKernel r) :=
  ⟨⟨1, ENNReal.one_lt_top, xiCoordinateMeasure_mass_le_one hr⟩⟩

/-- Source: schweinsberg2000, sec. 3, pp. 10--11. -/
theorem integral_xiCoordinateKernel {r : ℕ} (hr : 0 < r)
    (g : FiniteCoalescentSimplex r → ℝ) (p : RankedMass) :
    ∫ x, g x ∂xiCoordinateKernel r p = xiWeightedCoordinate r g p := by
  change ∫ x, g x ∂xiCoordinateMeasure r p = _
  by_cases hp : paintboxCollisionMass p = 0
  · by_cases he : r = 1
    · simp [xiCoordinateMeasure, xiWeightedCoordinate, hp, he, integral_dirac]
    · simp [xiCoordinateMeasure, xiWeightedCoordinate, hp, he]
  · rw [xiCoordinateMeasure, ite_eq_right hp, xiWeightedCoordinate, ite_eq_right hp]
    have hfinite (c : XiCoordinateInjection r) : xiCoordinateWeight p c ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        ((ENNReal.le_tsum c).trans (tsum_xiCoordinateWeight_le_one hr p hp))
    simpa only [smul_eq_mul, xiCoordinateWeight] using (integral_sum_dirac (f := g) hfinite)

/-- Source: schweinsberg2000, sec. 3, pp. 10--11. -/
theorem integral_xiCoordinateMixture {r : ℕ} (hr : 0 < r) (Ξ : Measure RankedMass)
    [IsFiniteMeasure Ξ] (g : FiniteCoalescentSimplex r → ℝ) (hg : Continuous g) :
    ∫ x, g x ∂(xiCoordinateKernel r ∘ₘ Ξ) = ∫ p, xiWeightedCoordinate r g p ∂Ξ := by
  let hk : IsFiniteKernel (xiCoordinateKernel r) := isFiniteKernel_xiCoordinateKernel hr
  have hint : Integrable g (xiCoordinateKernel r ∘ₘ Ξ) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  rw [Measure.comp_eq_comp_const_apply] at hint ⊢
  rw [Kernel.integral_comp hint]
  simp only [Kernel.const_apply, integral_xiCoordinateKernel hr]

private theorem xiCoordinateWeight_monomial {r : ℕ} (p : RankedMass)
    (c : XiCoordinateInjection r) (b : Fin r → ℕ) :
    (xiCoordinateWeight p c).toReal * simplexMonomial b (xiSimplexPoint p c.1 c.2) =
      ((∏ j, p.1 (c.1 j + 1) ^ (b j + 2)) / paintboxCollisionMass p).toReal := by
  simp only [xiCoordinateWeight, simplexMonomial, simplexCoordinate, xiSimplexPoint,
    ContinuousMap.coe_mk, ENNReal.toReal_div, ENNReal.toReal_prod, ENNReal.toReal_pow]
  rw [div_mul_eq_mul_div, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [pow_add, mul_comm]

/-- Source: schweinsberg2000, sec. 3, pp. 10--11. -/
theorem xiWeightedCoordinate_monomial {r : ℕ} (b : Fin r → ℕ) (x : RankedSimplex) :
    xiWeightedCoordinate r (simplexMonomial b) (simplexToMass x) =
      rankedSimplexDistinctCentral (fun j => b j + 2) x := by
  classical
  by_cases hp : paintboxCollisionMass (simplexToMass x) = 0
  · have hz := (collisionMass_simplexToMass_eq_zero_iff x).1 hp
    rw [rankedSimplexDistinctCentral_zero _ x hz, xiWeightedCoordinate, ite_eq_left hp]
    by_cases hr : r = 1
    · subst r
      have hb : (∀ j : Fin 1, b j + 2 = 2) ↔ b 0 = 0 := by
        constructor
        · intro h
          have := h 0
          omega
        · intro h j
          simp [Subsingleton.elim j (0 : Fin 1), h]
      simp only [ite_true, true_and, hb, simplexMonomial, Fin.prod_univ_one,
        simplexCoordinate, ContinuousMap.coe_mk, simplexOrigin]
      split_ifs with h
      · simp [h]
      · exact zero_pow h
    · simp [hr]
  · have hmass := paintboxCollisionMass_simplexToMass x
    have hS : rankedSimplexPowerSum 2 x ≠ 0 := by
      intro h
      apply hp
      simp [hmass, h]
    have hfin (c : XiCoordinateInjection r) :
        (∏ j, (simplexToMass x).1 (c.1 j + 1) ^ (b j + 2)) /
          paintboxCollisionMass (simplexToMass x) ≠ ∞ := by
      apply ENNReal.div_ne_top _ hp
      exact ENNReal.prod_ne_top (fun j _ => ENNReal.pow_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (xiMass_le_one _ _)))
    rw [xiWeightedCoordinate, ite_eq_right hp]
    change (∑' c : XiCoordinateInjection r,
      (xiCoordinateWeight (simplexToMass x) c).toReal *
        simplexMonomial b (xiSimplexPoint (simplexToMass x) c.1 c.2)) = _
    simp_rw [xiCoordinateWeight_monomial]
    rw [← ENNReal.tsum_toReal_eq hfin]
    simp_rw [ENNReal.div_eq_inv_mul, ENNReal.tsum_mul_left]
    rw [← ENNReal.div_eq_inv_mul, tsum_xiCoordinatePower x _ (fun j => by omega), hmass,
      ENNReal.toReal_div, ENNReal.toReal_ofReal (rankedSimplexDistinctPower_nonneg _ x),
      ENNReal.toReal_ofReal (rankedSimplexPowerSum_nonneg 2 x), rankedSimplexDistinctCentral,
      ite_eq_right hS]

/-- Source: schweinsberg2000, sec. 3, eq. (19). -/
theorem xiCoordinateMixture_eq_of_leaves
    (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r))
    (hsym : ∀ r, 0 < r → SymmetricSimplexMeasure (F r : Measure (FiniteCoalescentSimplex r)))
    (ν : Measure RankedSimplex) [IsFiniteMeasure ν]
    (hleaf : ∀ k : ℕ →₀ ℕ, (∀ i, k i ≠ 1) → (∃ i, 2 ≤ k i) →
      IntegralRates.centralProfileIntegral F k = xiCentralLeaf (ν.map simplexToMass) k)
    {r : ℕ} (hr : 0 < r) :
    xiCoordinateKernel r ∘ₘ (ν.map simplexToMass) = (F r : Measure _) := by
  have hνmap : IsFiniteMeasure (ν.map simplexToMass) :=
    Measure.isFiniteMeasure_map ν simplexToMass
  have hkernel : IsFiniteKernel (xiCoordinateKernel r) := isFiniteKernel_xiCoordinateKernel hr
  apply simplex_measure_eq_of_monomials
  intro b
  let k : ℕ →₀ ℕ := Finsupp.onFinset (range r)
    (fun n => if h : n < r then b ⟨n, h⟩ + 2 else 0)
    (fun a ha => by
      rw [mem_range]
      by_contra h
      exact ha (dite_eq_right h))
  have hk (j : Fin r) : k j.val = b j + 2 := by
    simp only [k, Finsupp.onFinset_apply, dite_eq_left j.isLt]
  have hs (i : ℕ) : i ∈ k.support ↔ ∃ j : Fin r, j.val = i := by
    rw [Finsupp.mem_support_iff]
    constructor
    · intro hi
      have : i < r := by
        by_contra h
        exact hi (dite_eq_right h)
      exact ⟨⟨i, this⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      rw [hk]
      omega
  have hk1 (i : ℕ) : k i ≠ 1 := by
    by_cases h : i < r
    · rw [hk ⟨i, h⟩]
      omega
    · change (if h' : i < r then b ⟨i, h'⟩ + 2 else 0) ≠ 1
      simp [h]
  have hk2 (j : Fin r) : 2 ≤ k j.val := by rw [hk]; omega
  have he := hleaf k hk1 ⟨0, hk2 ⟨0, hr⟩⟩
  rw [IntegralRates.centralProfileIntegral_eq_of_enum F hsym k hr Fin.val
    Fin.val_injective hs, xiCentralLeaf_map_enum ν hr Fin.val Fin.val_injective k hs hk2] at he
  have hsub : (fun j : Fin r => k j.val - 2) = b := by
    funext j
    rw [hk]
    omega
  have hadd : (fun j : Fin r => k j.val) = fun j => b j + 2 := funext hk
  rw [hsub, hadd] at he
  rw [integral_xiCoordinateMixture hr _ _ (continuous_simplexMonomial b)]
  have hmeas : StronglyMeasurable (xiWeightedCoordinate r (simplexMonomial b)) := by
    simpa only [integral_xiCoordinateKernel hr] using
      StronglyMeasurable.integral_kernel (κ := xiCoordinateKernel r)
        (continuous_simplexMonomial b).stronglyMeasurable
  rw [integral_map measurable_simplexToMass.aemeasurable hmeas.aestronglyMeasurable]
  simpa only [xiWeightedCoordinate_monomial] using he.symm

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, eq. (19), Thm. 2. -/
theorem existsUnique_xi_generator_limit_with_coordinate_measures
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    (c : ℕ → ℝ) (hc : ∀ᶠ N in atTop, 0 < c N)
    (hordered : ∀ (r : ℕ) (k : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ k i) → Antitone k →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment k /
        (c N * (N : ℝ) ^ ((∑ i, k i) - r))) atTop (𝓝 L)) :
    ∃! Ξ : Measure RankedMass, ∃ _ : IsFiniteMeasure Ξ,
      (∀ (α : Type) [Fintype α] [DecidableEq α],
        Tendsto (fun N => fun π σ : Finpartition (univ : Finset α) =>
          ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N)
          atTop (𝓝 (xiPartitionChain (α := α) Ξ).Q)) ∧
      (∀ F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r),
        (∀ r, 0 < r → CentralMomentRepresentation M r c (F r)) →
        ∀ (r : ℕ) (_ : 0 < r) (g : FiniteCoalescentSimplex r → ℝ), Continuous g →
          (∫ x, g x ∂(F r : Measure _)) = ∫ p, xiWeightedCoordinate r g p ∂Ξ) := by
  obtain ⟨ν, hν, hone, hmany⟩ := exists_finiteMeasure_leaf_moments_gen M c hc hordered
  let Ξ := ν.map simplexToMass
  let hΞ : IsFiniteMeasure Ξ := Measure.isFiniteMeasure_map ν simplexToMass
  have hleaf (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r))
      (hF : ∀ r, 0 < r → CentralMomentRepresentation M r c (F r)) :=
    leaf_identity_all M c F hF ν hone hmany
  have hG (α : Type) [Fintype α] [DecidableEq α] :
      Tendsto (fun N => fun π σ : Finpartition (univ : Finset α) =>
        ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N)
        atTop (𝓝 (xiPartitionChain (α := α) Ξ).Q) :=
    tendsto_xiGenerator_of_source_leaf_family M c hc hordered Ξ hleaf
  refine ⟨Ξ, ⟨hΞ, hG, ?_⟩, ?_⟩
  · intro F hF r hr g hg
    rw [← xiCoordinateMixture_eq_of_leaves F (fun j hj => (hF j hj).1) ν (hleaf F hF) hr]
    exact integral_xiCoordinateMixture hr Ξ g hg
  · rintro Ξ' ⟨hfin, hG', _⟩
    apply xiPartitionChain_measure_injective_of_fin
    intro n
    funext π σ
    exact tendsto_nhds_unique
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hG' (Fin n)) π) σ)
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hG (Fin n)) π) σ)

end Rhone.Coalescent.MohleSagitov
