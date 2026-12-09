/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.XiGenerator.Bridge
public import Rhone.Coalescent.MohleSagitov.RankedSimplexWeakLimits
public import Rhone.Coalescent.MohleSagitov.RankedSimplexCentralPowers

/-! # The ranked simplex as ranked paintbox masses with dust -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open MeasureTheory Finset Filter
open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition
open scoped ENNReal

/-- Source: schweinsberg2000, Lemma 26, p. 32; berestycki2009, sec. 1.1, Definition 1.2. -/
def massValue (x : RankedSimplex) : ℕ → ℝ≥0∞
  | 0 => ENNReal.ofReal (1 - ∑' n, x.val n)
  | n + 1 => ENNReal.ofReal (x.val n)

/-- Source: schweinsberg2000, Lemma 26, p. 32; berestycki2009, sec. 1.1, Definition 1.2. -/
theorem massValue_hasSum (x : RankedSimplex) : HasSum (massValue x) 1 := by
  have hs := summable_rankedSimplex x
  have h1 : ∑' m, massValue x m = 1 := by
    rw [tsum_eq_zero_add' (ENNReal.summable (f := fun n => massValue x (n + 1)))]
    simp only [massValue]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => x.property.1 n) hs,
      ← ENNReal.ofReal_add (sub_nonneg.mpr (rankedSimplex_tsum_le_one x))
        (tsum_nonneg fun n => x.property.1 n)]
    simp
  rw [← h1]
  exact ENNReal.summable.hasSum

/-- Source: berestycki2009, sec. 1.1, Definition 1.2, pp. 8--10. -/
theorem tsum_succ_le_one (p : PMF ℕ) : ∑' n, p (n + 1) ≤ 1 := by
  have h := p.tsum_coe
  rw [tsum_eq_zero_add' (ENNReal.summable (f := fun n => p (n + 1)))] at h
  rw [← h]
  exact le_add_self

/-- Source: schweinsberg2000, Lemma 26, p. 32; berestycki2009, sec. 1.1, Definition 1.2. -/
def simplexToMass (x : RankedSimplex) : RankedMass :=
  ⟨⟨massValue x, massValue_hasSum x⟩, fun _ _ hab =>
    ENNReal.ofReal_le_ofReal (x.property.2.1 hab)⟩

/-- Source: schweinsberg2000, Lemma 26, p. 32; berestycki2009, sec. 1.1, Definition 1.2. -/
def massToSimplex (p : RankedMass) : RankedSimplex :=
  ⟨fun n => (p.1 (n + 1)).toReal,
    fun n => ENNReal.toReal_nonneg,
    fun _ _ hab => ENNReal.toReal_mono
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one p.1 _)) (p.2 hab),
    fun n => by
      have hfin : ∀ i ∈ range n, p.1 (i + 1) ≠ ⊤ :=
        fun i _ => ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one p.1 _)
      change ∑ i ∈ range n, (p.1 (i + 1)).toReal ≤ 1
      rw [← ENNReal.toReal_sum hfin]
      refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
      simpa using (ENNReal.sum_le_tsum (range n)).trans (tsum_succ_le_one p.1)⟩

/-- Source: schweinsberg2000, Lemma 26, p. 32. -/
theorem massToSimplex_simplexToMass (x : RankedSimplex) :
    massToSimplex (simplexToMass x) = x := by
  apply Subtype.ext
  funext n
  exact ENNReal.toReal_ofReal (x.property.1 n)

/-- Source: schweinsberg2000, Lemma 26, p. 32. -/
theorem simplexToMass_massToSimplex (p : RankedMass) :
    simplexToMass (massToSimplex p) = p := by
  apply Subtype.ext
  apply PMF.ext
  intro m
  have hfin : ∀ n, p.1 (n + 1) ≠ ⊤ :=
    fun n => ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one p.1 _)
  cases m with
  | zero =>
    have h := p.1.tsum_coe
    rw [tsum_eq_zero_add' (ENNReal.summable (f := fun n => p.1 (n + 1)))] at h
    have hT : (∑' n, p.1 (n + 1)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
      (tsum_succ_le_one p.1)
    have h2 := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (PMF.apply_ne_top p.1 0) hT, ENNReal.tsum_toReal_eq hfin] at h2
    change ENNReal.ofReal (1 - ∑' n, (p.1 (n + 1)).toReal) = p.1 0
    rw [show 1 - ∑' n, (p.1 (n + 1)).toReal = (p.1 0).toReal by simp at h2; linarith,
      ENNReal.ofReal_toReal (PMF.apply_ne_top p.1 0)]
  | succ n =>
    change ENNReal.ofReal (p.1 (n + 1)).toReal = p.1 (n + 1)
    exact ENNReal.ofReal_toReal (hfin n)

/-- Source: berestycki2009, sec. 1.1, Definition 1.2, pp. 8--10. -/
theorem measurable_of_rankedMass_apply {X : Type*} [MeasurableSpace X] (f : X → RankedMass)
    (h : ∀ n, Measurable fun x => (f x).1 n) : Measurable f := by
  refine (measurable_iff_comap_le).2 ?_
  change MeasurableSpace.comap f
    (MeasurableSpace.comap (fun s : RankedMass => fun n => s.1 n) inferInstance) ≤ _
  rw [MeasurableSpace.comap_comp]
  exact (measurable_iff_comap_le).1 (measurable_pi_iff.2 h)

/-- Source: schweinsberg2000, Lemma 26, p. 32. -/
theorem measurable_coord (n : ℕ) : Measurable fun x : RankedSimplex => x.val n :=
  ((continuous_apply n).comp continuous_subtype_val).borel_measurable

/-- Source: schweinsberg2000, Lemma 26, p. 32. -/
theorem measurable_simplexToMass : Measurable simplexToMass := by
  apply measurable_of_rankedMass_apply
  intro n
  cases n with
  | zero =>
    have h : (fun x : RankedSimplex => (simplexToMass x).1 0) =
        fun x => 1 - ∑' n, ENNReal.ofReal (x.val n) := by
      funext x
      change ENNReal.ofReal (1 - ∑' n, x.val n) = _
      rw [ENNReal.ofReal_sub _ (tsum_nonneg fun n => x.property.1 n),
        ENNReal.ofReal_tsum_of_nonneg (fun n => x.property.1 n) (summable_rankedSimplex x),
        ENNReal.ofReal_one]
    rw [h]
    exact measurable_const.sub
      (Measurable.tsum fun n => ENNReal.measurable_ofReal.comp (measurable_coord n))
  | succ n => exact ENNReal.measurable_ofReal.comp (measurable_coord n)

/-- Source: schweinsberg2000, Lemma 26, p. 32. -/
theorem measurable_massToSimplex : Measurable massToSimplex := by
  have h : Measurable fun p : RankedMass => (massToSimplex p).val :=
    measurable_pi_iff.2 fun n =>
      (measurable_rankedMass_apply (n + 1)).ennreal_toReal
  have h' : @Measurable RankedMass RankedSimplex _ Subtype.instMeasurableSpace massToSimplex :=
    h.subtype_mk
  have hms : (Subtype.instMeasurableSpace : MeasurableSpace RankedSimplex) =
      rankedSimplexMeasurableSpace :=
    (Subtype.borelSpace (α := ℕ → ℝ) rankedSimplexSet).measurable_eq
  rw [← hms]
  exact h'

/-- Source: schweinsberg2000, Lemma 26, p. 32; berestycki2009, sec. 1.1, Definition 1.2. -/
def rankedSimplexMassEquiv : RankedSimplex ≃ᵐ RankedMass where
  toFun := simplexToMass
  invFun := massToSimplex
  left_inv := massToSimplex_simplexToMass
  right_inv := simplexToMass_massToSimplex
  measurable_toFun := measurable_simplexToMass
  measurable_invFun := measurable_massToSimplex

/-- Source: schweinsberg2000, Lemma 26, p. 32. -/
def zeroSimplex : RankedSimplex :=
  ⟨fun _ => 0, fun _ => le_rfl, fun _ _ _ => le_rfl, fun n => by simp⟩

/-- Source: berestycki2009, sec. 1.1, Definition 1.2, pp. 8--10. -/
theorem simplexToMass_zero : (simplexToMass zeroSimplex).1 = PMF.pure 0 := by
  apply PMF.ext
  intro m
  cases m with
  | zero =>
    change ENNReal.ofReal (1 - ∑' n, zeroSimplex.val n) = (PMF.pure 0 : PMF ℕ) 0
    simp [zeroSimplex, PMF.pure_apply]
  | succ n =>
    change ENNReal.ofReal (zeroSimplex.val n) = (PMF.pure 0 : PMF ℕ) (n + 1)
    simp [zeroSimplex, PMF.pure_apply]

/-- Source: schweinsberg2000, sec. 3, eq. (16)--(18), p. 11. -/
theorem paintboxCollisionMass_simplexToMass (x : RankedSimplex) :
    paintboxCollisionMass (simplexToMass x) = ENNReal.ofReal (rankedSimplexPowerSum 2 x) := by
  unfold paintboxCollisionMass rankedSimplexPowerSum
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg (x.property.1 n) 2)
    (summable_rankedSimplex_power x (le_refl 2))]
  apply tsum_congr
  intro n
  change (ENNReal.ofReal (x.val n)) ^ 2 = _
  rw [ENNReal.ofReal_pow (x.property.1 n)]

/-- Source: schweinsberg2000, sec. 3, eq. (16)--(18), p. 11. -/
theorem collisionMass_simplexToMass_eq_zero_iff (x : RankedSimplex) :
    paintboxCollisionMass (simplexToMass x) = 0 ↔ ∀ n, x.val n = 0 := by
  rw [paintboxCollisionMass_simplexToMass, ENNReal.ofReal_eq_zero,
    ← rankedSimplexPowerSum_two_eq_zero_iff]
  exact ⟨fun h => le_antisymm h (rankedSimplexPowerSum_nonneg 2 x), fun h => h.le⟩

/-- Source: schweinsberg2000, sec. 3, eq. (14)--(18), pp. 10--11. -/
theorem xiInjPower_single (p : RankedMass) (i k : ℕ) (hk : k ≠ 0) :
    xiInjPower p (Finsupp.single i k) = ∑' n, (p.1 (n + 1)) ^ k := by
  classical
  have hmem : ∀ j : (Finsupp.single i k).support, j.1 = i :=
    fun j => mem_singleton.mp (Finsupp.support_single_subset j.2)
  have : Unique (Finsupp.single i k).support :=
    ⟨⟨i, Finsupp.mem_support_iff.mpr (by simp [hk])⟩, fun j => Subtype.ext (hmem j)⟩
  let e : {c : (Finsupp.single i k).support → ℕ // Function.Injective c} ≃ ℕ :=
    { toFun := fun c => c.1 default
      invFun := fun n => ⟨fun _ => n, fun a b _ => Subsingleton.elim a b⟩
      left_inv := fun c => Subtype.ext (funext fun j => by
        rw [Subsingleton.elim j default])
      right_inv := fun n => rfl }
  unfold xiInjPower
  rw [← e.tsum_eq (fun n => (p.1 (n + 1)) ^ k)]
  apply tsum_congr
  intro c
  rw [Fintype.prod_unique]
  have h1 : ((Finsupp.single i k) (default : (Finsupp.single i k).support).1) = k := by
    rw [hmem default]
    simp
  rw [h1]
  rfl

/-- Source: schweinsberg2000, sec. 3, eq. (14)--(18), pp. 10--11; schweinsberg2000, Lemma 26, pp.
32--33. -/
theorem xiCentralProfile_simplexToMass_single (x : RankedSimplex) (i k : ℕ) (hk : 2 ≤ k) :
    xiCentralProfile (simplexToMass x) (Finsupp.single i k) = rankedSimplexCentralPower k x := by
  by_cases hx : ∀ n, x.val n = 0
  · have hC := (collisionMass_simplexToMass_eq_zero_iff x).mpr hx
    have h2 : rankedSimplexPowerSum 2 x = 0 := (rankedSimplexPowerSum_two_eq_zero_iff x).mpr hx
    simp only [xiCentralProfile, hC, ↓reduceIte, kingLeaf, rankedSimplexCentralPower, h2]
    by_cases hk2 : k = 2
    · subst hk2
      simp only [↓reduceIte, ite_eq_left_iff]
      exact fun h => absurd ⟨i, rfl⟩ h
    · have : ¬ ∃ j, Finsupp.single i k = Finsupp.single j 2 := by
        rintro ⟨j, hj⟩
        have h1 := congrArg (fun f => f i) hj
        simp only [Finsupp.single_apply, ↓reduceIte] at h1
        by_cases hji : j = i
        · subst hji
          simp only [↓reduceIte] at h1
          exact hk2 h1
        · simp only [hji, ↓reduceIte] at h1
          omega
      simp only [this, hk2, ↓reduceIte]
  · have hC : paintboxCollisionMass (simplexToMass x) ≠ 0 :=
      fun h => hx ((collisionMass_simplexToMass_eq_zero_iff x).mp h)
    have h2 : rankedSimplexPowerSum 2 x ≠ 0 :=
      fun h => hx ((rankedSimplexPowerSum_two_eq_zero_iff x).mp h)
    have hcond : (∀ j, (Finsupp.single i k) j ≠ 1) ∧ ∃ j, 2 ≤ (Finsupp.single i k) j := by
      refine ⟨fun j => ?_, ⟨i, by simp [hk]⟩⟩
      by_cases hj : i = j
      · subst hj; simp only [Finsupp.single_eq_same]; omega
      · simp [hj]
    simp only [xiCentralProfile, hC, eq_true hcond, ↓reduceIte, rankedSimplexCentralPower, h2]
    rw [xiInjPower_single _ i k (by omega), paintboxCollisionMass_simplexToMass]
    have hpow : ∑' n, ((simplexToMass x).1 (n + 1)) ^ k =
        ENNReal.ofReal (rankedSimplexPowerSum k x) := by
      unfold rankedSimplexPowerSum
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg (x.property.1 n) k)
        (summable_rankedSimplex_power x hk)]
      apply tsum_congr
      intro n
      change (ENNReal.ofReal (x.val n)) ^ k = _
      rw [ENNReal.ofReal_pow (x.property.1 n)]
    rw [hpow, ENNReal.toReal_div, ENNReal.toReal_ofReal (rankedSimplexPowerSum_nonneg k x),
      ENNReal.toReal_ofReal (rankedSimplexPowerSum_nonneg 2 x)]

/-- Source: schweinsberg2000, sec. 3, eq. (14)--(18), pp. 10--11; schweinsberg2000, Lemma 26, pp.
32--33. -/
theorem xiCentralLeaf_map_single (ν : Measure RankedSimplex) (i k : ℕ) (hk : 2 ≤ k) :
    xiCentralLeaf (ν.map simplexToMass) (Finsupp.single i k) =
      ∫ x, rankedSimplexCentralPower k x ∂ν := by
  unfold xiCentralLeaf
  rw [integral_map measurable_simplexToMass.aemeasurable
    (measurable_xiCentralProfile _).aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun x => xiCentralProfile_simplexToMass_single x i k hk)

end Rhone.Coalescent.MohleSagitov.XiExpansion
