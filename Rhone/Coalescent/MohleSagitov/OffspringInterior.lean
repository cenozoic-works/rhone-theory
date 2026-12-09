/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.OffspringTails
public import Rhone.Coalescent.MohleSagitov.CanningsDistinctErrorGen

/-! # Control of the coordinate faces of the tilted offspring measures -/

@[expose] public section

namespace Rhone.Coalescent.MohleSagitov

open MeasureTheory Finset Filter Topology Rhone.MarkovChain
open XiExpansion
open scoped NNReal ENNReal BoundedContinuousFunction

noncomputable section

private theorem weighted_injSum_eq_labelled {N r : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hr : r ≤ N) (f : Fin r → ℕ → ℝ) :
    ∑ ω, M.w ω * injSum (fun j i => f j (M.ν ω i)) =
      (N.descFactorial r : ℝ) * ∑ ω, M.w ω * ∏ j, f j (M.ν ω (Fin.castLE hr j)) := by
  classical
  let E := ∑ ω, M.w ω * ∏ j, f j (M.ν ω (Fin.castLE hr j))
  have h (e : Fin r → Fin N) (he : Function.Injective e) :
      ∑ ω, M.w ω * ∏ j, f j (M.ν ω (e j)) = E := by
    let q : Fin r → Fin N := Fin.castLE hr
    let eq : Set.range q ≃ Set.range e :=
      (Equiv.ofInjective q (Fin.castLE_injective hr)).symm.trans (Equiv.ofInjective e he)
    let σ : Equiv.Perm (Fin N) := Equiv.extendSubtype eq
    have hσ (j : Fin r) : σ (q j) = e j := by
      rw [Equiv.extendSubtype_apply_of_mem eq (q j) (Set.mem_range_self j)]
      simp [eq]
    have h := M.exchangeable σ (fun ν => ∏ j, f j (ν (q j)))
    simpa only [hσ, E, q] using h
  have ht (e : Fin r → Fin N) :
      (∑ ω, M.w ω * (if Function.Injective e then ∏ j, f j (M.ν ω (e j)) else 0)) =
        if Function.Injective e then E else 0 := by
    by_cases he : Function.Injective e
    · simpa only [he, ↓reduceIte] using h e he
    · simp [he]
  unfold injSum
  simp only [mul_sum]
  rw [sum_comm, sum_congr rfl (fun e _ => ht e), sum_ite, sum_const_zero, add_zero,
    sum_const, nsmul_eq_mul, ← mul_sum]
  change _ * E = _ * E
  congr 1
  have hg :
      (univ.filter fun e : Fin r → Fin N => Function.Injective e).card = N.descFactorial r := by
    rw [← Fintype.card_subtype,
      Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin r) (Fin N)),
      Fintype.card_embedding_eq]
    simp
  exact_mod_cast hg

private def markedFactorialWeight (N : ℕ) {r : ℕ} (j : Fin r)
    (φ : ℝ → ℝ) (i : Fin r) (a : ℕ) : ℝ :=
  ((a.descFactorial 2 : ℝ) / (N : ℝ) ^ 2) * (if i = j then φ ((a : ℝ) / N) else 1)

private theorem integral_coordinate_eq_marked_injSum {N r : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hr : r ≤ N) (hN : 0 < N) {c : ℝ} (hc : 0 < c)
    (j : Fin r) (φ : ℝ → ℝ) (hφ : Continuous φ) :
    ∫ y, φ (simplexCoordinate j y) ∂offspringSimplexMeasure M hr hN c =
      ((N : ℝ) ^ r / (N.descFactorial r : ℝ)) / c *
        ∑ ω, M.w ω * injSum (fun i m => markedFactorialWeight N j φ i (M.ν ω m)) := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hd : (N.descFactorial r : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hr).ne'
  have hcomp : Continuous (fun y => φ (simplexCoordinate j y)) :=
    hφ.comp (simplexCoordinate j).continuous
  rw [integral_offspringSimplexMeasure M hr hN hc.le _ hcomp,
    weighted_injSum_eq_labelled M hr (markedFactorialWeight N j φ)]
  rw [← mul_assoc]
  have hscale :
      (N : ℝ) ^ r / (N.descFactorial r : ℝ) / c * (N.descFactorial r : ℝ) =
        (N : ℝ) ^ r / c := by field_simp
  rw [hscale, mul_sum]
  apply sum_congr rfl
  intro ω _
  simp only [offspringFactorialWeight, simplexCoordinate, ContinuousMap.coe_mk,
    offspringSimplexPoint,
    markedFactorialWeight, prod_mul_distrib, prod_div_distrib, prod_const, card_univ,
    Fintype.card_fin, ← pow_mul, prod_ite_eq', mem_univ, ↓reduceIte]
  rw [mul_comm 2 r, pow_mul, pow_two]
  field_simp

private theorem marked_injSum_le {N r : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hN : 0 < N) (hr : 2 ≤ r)
    (j : Fin r) (φ : ℝ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hφ0 : ∀ u, 0 ≤ φ u) (hφ1 : ∀ u, φ u ≤ 1) (hφcut : ∀ u, δ < u → φ u = 0)
    (ω : Ω) :
    injSum (fun i m => markedFactorialWeight N j φ i (M.ν ω m)) ≤ δ * offF (M.ν ω) 2 := by
  classical
  let p : Fin N → ℝ := offspringProportion M ω
  let a (m : Fin N) := ((M.ν ω m).descFactorial 2 : ℝ) / (N : ℝ) ^ 2
  let f (i : Fin r) (m : Fin N) := markedFactorialWeight N j φ i (M.ν ω m)
  have h0 (i : Fin r) (m : Fin N) : 0 ≤ f i m := by
    unfold f markedFactorialWeight
    exact mul_nonneg (by positivity) (by split_ifs <;> simp [hφ0])
  have ha0 (m : Fin N) : 0 ≤ a m := by positivity
  have ha (m : Fin N) : a m ≤ p m ^ 2 := by
    change ((M.ν ω m).descFactorial 2 : ℝ) / (N : ℝ) ^ 2 ≤
      (((M.ν ω m : ℕ) : ℝ) / (N : ℝ)) ^ 2
    rw [div_pow]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow (M.ν ω m) 2)
      (by positivity)
  have hp (m : Fin N) : 0 ≤ p m := offspringProportion_nonneg _ _ _
  have hp1 (m : Fin N) : p m ≤ 1 := by
    exact (single_le_sum (f := p) (fun i _ => hp i) (mem_univ m)).trans_eq
      (sum_offspringProportion M hN ω)
  let V := ∑ m, a m
  have hV0 : 0 ≤ V := sum_nonneg fun m _ => ha0 m
  have hV1 : V ≤ 1 := by
    calc
      _ ≤ ∑ m, p m := by
        apply sum_le_sum
        intro m _
        exact (ha m).trans (by
          rw [pow_two]
          exact mul_le_of_le_one_right (hp m) (hp1 m))
      _ = 1 := sum_offspringProportion M hN ω
  have hs (i : Fin r) (hi : i ≠ j) : (∑ m, f i m) = V := by
    unfold f markedFactorialWeight V a
    simp [hi]
  have hj : (∑ m, f j m) ≤ δ := by
    calc
      _ ≤ ∑ m, δ * p m := by
        apply sum_le_sum
        intro m _
        change a m * (if j = j then φ (p m) else 1) ≤ _
        rw [ite_eq_left rfl]
        by_cases hm : δ < p m
        · rw [hφcut _ hm, mul_zero]
          exact mul_nonneg hδ (hp m)
        · exact (mul_le_of_le_one_right (ha0 m) (hφ1 (p m))).trans
            ((ha m).trans (by
              rw [pow_two]
              exact mul_le_mul_of_nonneg_right (le_of_not_gt hm) (hp m)))
      _ = δ := by rw [← mul_sum, sum_offspringProportion M hN ω, mul_one]
  have he : (∏ i ∈ (univ : Finset (Fin r)).erase j, ∑ m, f i m) = V ^ (r - 1) := by
    calc
      _ = ∏ _i ∈ (univ : Finset (Fin r)).erase j, V :=
        prod_congr rfl fun i hi => hs i (ne_of_mem_erase hi)
      _ = _ := by rw [prod_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
  change injSum f ≤ δ * V
  refine (injSum_le_prod_sum f h0).trans ?_
  rw [← mul_prod_erase univ _ (mem_univ j), he]
  apply mul_le_mul hj _ (by positivity) hδ
  simpa only [pow_one] using pow_le_pow_of_le_one hV0 hV1 (show 1 ≤ r - 1 by omega)

/-- Source: mohle_sagitov2001, eq. (17), (22), pp. 1551–1552. -/
theorem integral_offspringSimplexMeasure_coordinate_cutoff_le
    {N r : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω) (hr : 2 ≤ r)
    (hN : 2 * r ≤ N) {c : ℝ} (hc : 0 < c) (j : Fin r) (φ : ℝ → ℝ)
    (hφ : Continuous φ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hφ0 : ∀ u, 0 ≤ φ u) (hφ1 : ∀ u, φ u ≤ 1) (hφcut : ∀ u, δ < u → φ u = 0) :
    ∫ y, φ (simplexCoordinate j y) ∂offspringSimplexMeasure M (by omega) (by omega) c ≤
      2 ^ r * (M.pairCoalProb / c) * δ := by
  have hN0 : 0 < N := by omega
  have hN2 : 2 ≤ N := by omega
  have hκ := (kappa_bounds N r hN).2.1
  rw [integral_coordinate_eq_marked_injSum M (by omega) hN0 hc j φ hφ]
  have hsum : (∑ ω, M.w ω *
      injSum (fun i m => markedFactorialWeight N j φ i (M.ν ω m))) ≤
        δ * (M.pairCoalProb * ((N : ℝ) - 1) / N) := by
    rw [← sum_w_mul_variance M hN2, mul_sum]
    apply sum_le_sum
    intro ω _
    have he : offF (M.ν ω) 2 = (∑ i, offspringProportion M ω i ^ 2) - 1 / (N : ℝ) :=
      offF_two (M.sum_ν ω) hN0
    rw [← he, ← mul_assoc, mul_comm δ (M.w ω), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (marked_injSum_le M hN0 hr j φ hδ hφ0 hφ1 hφcut ω) (M.w_nonneg ω)
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hv0 : 0 ≤ (M.pairCoalProb * ((N : ℝ) - 1) / N) :=
    div_nonneg (mul_nonneg M.pairCoalProb_nonneg (sub_nonneg.mpr hn1)) (by positivity)
  have hterm : M.pairCoalProb * ((N : ℝ) - 1) / N ≤ M.pairCoalProb := by
    rw [mul_div_assoc]
    apply mul_le_of_le_one_right M.pairCoalProb_nonneg
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hκ0 : 0 ≤ (N : ℝ) ^ r / (N.descFactorial r : ℝ) / c := by positivity
  calc
    _ ≤ (((N : ℝ) ^ r / (N.descFactorial r : ℝ)) / c) *
      (δ * (M.pairCoalProb * ((N : ℝ) - 1) / N)) := mul_le_mul_of_nonneg_left hsum hκ0
    _ ≤ (2 ^ r / c) * (δ * M.pairCoalProb) :=
      mul_le_mul (div_le_div_of_nonneg_right hκ hc.le)
        (mul_le_mul_of_nonneg_left hterm hδ) (mul_nonneg hδ hv0) (by positivity)
    _ = _ := by ring

/-- Source: mohle_sagitov2001, eq. (17), (22), pp. 1551–1552. -/
theorem offspringSimplexMeasureSequence_cluster_coord_zero_null
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    {r : ℕ} (hr : 2 ≤ r) (hc : ∀ᶠ N in atTop, 0 < (M N).pairCoalProb)
    (F : FiniteMeasure (FiniteCoalescentSimplex r))
    (hF : MapClusterPt F atTop
      (offspringSimplexMeasureSequence M r (fun N => (M N).pairCoalProb))) (j : Fin r) :
    (F : Measure (FiniteCoalescentSimplex r)) {y | simplexCoordinate j y = 0} = 0 := by
  let A : Set (FiniteCoalescentSimplex r) := {y | simplexCoordinate j y = 0}
  have hAm : MeasurableSet A :=
    (isClosed_eq (simplexCoordinate j).continuous continuous_const).measurableSet
  change (F : Measure (FiniteCoalescentSimplex r)) A = 0
  rw [← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  by_contra! hpos
  let δ : ℝ := (F : Measure (FiniteCoalescentSimplex r)).real A / (2 * 2 ^ r)
  have hδ : 0 < δ := by positivity
  let φ (u : ℝ) := max 0 (1 - max 0 u / δ)
  have hφ : Continuous φ := by
    unfold φ
    fun_prop
  have hφ0 (u : ℝ) : 0 ≤ φ u := le_max_left _ _
  have hφ1 (u : ℝ) : φ u ≤ 1 :=
    max_le (by norm_num) (sub_le_self _ (div_nonneg (le_max_left _ _) hδ.le))
  have hφcut (u : ℝ) (hu : δ < u) : φ u = 0 := by
    unfold φ
    apply max_eq_left
    apply sub_nonpos.mpr
    exact (le_div_iff₀ hδ).mpr (by simpa using hu.le.trans (le_max_right 0 u))
  have hφzero : φ 0 = 1 := by simp [φ]
  let f (y : FiniteCoalescentSimplex r) := φ (simplexCoordinate j y)
  have hf : Continuous f := hφ.comp (simplexCoordinate j).continuous
  let W := offspringSimplexMeasureSequence M r (fun N => (M N).pairCoalProb)
  have hW : ∀ᶠ N in atTop, (∫ y, f y ∂(W N : Measure (FiniteCoalescentSimplex r))) ≤
      (2 : ℝ) ^ r * δ := by
    filter_upwards [eventually_ge_atTop (2 * r), hc] with N hN hcN
    have hfit : r ≤ N ∧ 0 < N := ⟨by omega, by omega⟩
    have hw : W N =
        ⟨offspringSimplexMeasure (M N) hfit.1 hfit.2 (M N).pairCoalProb, inferInstance⟩ := by
      unfold W offspringSimplexMeasureSequence
      exact dite_eq_left hfit
    rw [hw]
    change (∫ y, φ (simplexCoordinate j y) ∂offspringSimplexMeasure
      (M N) hfit.1 hfit.2 (M N).pairCoalProb) ≤ _
    have h := integral_offspringSimplexMeasure_coordinate_cutoff_le
      (M N) hr hN hcN j φ hφ hδ.le hφ0 hφ1 hφcut
    simpa only [div_self hcN.ne', mul_one] using h
  have hcont : Continuous (fun μ : FiniteMeasure (FiniteCoalescentSimplex r) =>
      ∫ y, f y ∂(μ : Measure (FiniteCoalescentSimplex r))) :=
    FiniteMeasure.continuous_integral_continuousMap (⟨f, hf⟩ :
      C(FiniteCoalescentSimplex r, ℝ))
  have hclosed : IsClosed {μ : FiniteMeasure (FiniteCoalescentSimplex r) |
      (∫ y, f y ∂(μ : Measure (FiniteCoalescentSimplex r))) ≤ (2 : ℝ) ^ r * δ} :=
    isClosed_le hcont continuous_const
  have hIf : (∫ y, f y ∂(F : Measure (FiniteCoalescentSimplex r))) ≤ (2 : ℝ) ^ r * δ :=
    hclosed.mem_of_mapClusterPt hF hW
  have hdom : (F : Measure (FiniteCoalescentSimplex r)).real A ≤
      ∫ y, f y ∂(F : Measure (FiniteCoalescentSimplex r)) := by
    rw [← integral_indicator_one hAm]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hAm)
      ((BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩).integrable _) (fun y => ?_)
    classical
    by_cases hy : y ∈ A
    · have hz : simplexCoordinate j y = 0 := hy
      rw [Set.indicator_of_mem hy]
      change 1 ≤ φ (simplexCoordinate j y)
      rw [hz, hφzero]
    · rw [Set.indicator_of_notMem hy]
      exact hφ0 _
  have he := hdom.trans hIf
  have h2 : (0 : ℝ) < 2 ^ r := by positivity
  dsimp only [δ] at he
  have hm : (2 : ℝ) ^ r *
      ((F : Measure (FiniteCoalescentSimplex r)).real A / (2 * 2 ^ r)) =
      (F : Measure (FiniteCoalescentSimplex r)).real A / 2 := by field_simp
  rw [hm] at he
  linarith

/-- Source: mohle_sagitov2001, eq. (22), p. 1552. -/
theorem offspringSimplexMeasureSequence_cluster_posOrthant_compl_null
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    {r : ℕ} (hr : 2 ≤ r) (hc : ∀ᶠ N in atTop, 0 < (M N).pairCoalProb)
    (F : FiniteMeasure (FiniteCoalescentSimplex r))
    (hF : MapClusterPt F atTop
      (offspringSimplexMeasureSequence M r (fun N => (M N).pairCoalProb))) :
    (F : Measure (FiniteCoalescentSimplex r)) (offspringUpperOrthant (fun _ => 0))ᶜ = 0 := by
  apply measure_mono_null
    (t := ⋃ j : Fin r, {y | simplexCoordinate j y = 0}) _
    (measure_iUnion_null (offspringSimplexMeasureSequence_cluster_coord_zero_null M hr hc F hF))
  intro y hy
  simp only [Set.mem_compl_iff, offspringUpperOrthant, Set.mem_ofPred_eq, not_forall,
    not_lt] at hy
  obtain ⟨j, hj⟩ := hy
  have h0 : 0 ≤ simplexCoordinate j y := (y.val j).property.1
  exact Set.mem_iUnion.mpr ⟨j, le_antisymm hj h0⟩

end

end Rhone.Coalescent.MohleSagitov
