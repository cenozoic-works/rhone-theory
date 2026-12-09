/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.OffspringWeakLimit
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Joint offspring tails and inverse factorial tilting -/

@[expose] public section

namespace Rhone.Coalescent.MohleSagitov

open MeasureTheory Finset Filter Topology Rhone.MarkovChain
open scoped NNReal ENNReal BoundedContinuousFunction

noncomputable section

/-- Source: mohle_sagitov2001, eq. (22), p. 1552. -/
def offspringUpperOrthant {r : ℕ} (x : Fin r → ℝ) : Set (FiniteCoalescentSimplex r) :=
  {y | ∀ i, x i < simplexCoordinate i y}

/-- Source: mohle_sagitov2001, eq. (22), (23), pp. 1552–1553. -/
theorem isOpen_offspringUpperOrthant {r : ℕ} (x : Fin r → ℝ) :
    IsOpen (offspringUpperOrthant x) := by
  rw [show offspringUpperOrthant x = ⋂ i : Fin r, {y | x i < simplexCoordinate i y} by
    ext y
    simp [offspringUpperOrthant]]
  exact isOpen_iInter_of_finite (fun i =>
    isOpen_lt continuous_const (simplexCoordinate i).continuous)

/-- Source: mohle_sagitov2001, eq. (23), p. 1553, p. 1558. -/
def offspringTailProbability {N r : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hr : r ≤ N) (hN : 0 < N) (x : Fin r → ℝ) : ℝ := by
  classical
  exact ∑ ω, if offspringSimplexPoint M hr hN ω ∈ offspringUpperOrthant x then M.w ω else 0

/-- Source: mohle_sagitov2001, eq. (23), p. 1553, p. 1558. -/
def inverseOffspringFactorialTilt {r : ℕ} (N : ℕ) (y : FiniteCoalescentSimplex r) : ℝ :=
  (∏ i, simplexCoordinate i y * (simplexCoordinate i y - 1 / (N : ℝ)))⁻¹

private theorem measurable_inverseOffspringFactorialTilt {r : ℕ} (N : ℕ) :
    Measurable (inverseOffspringFactorialTilt (r := r) N) := by
  unfold inverseOffspringFactorialTilt
  fun_prop

private theorem integral_offspringSimplexMeasure_measurable {N r : ℕ} {Ω : Type*}
    [Fintype Ω] (M : CanningsModel N Ω) (hr : r ≤ N) (hN : 0 < N) {c : ℝ} (hc : 0 ≤ c)
    (f : FiniteCoalescentSimplex r → ℝ) :
    ∫ x, f x ∂offspringSimplexMeasure M hr hN c =
      ∑ ω, offspringFactorialWeight M hr c ω * f (offspringSimplexPoint M hr hN ω) := by
  classical
  unfold offspringSimplexMeasure
  rw [integral_finsetSum_measure]
  · apply sum_congr rfl
    intro ω _
    rw [integral_smul_nnreal_measure, integral_dirac]
    change ((offspringFactorialWeight M hr c ω).toNNReal : ℝ) * _ = _
    rw [Real.coe_toNNReal _ (offspringFactorialWeight_nonneg M hr hc ω)]
  · intro ω _
    exact (integrable_dirac (by simp)).smul_measure (by norm_num)

private theorem factorialTilt_product_at_offspringSimplexPoint {N r : ℕ} {Ω : Type*}
    [Fintype Ω] (M : CanningsModel N Ω) (hr : r ≤ N) (hN : 0 < N) (ω : Ω) :
    (∏ i, simplexCoordinate i (offspringSimplexPoint M hr hN ω) *
        (simplexCoordinate i (offspringSimplexPoint M hr hN ω) - 1 / (N : ℝ))) =
      (∏ i, ((M.ν ω (Fin.castLE hr i)).descFactorial 2 : ℝ)) / (N : ℝ) ^ (r * 2) := by
  simp only [simplexCoordinate, ContinuousMap.coe_mk, offspringSimplexPoint]
  have h (a : ℕ) :
      ((a : ℝ) / N) * ((a : ℝ) / N - 1 / N) =
        (a.descFactorial 2 : ℝ) / (N : ℝ) ^ 2 := by
    rw [← sub_div, div_mul_div_comm, ← pow_two, Nat.cast_descFactorial_two]
  simp only [h, prod_div_distrib, prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm 2]

/-- Source: mohle_sagitov2001, eq. (23), pp. 1553, 1558. -/
theorem scaled_offspringTailProbability_eq_integral {N r : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hr : r ≤ N) (hN : 0 < N) {c : ℝ} (hc : 0 < c)
    (x : Fin r → ℝ) (hx : ∀ i, 1 / (N : ℝ) ≤ x i) :
    ((N : ℝ) ^ r / c) * offspringTailProbability M hr hN x =
      ∫ y in offspringUpperOrthant x, inverseOffspringFactorialTilt N y
        ∂offspringSimplexMeasure M hr hN c := by
  classical
  rw [← integral_indicator (isOpen_offspringUpperOrthant x).measurableSet,
    integral_offspringSimplexMeasure_measurable M hr hN hc.le,
    offspringTailProbability, mul_sum]
  apply sum_congr rfl
  intro ω _
  by_cases hω : offspringSimplexPoint M hr hN ω ∈ offspringUpperOrthant x
  · rw [ite_eq_left hω, Set.indicator_of_mem hω, inverseOffspringFactorialTilt,
      factorialTilt_product_at_offspringSimplexPoint, offspringFactorialWeight]
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hp (i : Fin r) : 2 ≤ M.ν ω (Fin.castLE hr i) := by
      have h := (hx i).trans_lt (hω i)
      change 1 / (N : ℝ) < ((M.ν ω (Fin.castLE hr i) : ℕ) : ℝ) / (N : ℝ) at h
      have h' := (div_lt_div_iff_of_pos_right hNr).mp h
      have hn : 1 < M.ν ω (Fin.castLE hr i) := by exact_mod_cast h'
      omega
    have hprod : (∏ i, ((M.ν ω (Fin.castLE hr i)).descFactorial 2 : ℝ)) ≠ 0 := by
      apply prod_ne_zero_iff.mpr
      intro i _
      exact_mod_cast (Nat.descFactorial_pos.mpr (hp i)).ne'
    rw [inv_div, pow_mul, pow_two]
    field_simp
  · rw [ite_eq_right hω, Set.indicator_of_notMem hω, mul_zero, mul_zero]

private theorem tendsto_finiteMeasure_nullFrontier {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [HasOuterApproxClosed X] [Nonempty X] {l : Filter ℕ}
    {W : ℕ → FiniteMeasure X} {F : FiniteMeasure X}
    (hW : Tendsto W l (𝓝 F)) {A : Set X} (hA : (F : Measure X) (frontier A) = 0) :
    Tendsto (fun N => W N A) l (𝓝 (F A)) := by
  by_cases hF : F = 0
  · subst F
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun _ => (0 : ℝ≥0)) (h := fun N => (W N).mass)
    · exact tendsto_const_nhds
    · simpa using hW.mass
    · exact fun _ => zero_le
    · exact fun _ => FiniteMeasure.apply_le_mass _ _
  · have hnormalize := FiniteMeasure.tendsto_normalize_of_tendsto hW hF
    have hnull : (F.normalize : Measure X) (frontier A) = 0 := by
      rw [F.toMeasure_normalize_eq_of_nonzero hF, Measure.smul_apply, hA, smul_zero]
    have hprob := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hnormalize
      (by simpa using hnull)
    have h := hW.mass.mul hprob
    simpa only [← FiniteMeasure.self_eq_mass_mul_normalize] using h

private def withContinuousDensity {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (ρ : FiniteMeasure X) (f : X →ᵇ ℝ≥0) : FiniteMeasure X :=
  ⟨(ρ : Measure X).withDensity (fun x => f x : X → ℝ≥0∞),
    isFiniteMeasure_withDensity (f.lintegral_lt_top_of_nnreal (ρ : Measure X)).ne⟩

private theorem continuous_withContinuousDensity {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (f : X →ᵇ ℝ≥0) :
    Continuous (fun ρ : FiniteMeasure X => withContinuousDensity ρ f) := by
  rw [continuous_iff_continuousAt]
  intro ρ
  change Tendsto _ (𝓝 ρ) (𝓝 _)
  apply FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mpr
  intro g
  have h := FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp
    (show Tendsto id (𝓝 ρ) (𝓝 ρ) from tendsto_id) (f * g)
  change Tendsto (fun ν : FiniteMeasure X =>
    ∫⁻ x, (g x : ℝ≥0∞) ∂((ν : Measure X).withDensity fun x => (f x : ℝ≥0∞)))
    (𝓝 ρ)
    (𝓝 (∫⁻ x, (g x : ℝ≥0∞) ∂((ρ : Measure X).withDensity fun x => (f x : ℝ≥0∞))))
  simp_rw [lintegral_withDensity_eq_lintegral_mul _ f.measurable_coe_ennreal_comp
    g.measurable_coe_ennreal_comp, Pi.mul_apply]
  simpa only [id_eq, BoundedContinuousFunction.mul_apply, ENNReal.coe_mul] using h

private theorem tendsto_setIntegral_of_continuous_nonneg {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X] [Nonempty X]
    [CompactSpace X] {l : Filter ℕ} {W : ℕ → FiniteMeasure X} {F : FiniteMeasure X}
    (hW : Tendsto W l (𝓝 F)) {A : Set X} (hAm : MeasurableSet A)
    (hA : (F : Measure X) (frontier A) = 0) (f : X → ℝ) (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) :
    Tendsto (fun N => ∫ x in A, f x ∂(W N : Measure X)) l
      (𝓝 (∫ x in A, f x ∂(F : Measure X))) := by
  let g : X →ᵇ ℝ≥0 := BoundedContinuousFunction.mkOfCompact ⟨fun x => (f x).toNNReal,
    continuous_real_toNNReal.comp hf⟩
  let V : FiniteMeasure X → FiniteMeasure X := fun ρ => withContinuousDensity ρ g
  have hV : Tendsto (V ∘ W) l (𝓝 (V F)) :=
    (continuous_withContinuousDensity g).continuousAt.tendsto.comp hW
  have hz : ((V F : FiniteMeasure X) : Measure X) (frontier A) = 0 :=
    withDensity_absolutelyContinuous _ _ hA
  have h := NNReal.continuous_coe.continuousAt.tendsto.comp
    (tendsto_finiteMeasure_nullFrontier hV hz)
  have he (ρ : FiniteMeasure X) : ((V ρ) A : ℝ) = ∫ x in A, f x ∂(ρ : Measure X) := by
    change ((ρ : Measure X).withDensity (fun x => (g x : ℝ≥0∞))).real A = _
    have hone : (∫ _x in A, (1 : ℝ) ∂((ρ : Measure X).withDensity (fun x => g x))) =
        ((ρ : Measure X).withDensity (fun x => (g x : ℝ≥0∞))).real A := by
      rw [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ]
    rw [← hone]
    rw [setIntegral_withDensity_eq_setIntegral_smul g.continuous.measurable _ hAm]
    apply integral_congr_ae
    filter_upwards with x
    change ((f x).toNNReal : ℝ) * 1 = f x
    rw [mul_one, Real.coe_toNNReal _ (hf0 x)]
  change Tendsto (fun N => ((V (W N)) A : ℝ)) l (𝓝 (((V F) A) : ℝ)) at h
  simpa only [he] using h

theorem frontier_offspringUpperOrthant_subset {r : ℕ} (x : Fin r → ℝ) :
    frontier (offspringUpperOrthant x) ⊆ ⋃ i : Fin r, {y | simplexCoordinate i y = x i} := by
  intro y hy
  have hclosure (i : Fin r) : x i ≤ simplexCoordinate i y :=
    closure_minimal (fun z hz => (hz i).le)
      (isClosed_le continuous_const (simplexCoordinate i).continuous) hy.1
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  by_contra! h
  apply hy.2
  rw [(isOpen_offspringUpperOrthant x).interior_eq]
  exact fun i => lt_of_le_of_ne (hclosure i) (h i).symm

private def clippedInverseWeight {r : ℕ} (x : Fin r → ℝ) (t : ℝ)
    (y : FiniteCoalescentSimplex r) : ℝ :=
  (∏ i, max (x i) (simplexCoordinate i y) * (max (x i) (simplexCoordinate i y) - t))⁻¹

private theorem continuous_clippedInverseWeight {r : ℕ} (x : Fin r → ℝ) (t : ℝ)
    (hx : ∀ i, 0 < x i) (ht : ∀ i, t < x i) :
    Continuous (clippedInverseWeight x t) := by
  unfold clippedInverseWeight
  apply Continuous.inv₀
  · exact continuous_finsetProd _ fun i _ =>
      (continuous_const.max (simplexCoordinate i).continuous).mul
        ((continuous_const.max (simplexCoordinate i).continuous).sub continuous_const)
  · intro y
    apply (prod_pos fun i _ => ?_).ne'
    exact mul_pos ((hx i).trans_le (le_max_left _ _))
      (sub_pos.mpr ((ht i).trans_le (le_max_left _ _)))

private theorem clippedInverseWeight_nonneg {r : ℕ} (x : Fin r → ℝ) (t : ℝ)
    (hx : ∀ i, 0 < x i) (ht : ∀ i, t < x i) (y : FiniteCoalescentSimplex r) :
    0 ≤ clippedInverseWeight x t y := by
  apply inv_nonneg.mpr
  exact prod_nonneg fun i _ => mul_nonneg ((hx i).le.trans (le_max_left _ _))
    (sub_nonneg.mpr ((ht i).le.trans (le_max_left _ _)))

private theorem clippedInverseWeight_zero_on {r : ℕ} (x : Fin r → ℝ)
    {y : FiniteCoalescentSimplex r} (hy : y ∈ offspringUpperOrthant x) :
    clippedInverseWeight x 0 y = (∏ i, simplexCoordinate i y ^ 2)⁻¹ := by
  unfold clippedInverseWeight
  congr 1
  exact prod_congr rfl fun i _ => by rw [max_eq_right (hy i).le, sub_zero, pow_two]

private theorem clippedInverseWeight_N_on {r : ℕ} (x : Fin r → ℝ) (N : ℕ)
    {y : FiniteCoalescentSimplex r} (hy : y ∈ offspringUpperOrthant x) :
    clippedInverseWeight x (1 / (N : ℝ)) y = inverseOffspringFactorialTilt N y := by
  unfold clippedInverseWeight inverseOffspringFactorialTilt
  congr 1
  exact prod_congr rfl fun i _ => by rw [max_eq_right (hy i).le]

private theorem clippedInverseWeight_bounds {r : ℕ} (x : Fin r → ℝ) (t : ℝ) (ht0 : 0 ≤ t)
    (hx : ∀ i, 0 < x i) (ht : ∀ i, t < x i) (y : FiniteCoalescentSimplex r) :
    clippedInverseWeight x 0 y ≤ clippedInverseWeight x t y ∧
      clippedInverseWeight x t y ≤ (∏ i, (1 - t / x i))⁻¹ * clippedInverseWeight x 0 y := by
  let z (i : Fin r) := max (x i) (simplexCoordinate i y)
  let g (i : Fin r) := 1 - t / x i
  have hz (i : Fin r) : 0 < z i := (hx i).trans_le (le_max_left _ _)
  have hzt (i : Fin r) : 0 < z i - t := sub_pos.mpr ((ht i).trans_le (le_max_left _ _))
  have hg (i : Fin r) : 0 < g i := sub_pos.mpr ((div_lt_one (hx i)).mpr (ht i))
  have hA : 0 < ∏ i, z i * z i := prod_pos fun i _ => mul_pos (hz i) (hz i)
  have hB : 0 < ∏ i, z i * (z i - t) := prod_pos fun i _ => mul_pos (hz i) (hzt i)
  have hC : 0 < ∏ i, g i := prod_pos fun i _ => hg i
  constructor
  · change (∏ i, z i * (z i - 0))⁻¹ ≤ (∏ i, z i * (z i - t))⁻¹
    simp only [sub_zero]
    apply (inv_le_inv₀ hA hB).mpr
    exact prod_le_prod₀ (fun i _ => mul_nonneg (hz i).le (hzt i).le) fun i _ =>
      mul_le_mul_of_nonneg_left (sub_le_self _ ht0) (hz i).le
  · change (∏ i, z i * (z i - t))⁻¹ ≤ (∏ i, g i)⁻¹ * (∏ i, z i * (z i - 0))⁻¹
    simp only [sub_zero]
    rw [← mul_inv]
    apply (inv_le_inv₀ hB (mul_pos hC hA)).mpr
    rw [← prod_mul_distrib]
    apply prod_le_prod₀ (fun i _ => mul_nonneg (hg i).le (mul_nonneg (hz i).le (hz i).le))
    intro i _
    have h : t / z i ≤ t / x i := div_le_div_of_nonneg_left ht0 (hx i) (le_max_left _ _)
    have hg' : g i ≤ 1 - t / z i := sub_le_sub_left h 1
    calc
      _ ≤ (1 - t / z i) * (z i * z i) :=
        mul_le_mul_of_nonneg_right hg' (mul_nonneg (hz i).le (hz i).le)
      _ = z i * (z i - t) := by field_simp [(hz i).ne']

/-- Source: mohle_sagitov2001, eq. (22), p. 1552. -/
def offspringTailProbabilitySequence {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, CanningsModel N (Ω N)) {r : ℕ} (x : Fin r → ℝ) (N : ℕ) : ℝ :=
  if h : r ≤ N ∧ 0 < N then offspringTailProbability (M N) h.1 h.2 x else 0

/-- Source: mohle_sagitov2001, pp. 1557–1558. -/
theorem tendsto_scaled_offspringTailProbabilitySequence_of_weak_limit
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, CanningsModel N (Ω N)) {r : ℕ} (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N) (F : FiniteMeasure (FiniteCoalescentSimplex r))
    {l : Filter ℕ} (hl : l ≤ atTop)
    (hF : Tendsto (offspringSimplexMeasureSequence M r c) l (𝓝 F))
    (x : Fin r → ℝ) (hx : ∀ i, 0 < x i)
    (hnull : (F : Measure (FiniteCoalescentSimplex r))
      (frontier (offspringUpperOrthant x)) = 0) :
    Tendsto (fun N : ℕ => ((N : ℝ) ^ r / c N) * offspringTailProbabilitySequence M x N)
      l (𝓝 (∫ y in offspringUpperOrthant x, (∏ i, simplexCoordinate i y ^ 2)⁻¹
        ∂(F : Measure (FiniteCoalescentSimplex r)))) := by
  let _ : Nonempty (FiniteCoalescentSimplex r) := ⟨⟨fun _ => ⟨0, by norm_num⟩, by simp⟩⟩
  let W := offspringSimplexMeasureSequence M r c
  let A := offspringUpperOrthant x
  have hAm : MeasurableSet A := (isOpen_offspringUpperOrthant x).measurableSet
  have hA : (F : Measure (FiniteCoalescentSimplex r)) (frontier A) = 0 := hnull
  let I (N : ℕ) := ∫ y in A, clippedInverseWeight x 0 y
    ∂(W N : Measure (FiniteCoalescentSimplex r))
  let L := ∫ y in A, (∏ i, simplexCoordinate i y ^ 2)⁻¹
    ∂(F : Measure (FiniteCoalescentSimplex r))
  have hI : Tendsto I l (𝓝 L) := by
    have h := tendsto_setIntegral_of_continuous_nonneg
      hF hAm hA
      (clippedInverseWeight x 0) (continuous_clippedInverseWeight x 0 hx hx)
      (clippedInverseWeight_nonneg x 0 hx hx)
    have he : (∫ y in A, clippedInverseWeight x 0 y
        ∂(F : Measure (FiniteCoalescentSimplex r))) = L :=
      setIntegral_congr_fun hAm (fun _ hy => clippedInverseWeight_zero_on x hy)
    rw [he] at h
    exact h
  let C (N : ℕ) := (∏ i, (1 - (1 / (N : ℝ)) / x i))⁻¹
  have ht0 : Tendsto (fun N : ℕ => 1 / (N : ℝ)) l (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).mono_left hl
  have hC : Tendsto C l (𝓝 1) := by
    have hi (i : Fin r) : Tendsto (fun N : ℕ => 1 - (1 / (N : ℝ)) / x i) l (𝓝 1) := by
      simpa only [zero_div, sub_zero] using tendsto_const_nhds.sub (ht0.div_const (x i))
    have hp := tendsto_finsetProd (univ : Finset (Fin r)) (fun i _ => hi i)
    simp only [prod_const_one] at hp
    simpa only [inv_one] using hp.inv₀ one_ne_zero
  have hu : Tendsto (fun N => C N * I N) l (𝓝 L) := by
    simpa only [one_mul] using hC.mul hI
  have htn : ∀ᶠ N : ℕ in l, ∀ i, 1 / (N : ℝ) < x i :=
    eventually_all.mpr fun i => ht0.eventually_lt_const (hx i)
  have hb : ∀ᶠ N : ℕ in l,
      I N ≤ ((N : ℝ) ^ r / c N) * offspringTailProbabilitySequence M x N ∧
      ((N : ℝ) ^ r / c N) * offspringTailProbabilitySequence M x N ≤ C N * I N := by
    filter_upwards [(eventually_ge_atTop r).filter_mono hl, (eventually_gt_atTop 0).filter_mono hl,
      hc.filter_mono hl, htn] with N hr hN hcN htN
    let ρ := offspringSimplexMeasure (M N) hr hN (c N)
    have h := scaled_offspringTailProbability_eq_integral (M N) hr hN hcN x (fun i => (htN i).le)
    have he : (∫ y in A, clippedInverseWeight x (1 / (N : ℝ)) y ∂ρ) =
        (∫ y in A, inverseOffspringFactorialTilt N y ∂ρ) :=
      setIntegral_congr_fun hAm (fun _ hy => clippedInverseWeight_N_on x N hy)
    have hI' : I N = ∫ y in A, clippedInverseWeight x 0 y ∂ρ := by
      have hw : W N = ⟨ρ, inferInstance⟩ := by
        unfold W offspringSimplexMeasureSequence
        exact dite_eq_left (show r ≤ N ∧ 0 < N from ⟨hr, hN⟩)
      unfold I
      rw [hw]
      rfl
    simp only [offspringTailProbabilitySequence, dite_eq_left (And.intro hr hN)]
    change _ ≤ _ ∧ _ ≤ _
    rw [h, ← he, hI', ← integral_const_mul]
    have h0 : IntegrableOn (clippedInverseWeight x 0) A ρ :=
      ((BoundedContinuousFunction.mkOfCompact
        ⟨_, continuous_clippedInverseWeight x 0 hx hx⟩).integrable _).integrableOn
    have hNintegrable : IntegrableOn (clippedInverseWeight x (1 / (N : ℝ))) A ρ :=
      ((BoundedContinuousFunction.mkOfCompact
        ⟨_, continuous_clippedInverseWeight x _ hx htN⟩).integrable _).integrableOn
    constructor
    · exact setIntegral_mono_on h0 hNintegrable hAm fun y _ =>
        (clippedInverseWeight_bounds x (1 / (N : ℝ)) (by positivity) hx htN y).1
    · exact setIntegral_mono_on hNintegrable (h0.const_mul _) hAm fun y _ =>
        (clippedInverseWeight_bounds x (1 / (N : ℝ)) (by positivity) hx htN y).2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hI hu
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

/-- Source: mohle_sagitov2001, pp. 1557–1558. -/
theorem tendsto_scaled_offspringTailProbabilitySequence_of_representation
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, CanningsModel N (Ω N)) {r : ℕ} (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N) (F : FiniteMeasure (FiniteCoalescentSimplex r))
    (hF : CentralMomentRepresentation M r c F)
    (x : Fin r → ℝ) (hx : ∀ i, 0 < x i)
    (hnull : (F : Measure (FiniteCoalescentSimplex r))
      (frontier (offspringUpperOrthant x)) = 0) :
    Tendsto (fun N : ℕ => ((N : ℝ) ^ r / c N) * offspringTailProbabilitySequence M x N)
      atTop (𝓝 (∫ y in offspringUpperOrthant x, (∏ i, simplexCoordinate i y ^ 2)⁻¹
        ∂(F : Measure (FiniteCoalescentSimplex r)))) :=
  tendsto_scaled_offspringTailProbabilitySequence_of_weak_limit M c hc F le_rfl
    (tendsto_offspringSimplexMeasureSequence_of_representation M r c hc F hF) x hx hnull

/-- Source: mohle_sagitov2001, eq. (22), p. 1552. -/
theorem tendsto_scaled_offspringTailProbabilitySequence_of_coordinate_null
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, CanningsModel N (Ω N)) {r : ℕ} (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N) (F : FiniteMeasure (FiniteCoalescentSimplex r))
    (hF : CentralMomentRepresentation M r c F)
    (x : Fin r → ℝ) (hx : ∀ i, 0 < x i)
    (hnull : ∀ i, (F : Measure (FiniteCoalescentSimplex r))
      {y | simplexCoordinate i y = x i} = 0) :
    Tendsto (fun N : ℕ => ((N : ℝ) ^ r / c N) * offspringTailProbabilitySequence M x N)
      atTop (𝓝 (∫ y in offspringUpperOrthant x, (∏ i, simplexCoordinate i y ^ 2)⁻¹
        ∂(F : Measure (FiniteCoalescentSimplex r)))) :=
  tendsto_scaled_offspringTailProbabilitySequence_of_representation M c hc F hF x hx
    (measure_mono_null (frontier_offspringUpperOrthant_subset x) (measure_iUnion_null hnull))

end

end Rhone.Coalescent.MohleSagitov
