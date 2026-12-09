/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.RareMutationStationary
public import Rhone.Coalescent.TwoLocus.NonfavoredFixationScale

/-! # Nonfavored stationary balance when selected-locus mutation vanishes -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory MvPolynomial Diffusion Set Filter Topology Finset
open scoped BoundedContinuousFunction

variable {KA KB : ℕ} {θA θB ρ σ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
variable {i₀ : Fin KA} {ν : Measure (gameteSimplex KA KB)}

local notation "G" => Fin KA × Fin KB
local notation "S" => gameteSimplex KA KB
local notation "Poly" => MvPolynomial G ℝ
local notation "fav" => margA (KB := KB) i₀

private theorem mutationA_mask (x : S) (i : Fin KA) :
    (∑ g : G, (πA g.1 * eval x.val (margB g.2) - x.val g) *
      (if g.1 = i then (1 : ℝ) else 0)) = πA i - eval x.val (margA i) := by
  classical
  simp only [mul_ite, mul_one, mul_zero, Fintype.sum_prod_type]
  rw [sum_eq_single i]
  · simp only [eq_self, ite_true, sum_sub_distrib, ← mul_sum]
    rw [sum_eval_margB x.property.2, mul_one]
    simp only [margA, map_sum, eval_X]
  · intro j _ hj
    simp [hj]
  · simp

theorem eval_twoLocusMutationA_margA_mul_polynomial (a : Fin KA) (p : Polynomial ℝ) (x : S) :
    let y := eval x.val fav
    let z := eval x.val (margA (KB := KB) a)
    eval_twoLocusMutationA πA (margA a * p.eval₂ C fav) x.val =
      (πA a - z) * p.eval y + z * (πA i₀ - y) * p.derivative.eval y := by
  classical
  intro y z
  let e (f : Polynomial ℝ) : Poly := f.eval₂ C fav
  let E (g : G) : ℝ := if g.1 = i₀ then 1 else 0
  let V (g : G) : ℝ := if g.1 = a then 1 else 0
  let M (g : G) := πA g.1 * eval x.val (margB g.2) - x.val g
  have he (f : Polynomial ℝ) : eval x.val (e f) = f.eval y := by
    induction f using Polynomial.induction_on with
    | C c => simp [e]
    | add f g hf hg => simp [e, Polynomial.eval₂_add, hf, hg]
    | monomial n c ih => simp [e, y]
  have hq (g : G) : pderiv g fav = C (E g) := by
    rw [pderiv_margA]
    by_cases hg : g.1 = i₀ <;> simp [E, hg]
  have hz (g : G) : pderiv g (margA a) = C (V g) := by
    rw [pderiv_margA]
    by_cases hg : g.1 = a <;> simp [V, hg]
  have hchain (g : G) : pderiv g (e p) = e p.derivative * C (E g) := by
    rw [← hq]
    simpa only [e, Polynomial.aeval_def, smul_eq_mul, algebraMap_eq] using
      (pderiv g).map_aeval p fav
  have hD (g : G) :
      eval x.val (pderiv g (margA a * e p)) =
        V g * p.eval y + z * (p.derivative.eval y * E g) := by
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hz, hchain, eval_C, he]
    change z * (p.derivative.eval y * E g) + p.eval y * V g = _
    ring
  change (∑ g, M g * eval x.val (pderiv g (margA a * e p))) = _
  simp only [hD, mul_add, sum_add_distrib]
  have h₁ : (∑ g, M g * (V g * p.eval y)) = (πA a - z) * p.eval y := by
    rw [← mutationA_mask x a, sum_mul]
    exact sum_congr rfl fun g _ => by ring
  have h₂ : (∑ g, M g * (z * (p.derivative.eval y * E g))) =
      z * (πA i₀ - y) * p.derivative.eval y := by
    rw [← mutationA_mask x i₀, mul_sum, sum_mul]
    exact sum_congr rfl fun g _ => by ring
  rw [h₁, h₂]

noncomputable def twoLocusNonfavoredMutationObservable (πA : Fin KA → ℝ) (σ : ℝ)
    (i a : Fin KA) (x : S) : ℝ :=
  let y := eval x.val (margA i)
  let z := eval x.val (margA a)
  (πA a - z) * twoLocusNonfavoredScaleFactor σ y +
    z * (πA i - y) * deriv (twoLocusNonfavoredScaleFactor σ) y

theorem continuous_twoLocusNonfavoredMutationObservable (πA : Fin KA → ℝ) (σ : ℝ)
    (i a : Fin KA) : Continuous (twoLocusNonfavoredMutationObservable (KB := KB) πA σ i a) := by
  let y (x : S) := eval x.val (margA i)
  let z (x : S) := eval x.val (margA a)
  have hy : Continuous y := (MvPolynomial.continuous_eval _).comp continuous_subtype_val
  have hz : Continuous z := (MvPolynomial.continuous_eval _).comp continuous_subtype_val
  have hh := contDiff_twoLocusNonfavoredScaleFactor σ
  exact ((continuous_const.sub hz).mul (hh.continuous.comp hy)).add
    ((hz.mul (continuous_const.sub hy)).mul ((hh.continuous_deriv (by norm_num)).comp hy))

private theorem nonfavored_ode_on_unit (σ t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    let f := twoLocusNonfavoredScaleFactor σ
    (1 - t) * deriv (deriv f) t + (σ * (1 - t) - 2) * deriv f t - σ * f t = 0 := by
  intro f
  let J (t : ℝ) := (1 - t) * deriv (deriv f) t + (σ * (1 - t) - 2) * deriv f t - σ * f t
  have hh := contDiff_twoLocusNonfavoredScaleFactor σ
  have hJ : Continuous J :=
    (((continuous_const.sub continuous_id).mul (continuous_deriv_deriv_of_contDiff_two hh)).add
      (((continuous_const.mul (continuous_const.sub continuous_id)).sub continuous_const).mul
        (hh.continuous_deriv (by norm_num)))).sub (continuous_const.mul hh.continuous)
  have hsubset : Ioo (0 : ℝ) 1 ⊆ {t | J t = 0} :=
    fun t ht => twoLocusNonfavoredScaleFactor_ode σ t ht
  have h := closure_minimal hsubset (isClosed_eq hJ continuous_const)
  rw [closure_Ioo zero_ne_one] at h
  exact h ht

theorem IsStationaryLaw.integral_nonfavored_mutation_scale_eq_zero
    (hν : IsStationaryLaw θA θB ρ πA πB i₀ σ ν)
    (hθA : θA ≠ 0) (hπB : ∑ j, πB j = 1) {a : Fin KA} (ha : a ≠ i₀) :
    (∫ x, twoLocusNonfavoredMutationObservable πA σ i₀ a x ∂ν) = 0 := by
  let : IsProbabilityMeasure ν := hν.1
  let y (x : S) := eval x.val fav
  let z (x : S) := eval x.val (margA a)
  let f := twoLocusNonfavoredScaleFactor σ
  let c₀ (x : S) := -(z x * y x * σ) + θA * (πA a - z x)
  let c₁ (x : S) := z x * y x * (σ * (1 - y x) - 2) + θA * (z x * (πA i₀ - y x))
  let c₂ (x : S) := z x * y x * (1 - y x)
  let F (x : S) := θA * twoLocusNonfavoredMutationObservable πA σ i₀ a x
  have hy : Continuous y := (MvPolynomial.continuous_eval _).comp continuous_subtype_val
  have hz : Continuous z := (MvPolynomial.continuous_eval _).comp continuous_subtype_val
  have hc₀ : Continuous c₀ := ((hz.mul hy).mul continuous_const).neg.add
    (continuous_const.mul (continuous_const.sub hz))
  have hc₁ : Continuous c₁ := ((hz.mul hy).mul
    ((continuous_const.mul (continuous_const.sub hy)).sub continuous_const)).add
    (continuous_const.mul (hz.mul (continuous_const.sub hy)))
  have hc₂ : Continuous c₂ := (hz.mul hy).mul (continuous_const.sub hy)
  obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn hc₀.continuousOn
  obtain ⟨B₁, hB₁⟩ := isCompact_univ.exists_bound_of_continuousOn hc₁.continuousOn
  obtain ⟨B₂, hB₂⟩ := isCompact_univ.exists_bound_of_continuousOn hc₂.continuousOn
  have hF : Integrable F ν := (continuous_const.mul
    (continuous_twoLocusNonfavoredMutationObservable πA σ i₀ a)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hzero : (∫ x, F x ∂ν) = 0 := by
    apply abs_eq_zero.mp
    apply le_antisymm _ (abs_nonneg _)
    apply le_of_forall_pos_le_add
    intro tol htol
    rw [zero_add]
    let C₀ := |B₀| + |B₁| + |B₂| + 1
    have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
    let ε := tol / C₀
    obtain ⟨p, hp⟩ := exists_polynomial_approx_contDiff_two_on_unit
      (contDiff_twoLocusNonfavoredScaleFactor σ) (div_pos htol hC₀)
    let Q := margA a * p.eval₂ C fav
    let LQ (x : S) := eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ Q)
    have hG : Integrable LQ ν := ((MvPolynomial.continuous_eval _).comp
      continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hI : (∫ x, LQ x ∂ν) = 0 := hν.2 Q
    have hPoint (x : S) : |F x - LQ x| ≤ tol := by
      have hEq : LQ x = c₀ x * p.eval (y x) + c₁ x * p.derivative.eval (y x) +
          c₂ x * p.derivative.derivative.eval (y x) := by
        dsimp only [LQ, Q]
        rw [eval_twoLocusGenerator_add_locusA_mutation,
          eval_twoLocusGenerator_nonfavored_weight_polynomial hπB ha,
          eval_twoLocusMutationA_margA_mul_polynomial]
        change z x * y x * _ + θA * _ = _
        dsimp only [c₀, c₁, c₂]
        ring
      have hyx := eval_margA_mem_unitInterval x i₀
      have hEq' : F x = c₀ x * f (y x) + c₁ x * deriv f (y x) +
          c₂ x * deriv (deriv f) (y x) := by
        have hode := nonfavored_ode_on_unit σ (y x) hyx
        change (1 - y x) * deriv (deriv f) (y x) +
          (σ * (1 - y x) - 2) * deriv f (y x) - σ * f (y x) = 0 at hode
        change θA * ((πA a - z x) * f (y x) + z x * (πA i₀ - y x) * deriv f (y x)) = _
        dsimp only [c₀, c₁, c₂]
        linear_combination -z x * y x * hode
      let d₀ := f (y x) - p.eval (y x)
      let d₁ := deriv f (y x) - p.derivative.eval (y x)
      let d₂ := deriv (deriv f) (y x) - p.derivative.derivative.eval (y x)
      have ⟨hp₀, hp₁, hp₂⟩ := hp _ hyx
      have hd₀ : |d₀| ≤ ε := by simpa only [d₀, f, abs_sub_comm, Real.norm_eq_abs] using hp₀
      have hd₁ : |d₁| ≤ ε := by simpa only [d₁, f, abs_sub_comm, Real.norm_eq_abs] using hp₁
      have hd₂ : |d₂| ≤ ε := by simpa only [d₂, f, abs_sub_comm, Real.norm_eq_abs] using hp₂
      have hB (c : S → ℝ) (B : ℝ) (hc : ∀ z ∈ (univ : Set S), ‖c z‖ ≤ B) :
          |c x| ≤ |B| := (by simpa only [Real.norm_eq_abs] using hc x (mem_univ x) :
            |c x| ≤ B).trans (le_abs_self B)
      have hsum : F x - LQ x = c₀ x * d₀ + c₁ x * d₁ + c₂ x * d₂ := by
        rw [hEq, hEq']
        dsimp only [d₀, d₁, d₂]
        ring
      rw [hsum]
      calc
        _ ≤ |c₀ x * d₀ + c₁ x * d₁| + |c₂ x * d₂| := abs_add_le _ _
        _ ≤ |c₀ x * d₀| + |c₁ x * d₁| + |c₂ x * d₂| :=
          add_le_add_left (abs_add_le _ _) _
        _ ≤ |B₀| * ε + |B₁| * ε + |B₂| * ε := by
          simp only [abs_mul]
          exact add_le_add (add_le_add
            (mul_le_mul (hB _ _ hB₀) hd₀ (abs_nonneg _) (abs_nonneg _))
            (mul_le_mul (hB _ _ hB₁) hd₁ (abs_nonneg _) (abs_nonneg _)))
            (mul_le_mul (hB _ _ hB₂) hd₂ (abs_nonneg _) (abs_nonneg _))
        _ ≤ tol := by
          have hε : 0 ≤ ε := (div_pos htol hC₀).le
          have hh : C₀ * ε = tol := by rw [mul_comm]; exact div_mul_cancel₀ _ hC₀.ne'
          nlinarith only [hε, hh, show C₀ = |B₀| + |B₁| + |B₂| + 1 from rfl]
    rw [← sub_zero (∫ x, F x ∂ν), ← hI, ← integral_sub hF hG, ← Real.norm_eq_abs]
    simpa only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := ν) (C := tol)
        (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hPoint x))
  unfold F at hzero
  rw [integral_const_mul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left hθA

theorem integral_nonfavored_mutation_scale_eq_zero_of_tendsto
    {ι : Type*} {l : Filter ι} [l.NeBot] {θ : ι → ℝ}
    {μ : ι → ProbabilityMeasure S} {ν : ProbabilityMeasure S}
    (hμ : Tendsto μ l (𝓝 ν))
    (hstat : ∀ᶠ i in l, IsStationaryLaw (θ i) θB ρ πA πB i₀ σ (μ i).toMeasure)
    (hθne : ∀ᶠ i in l, θ i ≠ 0) (hπB : ∑ j, πB j = 1) {a : Fin KA} (ha : a ≠ i₀) :
    (∫ x, twoLocusNonfavoredMutationObservable πA σ i₀ a x ∂ν.toMeasure) = 0 := by
  let F : S →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨_, continuous_twoLocusNonfavoredMutationObservable πA σ i₀ a⟩
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ F
  have heq : (fun i => ∫ x, F x ∂(μ i).toMeasure) =ᶠ[l] fun _ => 0 := by
    filter_upwards [hstat, hθne] with i hi hne
    exact IsStationaryLaw.integral_nonfavored_mutation_scale_eq_zero hi hne hπB ha
  exact tendsto_nhds_unique ((tendsto_congr' heq).1 h) tendsto_const_nhds

private theorem deriv_kimura_fixation_scale (σ y : ℝ) :
    deriv (kimuraFixationFn (σ / 2)) y =
      deriv (kimuraFixationFn (σ / 2)) 0 * Real.exp (-σ * y) := by
  by_cases hs : σ / 2 = 0
  · have hσ : σ = 0 := by linarith
    simp [hσ, kimuraFixationFn_zero_left]
  rw [kimuraFixationFn_of_ne hs]
  let s := σ / 2
  have hd (z : ℝ) : HasDerivAt (kimuraFixation s)
      (2 * s * Real.exp (-(2 * s * z)) / (1 - Real.exp (-(2 * s)))) z := by
    unfold kimuraFixation
    have hl : HasDerivAt (fun y : ℝ => -(2 * s * y)) (-(2 * s)) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 * s)).fun_neg
    convert ((hl.exp).const_sub 1).div_const (1 - Real.exp (-(2 * s))) using 1
    ring
  rw [(hd y).deriv, (hd 0).deriv]
  have he : -(2 * s * y) = -σ * y := by dsimp only [s]; ring
  rw [he, mul_zero, neg_zero, Real.exp_zero]
  ring

private theorem nonfavored_scale_endpoints (σ : ℝ) :
    let f := twoLocusNonfavoredScaleFactor σ
    let k := deriv (kimuraFixationFn (σ / 2)) 0
    f 0 = 1 ∧ deriv f 0 = 1 - k ∧ f 1 = k * Real.exp (-σ) ∧ 0 < k := by
  intro f k
  have hf₀ : f 0 = 1 := by
    simpa only [sub_zero, one_mul, kimuraFixationFn_zero] using
      one_sub_mul_twoLocusNonfavoredScaleFactor σ 0
  refine ⟨hf₀, ?_, ?_, ?_⟩
  · let u := kimuraFixationFn (σ / 2)
    have h : (fun y => (1 - y) * f y) = fun y => 1 - u y :=
      funext (one_sub_mul_twoLocusNonfavoredScaleFactor σ)
    have hdF : HasDerivAt f (deriv f 0) 0 :=
      ((contDiff_twoLocusNonfavoredScaleFactor σ).differentiable (by norm_num) 0).hasDerivAt
    have hdU : HasDerivAt u k 0 :=
      ((kimuraFixationFn_geometry (σ / 2)).1.differentiable (by norm_num) 0).hasDerivAt
    have hd₀ : HasDerivAt (fun y : ℝ => 1 - y) (-1) 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)
      change HasDerivAt (fun y : ℝ => 1 - y) (0 - 1) 0 at h1
      simpa only [zero_sub] using h1
    have hh := (hd₀.mul hdF).deriv
    have hh' := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hdU).deriv
    change deriv (fun y => (1 - y) * f y) 0 = -1 * f 0 + (1 - 0) * deriv f 0 at hh
    change deriv (fun y => 1 - u y) 0 = 0 - k at hh'
    rw [h, hh', hf₀, sub_zero, one_mul] at hh
    linarith only [hh]
  · have h := twoLocusNonfavoredScaleFactor_one σ
    rw [deriv_kimura_fixation_scale, mul_one] at h
    exact h
  · obtain ⟨m, _, hm, _, h⟩ := (kimuraFixationFn_geometry (σ / 2)).2
    exact hm.trans_le (h 0 (by norm_num)).1

theorem marginalA_value_on_fixedAFace
    (x : S) {a : Fin KA} (hx : x ∈ twoLocusFixedAFace a) (i : Fin KA) :
    eval x.val (margA (KB := KB) i) = if i = a then 1 else 0 := by
  have hZero (j : Fin KA) (hj : j ≠ a) : eval x.val (margA (KB := KB) j) = 0 := by
    simp [margA, show ∀ k, x.val (j, k) = 0 from hx j hj]
  by_cases hi : i = a
  · subst i
    have hSum := sum_eval_margA x.property.2
    rw [sum_eq_single a (fun j _ hj => hZero j hj)
      (fun h => (h (mem_univ a)).elim)] at hSum
    simpa only [eq_self, ite_true] using hSum
  · simp only [hZero i hi, hi, ite_false]

private theorem nonfavored_face_mass_of_mutation_balance
    (hν : IsStationaryLaw 0 θB ρ πA πB i₀ σ ν) (hπB : ∑ j, πB j = 1)
    (hπ : πA i₀ ∈ Icc (0 : ℝ) 1) {a : Fin KA} (ha : a ≠ i₀)
    (hFav : ν.real (twoLocusFixedAFace i₀) =
      πA i₀ * Real.exp σ / (1 - πA i₀ + πA i₀ * Real.exp σ))
    (h : (∫ x, twoLocusNonfavoredMutationObservable πA σ i₀ a x ∂ν) = 0) :
    ν.real (twoLocusFixedAFace a) = πA a / (1 - πA i₀ + πA i₀ * Real.exp σ) := by
  let : IsProbabilityMeasure ν := hν.1
  let f := twoLocusNonfavoredScaleFactor σ
  let k := deriv (kimuraFixationFn (σ / 2)) 0
  let p := πA i₀
  let E := twoLocusFixedAFace (KB := KB) i₀
  let D := twoLocusFixedAFace (KB := KB) a
  let cE := πA a * (k * Real.exp (-σ) - 1)
  let C₀ := 1 - p + p * k
  let C₁ := 1 - p + p * Real.exp σ
  obtain ⟨hf₀, hf₁, hf₂, hk⟩ := nonfavored_scale_endpoints σ
  have hE : MeasurableSet E := (isClosed_twoLocusFixedAFace i₀).measurableSet
  have hD : MeasurableSet D := (isClosed_twoLocusFixedAFace a).measurableSet
  have he : twoLocusNonfavoredMutationObservable πA σ i₀ a
      =ᵐ[ν] fun x => πA a + (E.indicator (fun _ => cE) x + D.indicator (fun _ => -C₀) x) := by
    filter_upwards [stationaryLaw_fixedAFace_ae_of_zero_mutation hν hπB] with x hx
    obtain ⟨b, hb⟩ := hx
    simp only [twoLocusNonfavoredMutationObservable, marginalA_value_on_fixedAFace x hb]
    by_cases hI : i₀ = b
    · subst b
      have hNot : x ∉ D := fun hx =>
        (Set.disjoint_left.1 (disjoint_twoLocusFixedAFace ha)) hx hb
      simp only [eq_self, ite_true, ha, ite_false, indicator_of_mem (show x ∈ E from hb),
        indicator_of_notMem hNot, add_zero, sub_zero, zero_mul, hf₂]
      dsimp only [cE, k]
      ring
    · have hNotE : x ∉ E := fun hx =>
        (Set.disjoint_left.1 (disjoint_twoLocusFixedAFace hI)) hx hb
      by_cases hA : a = b
      · subst b
        simp only [hI, ite_false, eq_self, ite_true, indicator_of_notMem hNotE,
          indicator_of_mem (show x ∈ D from hb), zero_add, sub_zero, one_mul, hf₀, hf₁]
        dsimp only [C₀, k, p]
        ring
      · have hNotD : x ∉ D := fun hx =>
          (Set.disjoint_left.1 (disjoint_twoLocusFixedAFace hA)) hx hb
        simp only [hI, hA, ite_false, indicator_of_notMem hNotE, indicator_of_notMem hNotD,
          add_zero, sub_zero, zero_mul, hf₀, mul_one]
  have hb := (integral_congr_ae he).symm.trans h
  have hEi : Integrable (E.indicator (fun _ => cE)) ν := (integrable_const _).indicator hE
  have hDi : Integrable (D.indicator (fun _ => -C₀)) ν := (integrable_const _).indicator hD
  have hED : Integrable (fun x => E.indicator (fun _ => cE) x +
      D.indicator (fun _ => -C₀) x) ν := hEi.add hDi
  rw [integral_add (integrable_const _) hED, integral_add hEi hDi,
    integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
    integral_indicator_const _ hE, integral_indicator_const _ hD, smul_eq_mul, smul_eq_mul] at hb
  change πA a + (ν.real E * cE + ν.real D * -C₀) = 0 at hb
  have hpos (x : ℝ) (hx : 0 < x) : 0 < 1 - p + p * x := by
    by_cases hp : p = 0
    · simp [hp]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hπ.2)
        (mul_pos (lt_of_le_of_ne hπ.1 (Ne.symm hp)) hx)
  have hC₀ : 0 < C₀ := hpos k hk
  have hC₁ : 0 < C₁ := hpos (Real.exp σ) (Real.exp_pos σ)
  have hw := (eq_div_iff hC₁.ne').1 hFav
  change ν.real E * C₁ = p * Real.exp σ at hw
  have hh : Real.exp σ * Real.exp (-σ) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hbalance : C₁ * (πA a + ν.real E * cE) = πA a * C₀ := by
    calc
      _ = C₁ * πA a + (ν.real E * C₁) * cE := by ring
      _ = πA a * (C₁ + p * k * (Real.exp σ * Real.exp (-σ)) - p * Real.exp σ) := by
        rw [hw]
        dsimp only [cE]
        ring
      _ = _ := by rw [hh]; dsimp only [C₁, C₀]; ring
  change ν.real D = πA a / C₁
  apply (eq_div_iff hC₁.ne').2
  have hz : (ν.real D * C₁ - πA a) * C₀ = 0 := by
    linear_combination hbalance - C₁ * hb
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hC₀.ne')

theorem nonfavored_fixedAFace_weight_of_rare_locusA_mutation
    {ι : Type*} {l : Filter ι} [l.NeBot] {θ : ι → ℝ}
    {μ : ι → ProbabilityMeasure S} {ν : ProbabilityMeasure S}
    (hθ : Tendsto θ l (𝓝 0)) (hμ : Tendsto μ l (𝓝 ν))
    (hstat : ∀ᶠ i in l, IsStationaryLaw (θ i) θB ρ πA πB i₀ σ (μ i).toMeasure)
    (hθne : ∀ᶠ i in l, θ i ≠ 0)
    (hπ : πA i₀ ∈ Icc (0 : ℝ) 1) (hπB : ∑ j, πB j = 1)
    {a : Fin KA} (ha : a ≠ i₀) :
    ν.toMeasure.real (twoLocusFixedAFace a) =
      πA a / (1 - πA i₀ + πA i₀ * Real.exp σ) :=
  nonfavored_face_mass_of_mutation_balance (isStationaryLaw_zero_locusA_of_tendsto hθ hμ hstat)
    hπB hπ ha (favored_fixedAFace_weight_of_rare_locusA_mutation hθ hμ hstat hθne hπ hπB)
    (integral_nonfavored_mutation_scale_eq_zero_of_tendsto hμ hstat hθne hπB ha)

end Rhone.Coalescent
