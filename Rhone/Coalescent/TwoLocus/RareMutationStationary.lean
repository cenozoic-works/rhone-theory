/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.ZeroMutationFixation
public import Rhone.Diffusion.TwoLocus.FixationSelectionGenerator
public import Rhone.Diffusion.WrightFisher.EntropyProduction

/-! # Stationary balance as mutation at the selected locus vanishes -/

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

noncomputable def eval_twoLocusMutationA (πA : Fin KA → ℝ) (p : Poly) (x : G → ℝ) : ℝ :=
  ∑ g, (πA g.1 * eval x (margB g.2) - x g) * eval x (pderiv g p)

private theorem continuous_eval_twoLocusMutationA (p : Poly) :
    Continuous (eval_twoLocusMutationA πA p) :=
  continuous_finsetSum _ (fun _ _ =>
    ((continuous_const.mul (MvPolynomial.continuous_eval _)).sub (continuous_apply _)).mul
      (MvPolynomial.continuous_eval _))

theorem eval_twoLocusGenerator_add_locusA_mutation (p : Poly) (x : G → ℝ) :
    eval x (twoLocusGenerator θA θB ρ πA πB i₀ σ p) =
      eval x (twoLocusGenerator 0 θB ρ πA πB i₀ σ p) +
        θA * eval_twoLocusMutationA πA p x := by
  simp only [twoLocusGenerator, neutralGenerator, neutralDrift, eval_twoLocusMutationA, map_add,
    map_sum, map_mul, map_sub, eval_C, eval_X, zero_mul, zero_add, add_mul, sum_add_distrib,
    mul_assoc,
    ← mul_sum]
  ring

private theorem eval_favored_marginal_generator
    (hπB : ∑ j, πB j = 1) (x : S) :
    eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ fav) =
      θA * (πA i₀ - eval x.val fav) + σ * (eval x.val fav * (1 - eval x.val fav)) := by
  rw [eval_twoLocusGenerator_margA_eq_sum]
  simp only [twoLocusDrift, map_add, sum_add_distrib]
  rw [sum_eval_neutralDrift_row θA θB ρ πA hπB x.property.2 i₀]
  simp only [ite_true, map_mul, map_sub, eval_C, eval_X, margA, map_sum, ← mul_sum, ← sum_mul]

private noncomputable def favored_exp_primitive (σ y : ℝ) : ℝ :=
  if σ = 0 then y else -(Real.exp (-σ * y)) / σ

private theorem contDiff_favored_exp_primitive (σ : ℝ) :
    ContDiff ℝ 2 (favored_exp_primitive σ) := by
  by_cases hs : σ = 0
  · rw [show favored_exp_primitive σ = id by
      funext y
      simp [favored_exp_primitive, hs]]
    exact contDiff_id
  · rw [show favored_exp_primitive σ = (fun y => -(Real.exp (-σ * y)) / σ) by
      funext y
      simp [favored_exp_primitive, hs]]
    exact ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).neg).div_const σ

private theorem deriv_favored_exp_primitive (σ y : ℝ) :
    deriv (favored_exp_primitive σ) y = Real.exp (-σ * y) := by
  by_cases hs : σ = 0
  · subst σ
    rw [show favored_exp_primitive 0 = id by
      funext y
      simp [favored_exp_primitive]]
    simp
  · have h := ((((hasDerivAt_id y).const_mul (-σ)).exp).neg.div_const σ).deriv
    change deriv (fun y => -(Real.exp (-σ * y)) / σ) y =
      -(Real.exp (-σ * y) * (-σ * 1)) / σ at h
    rw [show favored_exp_primitive σ = (fun y => -(Real.exp (-σ * y)) / σ) by
      funext y
      simp only [favored_exp_primitive, hs, ite_false], h]
    field_simp

private theorem second_deriv_favored_exp_primitive (σ y : ℝ) :
    deriv (deriv (favored_exp_primitive σ)) y = -σ * Real.exp (-σ * y) := by
  rw [show deriv (favored_exp_primitive σ) = _ from funext (deriv_favored_exp_primitive σ)]
  simpa only [id, one_mul, mul_comm (-σ)] using (((hasDerivAt_id y).const_mul (-σ)).exp).deriv

theorem IsStationaryLaw.integral_favored_mutation_exponential_eq_zero
    (hν : IsStationaryLaw θA θB ρ πA πB i₀ σ ν)
    (hθA : θA ≠ 0) (hπB : ∑ j, πB j = 1) :
    (∫ x : S, (πA i₀ - eval x.val fav) * Real.exp (-σ * eval x.val fav) ∂ν) = 0 := by
  let : IsProbabilityMeasure ν := hν.1
  let y (x : S) := eval x.val fav
  let a (x : S) := y x * (1 - y x)
  let d (x : S) := θA * (πA i₀ - y x) + σ * a x
  let E (x : S) := Real.exp (-σ * y x)
  let F (x : S) := θA * ((πA i₀ - y x) * E x)
  have hyC : Continuous y := (MvPolynomial.continuous_eval _).comp continuous_subtype_val
  have hFC : Continuous F := by
    exact continuous_const.mul ((continuous_const.sub hyC).mul
      (Real.continuous_exp.comp (continuous_const.mul hyC)))
  have hFInt : Integrable F ν := hFC.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hzero : (∫ x, F x ∂ν) = 0 := by
    apply abs_eq_zero.mp
    apply le_antisymm _ (abs_nonneg _)
    apply le_of_forall_pos_le_add
    intro tol htol
    rw [zero_add]
    let C₀ := 1 + |θA| * (|πA i₀| + 1) + |σ|
    have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
    let ε := tol / C₀
    obtain ⟨p, hp⟩ := exists_polynomial_approx_contDiff_two_on_unit
      (contDiff_favored_exp_primitive σ) (div_pos htol hC₀)
    let gen : Poly := twoLocusGenerator θA θB ρ πA πB i₀ σ (p.eval₂ C fav)
    let G₀ (x : S) := eval x.val gen
    have hGC : Continuous G₀ := (MvPolynomial.continuous_eval _).comp continuous_subtype_val
    have hGInt : Integrable G₀ ν := hGC.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hI : (∫ x, G₀ x ∂ν) = 0 := hν.2 _
    have hPoint (x : S) : |F x - G₀ x| ≤ tol := by
      have hy := eval_margA_mem_unitInterval x i₀
      have hGen : G₀ x = p.derivative.eval (y x) * d x +
          p.derivative.derivative.eval (y x) * a x := by
        dsimp only [G₀, gen]
        rw [eval_twoLocusGenerator_margAPolynomial, eval_favored_marginal_generator hπB]
      have hFa : F x = E x * d x + ((-σ) * E x) * a x := by
        dsimp only [F, d]
        ring
      have ha : |a x| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg hy.1 (sub_nonneg.mpr hy.2))]
        exact (mul_le_mul hy.2 (sub_le_self 1 hy.1) (sub_nonneg.mpr hy.2) zero_le_one).trans_eq
          (one_mul _)
      have hπ : |πA i₀ - y x| ≤ |πA i₀| + 1 :=
        (abs_sub _ _).trans (add_le_add_right ((abs_of_nonneg hy.1).trans_le hy.2) _)
      have hd : |d x| ≤ |θA| * (|πA i₀| + 1) + |σ| := by
        dsimp only [d]
        refine (abs_add_le _ _).trans ?_
        simp only [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hπ (abs_nonneg θA))
          ((mul_le_mul_of_nonneg_left ha (abs_nonneg σ)).trans_eq (mul_one _))
      obtain ⟨_, h₁, h₂⟩ := hp _ hy
      rw [deriv_favored_exp_primitive, Real.norm_eq_abs, abs_sub_comm] at h₁
      rw [second_deriv_favored_exp_primitive, Real.norm_eq_abs, abs_sub_comm] at h₂
      rw [hFa, hGen, show E x * d x + (-σ * E x) * a x -
          (p.derivative.eval (y x) * d x + p.derivative.derivative.eval (y x) * a x) =
          (E x - p.derivative.eval (y x)) * d x +
            (-σ * E x - p.derivative.derivative.eval (y x)) * a x by ring]
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul]
      calc
        _ ≤ ε * (|θA| * (|πA i₀| + 1) + |σ|) + ε * 1 :=
          add_le_add (mul_le_mul h₁ hd (abs_nonneg _) (by positivity))
            (mul_le_mul h₂ ha (abs_nonneg _) (by positivity))
        _ = tol := by
          rw [show ε * (|θA| * (|πA i₀| + 1) + |σ|) + ε * 1 = ε * C₀ by
            dsimp only [C₀]
            ring]
          exact div_mul_cancel₀ _ hC₀.ne'
    rw [← sub_zero (∫ x, F x ∂ν), ← hI, ← integral_sub hFInt hGInt, ← Real.norm_eq_abs]
    simpa only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := ν) (C := tol)
        (Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hPoint x)))
  unfold F at hzero
  rw [integral_const_mul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left hθA

theorem isStationaryLaw_zero_locusA_of_tendsto
    {ι : Type*} {l : Filter ι} [l.NeBot] {θ : ι → ℝ}
    {μ : ι → ProbabilityMeasure S} {ν : ProbabilityMeasure S}
    (hθ : Tendsto θ l (𝓝 0)) (hμ : Tendsto μ l (𝓝 ν))
    (hstat : ∀ᶠ i in l, IsStationaryLaw (θ i) θB ρ πA πB i₀ σ (μ i).toMeasure) :
    IsStationaryLaw 0 θB ρ πA πB i₀ σ ν.toMeasure := by
  refine ⟨inferInstance, fun p => ?_⟩
  let F₀ : S →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x : S => eval x.val (twoLocusGenerator 0 θB ρ πA πB i₀ σ p),
      (MvPolynomial.continuous_eval _).comp continuous_subtype_val⟩
  let F₁ : S →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x : S => eval_twoLocusMutationA πA p x.val,
      (continuous_eval_twoLocusMutationA p).comp continuous_subtype_val⟩
  have h₀ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ F₀
  have h₁ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ F₁
  have h := h₀.add (hθ.mul h₁)
  rw [zero_mul, add_zero] at h
  have heq : (fun i => (∫ x, F₀ x ∂(μ i).toMeasure) +
      θ i * (∫ x, F₁ x ∂(μ i).toMeasure)) =ᶠ[l] fun _ => 0 := by
    filter_upwards [hstat] with i hi
    have hz := hi.2 p
    have hf : (fun x : S =>
        eval x.val (twoLocusGenerator (θ i) θB ρ πA πB i₀ σ p)) =
        (fun x : S => F₀ x + θ i * F₁ x) :=
      funext fun x => eval_twoLocusGenerator_add_locusA_mutation p x.val
    rw [hf, integral_add (F₀.integrable (μ := (μ i).toMeasure))
      ((F₁.integrable (μ := (μ i).toMeasure)).const_mul _), integral_const_mul] at hz
    exact hz
  exact tendsto_nhds_unique ((tendsto_congr' heq).1 h) tendsto_const_nhds

private theorem eval_margA_on_fixed_face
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

private theorem favored_face_mass_of_exponential_balance
    (hν : IsStationaryLaw 0 θB ρ πA πB i₀ σ ν)
    (hπ : πA i₀ ∈ Icc (0 : ℝ) 1) (hπB : ∑ j, πB j = 1)
    (h : (∫ x : S, (πA i₀ - eval x.val fav) * Real.exp (-σ * eval x.val fav) ∂ν) = 0) :
    ν.real (twoLocusFixedAFace i₀) =
      πA i₀ * Real.exp σ / (1 - πA i₀ + πA i₀ * Real.exp σ) := by
  let : IsProbabilityMeasure ν := hν.1
  let p := πA i₀
  let E := twoLocusFixedAFace (KB := KB) i₀
  let c := (p - 1) * Real.exp (-σ) - p
  have hE : MeasurableSet E := (isClosed_twoLocusFixedAFace i₀).measurableSet
  have he : (fun x : S => (p - eval x.val fav) * Real.exp (-σ * eval x.val fav))
      =ᵐ[ν] fun x => p + E.indicator (fun _ => c) x := by
    filter_upwards [stationaryLaw_fixedAFace_ae_of_zero_mutation hν hπB] with x hx
    obtain ⟨a, ha⟩ := hx
    rw [eval_margA_on_fixed_face x ha i₀]
    by_cases hi : i₀ = a
    · subst a
      rw [ite_eq_left rfl, indicator_of_mem (show x ∈ E from ha), mul_one]
      dsimp only [c]
      ring
    · have hn : x ∉ E := fun hx => (Set.disjoint_left.1 (disjoint_twoLocusFixedAFace hi)) hx ha
      rw [ite_eq_right hi, indicator_of_notMem hn, mul_zero, Real.exp_zero,
        sub_zero, mul_one, add_zero]
  have hb := (integral_congr_ae he).symm.trans h
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hE),
    integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
    integral_indicator_const _ hE, smul_eq_mul] at hb
  have hx : Real.exp σ * Real.exp (-σ) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hd : 0 < 1 - p + p * Real.exp σ := by
    by_cases hp : p = 0
    · simp [hp]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hπ.2)
        (mul_pos (lt_of_le_of_ne hπ.1 (Ne.symm hp)) (Real.exp_pos σ))
  change ν.real E = p * Real.exp σ / (1 - p + p * Real.exp σ)
  apply (eq_div_iff hd.ne').2
  change p + ν.real E * ((p - 1) * Real.exp (-σ) - p) = 0 at hb
  calc
    _ = p * Real.exp σ -
        Real.exp σ * (p + ν.real E * ((p - 1) * Real.exp (-σ) - p)) := by
      calc
        _ = p * Real.exp σ - (Real.exp σ * p +
            ν.real E * ((p - 1) * (Real.exp σ * Real.exp (-σ)) - Real.exp σ * p)) := by
          rw [hx]
          ring
        _ = _ := by ring
    _ = _ := by rw [hb, mul_zero, sub_zero]

theorem favored_fixedAFace_weight_of_rare_locusA_mutation
    {ι : Type*} {l : Filter ι} [l.NeBot] {θ : ι → ℝ}
    {μ : ι → ProbabilityMeasure S} {ν : ProbabilityMeasure S}
    (hθ : Tendsto θ l (𝓝 0)) (hμ : Tendsto μ l (𝓝 ν))
    (hstat : ∀ᶠ i in l, IsStationaryLaw (θ i) θB ρ πA πB i₀ σ (μ i).toMeasure)
    (hθne : ∀ᶠ i in l, θ i ≠ 0)
    (hπ : πA i₀ ∈ Icc (0 : ℝ) 1) (hπB : ∑ j, πB j = 1) :
    ν.toMeasure.real (twoLocusFixedAFace i₀) =
      πA i₀ * Real.exp σ / (1 - πA i₀ + πA i₀ * Real.exp σ) := by
  apply favored_face_mass_of_exponential_balance
    (isStationaryLaw_zero_locusA_of_tendsto hθ hμ hstat) hπ hπB
  have hy : Continuous (fun x : S => eval x.val fav) :=
    (MvPolynomial.continuous_eval _).comp continuous_subtype_val
  let F : S →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x : S => (πA i₀ - eval x.val fav) * Real.exp (-σ * eval x.val fav),
      (continuous_const.sub hy).mul (Real.continuous_exp.comp (continuous_const.mul hy))⟩
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ F
  have heq : (fun i => ∫ x, F x ∂(μ i).toMeasure) =ᶠ[l] fun _ => 0 := by
    filter_upwards [hstat, hθne] with i hi hne
    exact IsStationaryLaw.integral_favored_mutation_exponential_eq_zero hi hne hπB
  exact tendsto_nhds_unique ((tendsto_congr' heq).1 h) tendsto_const_nhds

end Rhone.Coalescent
