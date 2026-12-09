/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.BudgetDual
public import Rhone.Diffusion.TwoLocusMaximumPrinciple
public import Rhone.MarkovChain.Semigroup
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Path-law duality for the finite neutral two-locus budget chain -/

@[expose] public section

noncomputable section

open MeasureTheory ContinuousMap Filter Topology Set Finset
open scoped NNReal BoundedContinuousFunction Matrix

namespace Rhone.MarkovChain.RateChain

theorem continuousPath_history_evolution
    {S X : Type*} [Fintype S] [DecidableEq S]
    [TopologicalSpace X]
    (R : RateChain S) {K : Set X} (hK : IsCompact K)
    {P : Measure C(ℝ≥0, X)} [IsFiniteMeasure P]
    (hP : ∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ K)
    (f : S → X → ℝ) (hf : ∀ a, Continuous (f a))
    (H : C(ℝ≥0, X) → ℝ) (hHc : Continuous H) (D : ℝ) (hHb : ∀ w, ‖H w‖ ≤ D)
    (s t : ℝ≥0) (hst : s ≤ t)
    (hMart : ∀ a (u : ℝ≥0), s ≤ u →
      (∫ w, (f a (w u) - f a (w s) -
        ∫ v in (s : ℝ)..u, ∑ b, R.Q a b * f b (w v.toNNReal)) * H w ∂P) = 0) :
    let m : ℝ≥0 → S → ℝ := fun u a => ∫ w, f a (w u) * H w ∂P
    m t = R.semigroup ((t : ℝ) - s) *ᵥ m s := by
  classical
  let E := C(ℝ≥0, X)
  let M := R.Q
  let Y : S → ℝ → E → ℝ := fun a u w => f a (w u.toNNReal) * H w
  let m : ℝ → S → ℝ := fun u a => ∫ w, Y a u w ∂P
  have hYjoint (a : S) : Continuous (Function.uncurry (Y a)) := by
    dsimp only [Function.uncurry, Y]
    exact ((hf a).comp (continuous_eval.comp
      (continuous_snd.prodMk (continuous_real_toNNReal.comp continuous_fst)))).mul
      (hHc.comp continuous_snd)
  have hYc (a : S) (u : ℝ) : Continuous (Y a u) := by
    change Continuous (fun w : E => f a (w u.toNNReal) * H w)
    exact ((hf a).comp
      (continuous_eval_const u.toNNReal)).mul hHc
  have hYtime (a : S) (w : E) : Continuous (fun u => Y a u w) := by
    change Continuous (fun u : ℝ => f a (w u.toNNReal) * H w)
    exact ((hf a).comp
      (w.continuous.comp continuous_real_toNNReal)).mul continuous_const
  choose B hB using fun a => hK.exists_bound_of_continuousOn (hf a).continuousOn
  have hYbound (a : S) (u : ℝ) : ∀ᵐ w ∂P, ‖Y a u w‖ ≤ |B a| * D := by
    filter_upwards [hP] with w hw
    dsimp only [Y]
    rw [norm_mul]
    exact mul_le_mul ((hB a _ (hw _)).trans (le_abs_self (B a))) (hHb w)
      (norm_nonneg _) (abs_nonneg (B a))
  have hYint (a : S) (u : ℝ) : Integrable (Y a u) P :=
    Integrable.of_bound (hYc a u).aestronglyMeasurable (|B a| * D) (hYbound a u)
  have hmc (a : S) : Continuous (fun u => m u a) := continuous_of_dominated
    (fun u => (hYc a u).aestronglyMeasurable) (hYbound a)
    (integrable_const (|B a| * D)) (Eventually.of_forall (hYtime a))
  have hmv : Continuous m := continuous_pi hmc
  let F : S → ℝ → E → ℝ := fun a u w => ∑ b, M a b * Y b u w
  have hFc (a : S) : Continuous (Function.uncurry (F a)) :=
    continuous_finsetSum _ fun b _ => continuous_const.mul (hYjoint b)
  have hFbound (a : S) (u : ℝ) :
      ∀ᵐ w ∂P, ‖F a u w‖ ≤ ∑ b, |M a b| * (|B b| * D) := by
    have hb : ∀ᵐ w ∂P, ∀ b : S, ‖Y b u w‖ ≤ |B b| * D :=
      ae_all_iff.mpr fun b => hYbound b u
    filter_upwards [hb] with w hw
    calc
      ‖F a u w‖ ≤ ∑ b, ‖M a b * Y b u w‖ := norm_sum_le _ _
      _ ≤ ∑ b, |M a b| * (|B b| * D) := by
        apply Finset.sum_le_sum
        intro b _
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hw b) (abs_nonneg _)
  have hFint (a : S) (u : ℝ) : Integrable (F a u) P :=
    integrable_finsetSum _ fun b _ => (hYint b u).const_mul (M a b)
  have hmeanF (a : S) (u : ℝ) : (∫ w, F a u w ∂P) = (M *ᵥ m u) a := by
    rw [show (fun w => F a u w) = fun w => ∑ b, M a b * Y b u w from rfl]
    rw [integral_finsetSum _ fun b _ => (hYint b u).const_mul (M a b)]
    simp only [integral_const_mul, Matrix.mulVec, dotProduct, m]
    rfl
  have hmEq (u : ℝ) (hu : (s : ℝ) ≤ u) (a : S) :
      m u a = m s a + ∫ v in (s : ℝ)..u, (M *ᵥ m v) a := by
    have hu0 : 0 ≤ u := s.coe_nonneg.trans hu
    have hprod : Integrable (Function.uncurry (F a))
        ((volume.restrict (uIoc (s : ℝ) u)).prod P) := by
      have : IsFiniteMeasure (volume.restrict (uIoc (s : ℝ) u)) := by
        rw [uIoc_of_le hu]
        infer_instance
      apply Integrable.of_bound (hFc a).aestronglyMeasurable
        (∑ b, |M a b| * (|B b| * D))
      exact (Measure.ae_prod_iff_ae_ae
        (isClosed_le (hFc a).norm continuous_const).measurableSet).2
        (Eventually.of_forall (hFbound a))
    have hswap : (∫ v in (s : ℝ)..u, (M *ᵥ m v) a) =
        ∫ w, (∫ v in (s : ℝ)..u, F a v w) ∂P := by
      simp_rw [← hmeanF]
      exact intervalIntegral_integral_swap hprod
    have hJint : Integrable (fun w => ∫ v in (s : ℝ)..u, F a v w) P := by
      simp_rw [intervalIntegral.integral_of_le hu]
      simpa only [uIoc_of_le hu, Function.uncurry] using hprod.integral_prod_right
    have hsu : s ≤ u.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu0]
      exact hu
    have hmp := hMart a u.toNNReal hsu
    have hmp' : (∫ w, Y a u w - Y a s w - (∫ v in (s : ℝ)..u, F a v w) ∂P) = 0 := by
      refine (integral_congr_ae (Eventually.of_forall fun w => ?_)).trans hmp
      simp only [Real.coe_toNNReal _ hu0, Y, F, Real.toNNReal_coe, sub_mul]
      rw [← intervalIntegral.integral_mul_const]
      congr 1
      apply intervalIntegral.integral_congr
      intro v _
      simp only [Finset.sum_mul, M]
      apply Finset.sum_congr rfl
      intro b _
      ring
    have hs1 := integral_sub ((hYint a u).sub (hYint a s)) hJint
    have hs2 := integral_sub (hYint a u) (hYint a s)
    change (∫ w, Y a u w - Y a s w - (∫ v in (s : ℝ)..u, F a v w) ∂P) =
      (∫ w, Y a u w - Y a s w ∂P) -
        ∫ w, (∫ v in (s : ℝ)..u, F a v w) ∂P at hs1
    change (∫ w, Y a u w - Y a s w ∂P) = m u a - m s a at hs2
    rw [hs1, hs2] at hmp'
    change m u a - m s a - ∫ w, (∫ v in (s : ℝ)..u, F a v w) ∂P = 0 at hmp'
    rw [← hswap] at hmp'
    linarith
  let L : (S → ℝ) →L[ℝ] (S → ℝ) :=
    LinearMap.toContinuousLinearMap M.mulVecLin
  have hLc (u : ℝ) : L (m u) = M *ᵥ m u := rfl
  have hLmc : Continuous (fun u => L (m u)) := L.continuous.comp hmv
  have hderiv (u : ℝ) (hu : (s : ℝ) ≤ u) :
      HasDerivWithinAt m (M *ᵥ m u) (Ici u) u := by
    apply hasDerivWithinAt_pi.mpr
    intro a
    have hc : Continuous (fun z => (M *ᵥ m z) a) :=
      (continuous_apply a).comp hLmc
    have hd := (hc.integral_hasStrictDerivAt (s : ℝ) u).hasDerivAt
      |>.hasDerivWithinAt (s := Ici u)
    have hd' := hd.const_add (m s a)
    exact hd'.congr_of_mem (fun z hz => hmEq z (hu.trans hz) a) self_mem_Ici
  let v : ℝ → S → ℝ := fun u => R.semigroup (u - s) *ᵥ m s
  have hvderiv (u : ℝ) : HasDerivAt v (M *ᵥ v u) u := by
    change HasDerivAt v (M *ᵥ ((R.semigroup (u - s)) *ᵥ m s)) u
    rw [Matrix.mulVec_mulVec]
    apply hasDerivAt_pi.mpr
    intro a
    have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun b _ =>
      (((R.hasDerivAt_semigroup' (u - s) a b).comp u
        ((hasDerivAt_id u).sub_const (s : ℝ))).mul_const (m s b)))
    simpa only [v, M, Matrix.mulVec, dotProduct, mul_one, id_eq, Function.comp_apply] using hd
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun u =>
    (hvderiv u).continuousAt
  have hvstart : v s = m s := by simp [v, R.semigroup_zero]
  have hdif (u : ℝ) (hu : u ∈ Ico (s : ℝ) t) :
      HasDerivWithinAt (fun z => m z - v z) (M *ᵥ (m u - v u)) (Ici u) u := by
    apply hasDerivWithinAt_pi.mpr
    intro a
    have hm' := hasDerivWithinAt_pi.mp (hderiv u hu.1) a
    have hv' := hasDerivAt_pi.mp (hvderiv u) a
    convert! hm'.sub hv'.hasDerivWithinAt using 1
    simp only [Matrix.mulVec_sub, Pi.sub_apply]
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun z => m z - v z) (K := ‖L‖)
    (hmv.sub hvc).continuousOn hdif (by rw [hvstart, sub_self])
    (fun u _ => by
      change ‖L (m u - v u)‖ ≤ ‖L‖ * ‖m u - v u‖
      exact L.le_opNorm _)
    (t : ℝ) ⟨by exact_mod_cast hst, le_rfl⟩
  have hmt : m t = v t := sub_eq_zero.mp hzero
  simpa only [m, Y, v, Real.toNNReal_coe] using hmt

end Rhone.MarkovChain.RateChain

namespace Rhone.Coalescent

open MvPolynomial Rhone.Diffusion Rhone.MarkovChain

variable {KA KB A B : ℕ}

private def locusBudgetPolynomial :
    Option (LocusBudgetConfig KA KB A B) → MvPolynomial (Fin KA × Fin KB) ℝ
  | none => 0
  | some ξ => sampleMonomial ξ.val

private theorem eval_locusBudgetPolynomial (x : Fin KA × Fin KB → ℝ)
    (a : Option (LocusBudgetConfig KA KB A B)) :
    eval x (locusBudgetPolynomial a) = locusBudgetTest x a := by
  cases a <;> simp [locusBudgetPolynomial, locusBudgetTest]

open Classical in
theorem locusBudget_history_duality
    {θA θB ρ : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA : ∀ i, 0 ≤ πA i) (hsA : ∑ i, πA i = 1)
    (hπB : ∀ j, 0 ≤ πB j) (hsB : ∑ j, πB j = 1)
    (i0 : Fin KA)
    {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)} [IsFiniteMeasure P]
    (hP : ∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ gameteSimplex KA KB)
    (s t : ℝ≥0) (hst : s ≤ t)
    (k : ℕ) (r : Fin k → ℝ≥0)
    (h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ)
    (hMart : ∀ f : MvPolynomial (Fin KA × Fin KB) ℝ, ∀ u : ℝ≥0, s ≤ u →
      (∫ w, (eval (w u) f - eval (w s) f -
        ∫ v in (s : ℝ)..u, eval (w v.toNNReal)
          (twoLocusGenerator θA θB ρ πA πB i0 0 f)) *
            h (fun j => w (r j)) ∂P) = 0) :
    let m : ℝ≥0 → Option (LocusBudgetConfig KA KB A B) → ℝ := fun u a =>
      ∫ w, locusBudgetTest (w u) a * h (fun j => w (r j)) ∂P
    m t =
      (locusBudgetRateChain θA θB ρ hθA hθB hρ πA πB hπA hsA hπB hsB).semigroup
        ((t : ℝ) - s) *ᵥ m s := by
  classical
  let R : RateChain (Option (LocusBudgetConfig KA KB A B)) :=
    locusBudgetRateChain θA θB ρ hθA hθB hρ πA πB hπA hsA hπB hsB
  let H : C(ℝ≥0, Fin KA × Fin KB → ℝ) → ℝ := fun w => h (fun j => w (r j))
  have hHc : Continuous H :=
    h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j))
  have hgen {x : Fin KA × Fin KB → ℝ} (hx : x ∈ gameteSimplex KA KB)
      (a : Option (LocusBudgetConfig KA KB A B)) :
      eval x (twoLocusGenerator θA θB ρ πA πB i0 0 (locusBudgetPolynomial a)) =
        ∑ b, R.Q a b * eval x (locusBudgetPolynomial b) := by
    simp only [twoLocusGenerator, map_zero, zero_mul, add_zero, eval_locusBudgetPolynomial]
    cases a with
    | none => simp [R, locusBudgetPolynomial, locusBudgetRateChain, locusBudgetQ, neutralGenerator]
    | some ξ =>
      exact eval_neutralGenerator_locusBudgetRateChain θA θB ρ hθA hθB hρ hπA hsA hπB hsB hx.2 ξ
  have hevol := R.continuousPath_history_evolution isCompact_gameteSimplex hP
    (fun a x => eval x (locusBudgetPolynomial a)) (fun a => MvPolynomial.continuous_eval _)
    H hHc ‖h‖ (fun w => h.norm_coe_le_norm _) s t hst (by
      intro a u hu
      refine (integral_congr_ae ?_).trans (hMart (locusBudgetPolynomial a) u hu)
      filter_upwards [hP] with w hw
      dsimp only [H]
      congr 2
      apply intervalIntegral.integral_congr
      intro v _
      exact (hgen (hw v.toNNReal) a).symm)
  simpa only [eval_locusBudgetPolynomial, R, H] using hevol

open Classical in
theorem locusBudget_pathLaw_duality
    {θA θB ρ : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA : ∀ i, 0 ≤ πA i) (hsA : ∑ i, πA i = 1)
    (hπB : ∀ j, 0 ≤ πB j) (hsB : ∑ j, πB j = 1)
    (i0 : Fin KA) {x0 : Fin KA × Fin KB → ℝ}
    {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hP : IsProbabilityMeasure P ∧
      (∀ᵐ w ∂P, w 0 = x0) ∧
      (∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ gameteSimplex KA KB) ∧
      (∀ f : MvPolynomial (Fin KA × Fin KB) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ,
          (∫ w, (eval (w t) f - eval (w s) f -
            ∫ u in (s : ℝ)..t, eval (w u.toNNReal)
              (twoLocusGenerator θA θB ρ πA πB i0 0 f)) *
              h (fun j => w (r j)) ∂P) = 0))
    (t : ℝ≥0) (a : Option (LocusBudgetConfig KA KB A B)) :
    (∫ w, locusBudgetTest (w t) a ∂P) =
      ((locusBudgetRateChain θA θB ρ hθA hθB hρ πA πB hπA hsA hπB hsB).semigroup
        t *ᵥ locusBudgetTest x0) a := by
  let : IsProbabilityMeasure P := hP.1
  let r : Fin 0 → ℝ≥0 := fun _ => 0
  let h := BoundedContinuousFunction.const (Fin 0 → Fin KA × Fin KB → ℝ) (1 : ℝ)
  have he := locusBudget_history_duality (A := A) (B := B) hθA hθB hρ
    hπA hsA hπB hsB i0 hP.2.2.1 0 t (show (0 : ℝ≥0) ≤ t from zero_le) 0 r h
    (fun f u hu => hP.2.2.2 f 0 u hu 0 r (fun _ => le_rfl) h)
  have hinitial (b : Option (LocusBudgetConfig KA KB A B)) :
      (∫ w, locusBudgetTest (w 0) b ∂P) = locusBudgetTest x0 b := by
    rw [integral_congr_ae (hP.2.1.mono (fun w hw => congrArg (fun z => locusBudgetTest z b) hw))]
    simp
  have hint : (fun b : Option (LocusBudgetConfig KA KB A B) => ∫ w, locusBudgetTest (w 0) b ∂P) =
      locusBudgetTest x0 := funext hinitial
  have he' := congrFun he a
  simp only [h, BoundedContinuousFunction.const_apply, mul_one, NNReal.coe_zero, sub_zero] at he'
  rw [hint] at he'
  exact he'

end Rhone.Coalescent
