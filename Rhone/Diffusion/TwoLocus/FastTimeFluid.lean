/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module

public import Rhone.Diffusion.Polynomial.SimplexPolynomialDriftUniqueness
public import Rhone.Diffusion.TwoLocusMaximumPrinciple
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Finite-time quadratic mean approximation on selection time -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory MvPolynomial Filter Topology Set
open scoped NNReal BoundedContinuousFunction

theorem twoLocus_fastTime_quadratic_mean_le
    {sigma c : ℝ} (hSigma : 1 ≤ sigma) (hc : 0 ≤ c)
    {piA piB : Fin 2 → ℝ} {i0 : Fin 2}
    {x0 : Fin 2 × Fin 2 → ℝ} (hx0 : x0 ∈ gameteSimplex 2 2)
    {P : Measure C(ℝ≥0, Fin 2 × Fin 2 → ℝ)}
    (hP : IsProbabilityMeasure P ∧
      (∀ᵐ w ∂P, w 0 = x0) ∧
      (∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ gameteSimplex 2 2) ∧
      (∀ f : MvPolynomial (Fin 2 × Fin 2) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 (c * sigma) piA piB i0 sigma f)) *
              h (fun j => w (r j)) ∂P) = 0))
    (phi : C(ℝ≥0, Fin 2 × Fin 2 → ℝ))
    (hphi0 : phi 0 = x0)
    (hphi_mem : ∀ t : ℝ≥0, phi t ∈ gameteSimplex 2 2)
    (hphi_deriv : ∀ u : ℝ, 0 < u → ∀ g : Fin 2 × Fin 2,
      HasDerivAt (fun v : ℝ => phi v.toNNReal g)
        (MvPolynomial.eval (phi u.toNNReal)
          (twoLocusDrift 0 0 c piA piB i0 1 g)) u)
    (T : ℝ≥0) :
    (∫ w, (∑ g : Fin 2 × Fin 2,
      (w (((T : ℝ) / sigma).toNNReal) g - phi T g) ^ 2) ∂P) ≤
      2 * (T : ℝ) * Real.exp (2 * (9 * c + 5) * (T : ℝ)) / sigma := by
  classical
  let G := Fin 2 × Fin 2
  let E := C(ℝ≥0, G → ℝ)
  let : IsProbabilityMeasure P := hP.1
  have hs : 0 < sigma := lt_of_lt_of_le zero_lt_one hSigma
  let A : MvPolynomial G ℝ → MvPolynomial G ℝ :=
    twoLocusGenerator 0 0 (c * sigma) piA piB i0 sigma
  let b : G → MvPolynomial G ℝ := twoLocusDrift 0 0 c piA piB i0 1
  have hcube {z : G → ℝ} (hz : z ∈ gameteSimplex 2 2) : z ∈ cube G := by
    intro g _
    exact ⟨hz.1 g, (Finset.single_le_sum (fun j _ => hz.1 j)
      (Finset.mem_univ g)).trans_eq hz.2⟩
  have hPc : ∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ cube G :=
    hP.2.2.1.mono fun w hw t => hcube (hw t)
  let V : MvPolynomial G ℝ → (G → ℝ) → ℝ :=
    fun p z => MvPolynomial.eval (clampVec z) p
  have hVc (p : MvPolynomial G ℝ) : Continuous (V p) :=
    (MvPolynomial.continuous_eval p).comp continuous_clampVec
  have hVb (p : MvPolynomial G ℝ) : ∃ C : ℝ, ∀ z, ‖V p z‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_cube.exists_bound_of_continuousOn
      ((MvPolynomial.continuous_eval p).continuousOn (s := cube G))
    exact ⟨C, fun z => hC _ (clampVec_mem z)⟩
  let R : MvPolynomial G ℝ → ℝ → ℝ :=
    fun p t => ∫ w, V p (w t.toNNReal) ∂P
  have hRi (p : MvPolynomial G ℝ) (t : ℝ) :
      Integrable (fun w : E => V p (w t.toNNReal)) P := by
    obtain ⟨C, hC⟩ := hVb p
    exact Integrable.of_bound ((hVc p).comp (continuous_eval_const _)).aestronglyMeasurable
      C (Eventually.of_forall fun w => hC _)
  have hRc (p : MvPolynomial G ℝ) : Continuous (R p) := by
    obtain ⟨C, hC⟩ := hVb p
    exact continuous_of_dominated (fun t => (hRi p t).aestronglyMeasurable)
      (fun t => Eventually.of_forall fun w => hC _) (integrable_const C)
      (Eventually.of_forall fun w => (hVc p).comp
        (w.continuous.comp continuous_real_toNNReal))
  have hDynkin (p : MvPolynomial G ℝ) (t : ℝ≥0) :
      R p t = R p 0 + ∫ u in (0 : ℝ)..t, R (A p) u := by
    have hm := hP.2.2.2 p 0 t (zero_le) 0 (fun j => Fin.elim0 j)
      (fun j => Fin.elim0 j) (1 : (Fin 0 → G → ℝ) →ᵇ ℝ)
    simp only [BoundedContinuousFunction.coe_one, Pi.one_apply, mul_one] at hm
    obtain ⟨C, hC⟩ := hVb (A p)
    have hFc : Continuous (fun z : E × ℝ => V (A p) (z.1 z.2.toNNReal)) :=
      (hVc (A p)).comp (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
    have hIc : Continuous (fun w : E => ∫ u in (0 : ℝ)..t,
        V (A p) (w u.toNNReal)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFc _ _
    have hIi : Integrable (fun w : E => ∫ u in (0 : ℝ)..t,
        V (A p) (w u.toNNReal)) P := by
      apply Integrable.of_bound hIc.aestronglyMeasurable (C * |(t : ℝ) - 0|)
      exact Eventually.of_forall fun w =>
        intervalIntegral.norm_integral_le_of_norm_le_const (fun u _ => hC _)
    have hae : ∀ᵐ w ∂P,
        MvPolynomial.eval (w t) p - MvPolynomial.eval (w 0) p -
          (∫ u in (0 : ℝ)..t, MvPolynomial.eval (w u.toNNReal) (A p)) =
        V p (w t) - V p (w 0) - ∫ u in (0 : ℝ)..t,
          V (A p) (w u.toNNReal) := by
      filter_upwards [hPc] with w hw
      simp only [V, clampVec_of_mem (hw _)]
    change (∫ w : E, MvPolynomial.eval (w t) p - MvPolynomial.eval (w 0) p -
      (∫ u in (0 : ℝ)..t, MvPolynomial.eval (w u.toNNReal) (A p)) ∂P) = 0 at hm
    rw [integral_congr_ae hae] at hm
    have hit := hRi p t
    have his := hRi p 0
    simp only [Real.toNNReal_coe, Real.toNNReal_zero] at hit his
    rw [integral_sub (f := fun w : E => V p (w t) - V p (w 0))
        (g := fun w : E => ∫ u in (0 : ℝ)..t, V (A p) (w u.toNNReal))
        (hit.sub his) hIi,
      integral_sub (f := fun w : E => V p (w t))
        (g := fun w : E => V p (w 0)) hit his] at hm
    have hswap : (∫ w : E, (∫ u in (0 : ℝ)..t, V (A p) (w u.toNNReal)) ∂P) =
        ∫ u in (0 : ℝ)..t, R (A p) u := by
      simp_rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ t from t.2)]
      exact integral_integral_swap (by
        apply Integrable.of_bound hFc.aestronglyMeasurable C
        exact Eventually.of_forall fun z => hC _)
    rw [hswap] at hm
    simpa only [R, Real.toNNReal_coe, Real.toNNReal_zero] using (show
      (∫ w : E, V p (w t) ∂P) = (∫ w : E, V p (w 0) ∂P) +
        ∫ u in (0 : ℝ)..t, R (A p) u from by linarith)
  have hRd (p : MvPolynomial G ℝ) (u : ℝ) (hu : 0 < u) :
      HasDerivAt (R p) (R (A p) u) u := by
    have hd := ((hRc (A p)).integral_hasStrictDerivAt 0 u).hasDerivAt.const_add (R p 0)
    have he : (fun v => R p 0 + ∫ r in (0 : ℝ)..v, R (A p) r) =ᶠ[𝓝 u] R p := by
      filter_upwards [eventually_gt_nhds hu] with v hv
      have e := hDynkin p v.toNNReal
      simpa only [Real.coe_toNNReal _ hv.le] using e.symm
    exact hd.congr_of_eventuallyEq he.symm
  have hRzero (p : MvPolynomial G ℝ) : R p 0 = MvPolynomial.eval x0 p := by
    simp only [R, Real.toNNReal_zero]
    have he : ∀ᵐ w ∂P, V p (w 0) = MvPolynomial.eval x0 p := by
      filter_upwards [hP.2.1] with w hw
      simp only [hw, V, clampVec_of_mem (hcube hx0)]
    rw [integral_congr_ae he]
    simp
  have hRadd (p q : MvPolynomial G ℝ) (u : ℝ) :
      R (p + q) u = R p u + R q u := by
    simp only [R, V, map_add]
    exact integral_add (hRi p u) (hRi q u)
  have hRsub (p q : MvPolynomial G ℝ) (u : ℝ) :
      R (p - q) u = R p u - R q u := by
    simp only [R, V, map_sub]
    exact integral_sub (hRi p u) (hRi q u)
  have hRmul (k : ℝ) (p : MvPolynomial G ℝ) (u : ℝ) :
      R (MvPolynomial.C k * p) u = k * R p u := by
    simp only [R, V, map_mul, eval_C, integral_const_mul]
  have hDriftScale (g : G) :
      twoLocusDrift 0 0 (c * sigma) piA piB i0 sigma g =
        MvPolynomial.C sigma * b g := by
    simp only [twoLocusDrift, neutralDrift, map_zero, zero_mul, zero_add,
      b, map_one, one_mul, map_mul]
    ring
  have hAX (g : G) : A (MvPolynomial.X g) = MvPolynomial.C sigma * b g := by
    dsimp only [A]
    rw [twoLocusGenerator_eq_simplexDiffusionOp]
    simpa [simplexDiffusionOp, pderiv_X, Pi.single_apply, apply_ite, pderiv_one] using hDriftScale g
  have hAXsq (g : G) : A (MvPolynomial.X g ^ 2) =
      MvPolynomial.C 2 * (MvPolynomial.X g * (1 - MvPolynomial.X g)) +
        MvPolynomial.C (2 * sigma) * (MvPolynomial.X g * b g) := by
    have hCtwo : (MvPolynomial.C (2 : ℝ) : MvPolynomial G ℝ) = 2 := map_ofNat MvPolynomial.C 2
    have hd1 (j : G) : pderiv j ((MvPolynomial.X g : MvPolynomial G ℝ) ^ 2) =
        if j = g then MvPolynomial.C 2 * MvPolynomial.X g else 0 := by
      simp [pderiv_X, Pi.single_apply, eq_comm, hCtwo]
    have hd2 (j k : G) : pderiv j (pderiv k ((MvPolynomial.X g : MvPolynomial G ℝ) ^ 2)) =
        if k = g then if j = g then MvPolynomial.C 2 else 0 else 0 := by
      rw [hd1]
      by_cases hk : k = g
      · simp only [hk, ite_true, pderiv_C_mul, pderiv_X, Pi.single_apply]
        by_cases hj : j = g
        · subst j
          simp only [ite_true, mul_one]
        · rw [ite_eq_right (Ne.symm hj), ite_eq_right hj, mul_zero]
      · simp only [hk, ite_false, map_zero]
    dsimp only [A]
    rw [twoLocusGenerator_eq_simplexDiffusionOp]
    dsimp only [simplexDiffusionOp]
    simp_rw [hd2, hd1]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_one]
    rw [hDriftScale]
    simp only [map_mul]
    ring
  let U : MvPolynomial G ℝ → ℝ → ℝ := fun p u => R p (u / sigma)
  have hUc (p : MvPolynomial G ℝ) : Continuous (U p) :=
    (hRc p).comp (continuous_id.div_const sigma)
  have hU1 (g : G) (u : ℝ) (hu : 0 < u) :
      HasDerivAt (U (MvPolynomial.X g)) (U (b g) u) u := by
    have hd := (hRd (MvPolynomial.X g) (u / sigma) (div_pos hu hs)).comp u
      ((hasDerivAt_id u).div_const sigma)
    change HasDerivAt (U (MvPolynomial.X g))
      (R (A (MvPolynomial.X g)) (u / sigma) * (1 / sigma)) u at hd
    convert hd using 1
    dsimp only [U]
    rw [hAX, hRmul]
    field_simp [hs.ne']
  have hU2 (g : G) (u : ℝ) (hu : 0 < u) :
      HasDerivAt (U (MvPolynomial.X g ^ 2))
        (2 / sigma * (U (MvPolynomial.X g) u - U (MvPolynomial.X g ^ 2) u) +
          2 * U (MvPolynomial.X g * b g) u) u := by
    have hd := (hRd (MvPolynomial.X g ^ 2) (u / sigma) (div_pos hu hs)).comp u
      ((hasDerivAt_id u).div_const sigma)
    change HasDerivAt (U (MvPolynomial.X g ^ 2))
      (R (A (MvPolynomial.X g ^ 2)) (u / sigma) * (1 / sigma)) u at hd
    convert hd using 1
    dsimp only [U]
    have hp : MvPolynomial.X g * (1 - MvPolynomial.X g) =
        (MvPolynomial.X g : MvPolynomial G ℝ) - MvPolynomial.X g ^ 2 := by ring
    rw [hAXsq, hRadd, hRmul, hRmul, hp, hRsub]
    field_simp [hs.ne']
  let Z : G → ℝ → ℝ := fun g u => phi u.toNNReal g
  have hZc (g : G) : Continuous (Z g) :=
    (continuous_apply g).comp (phi.continuous.comp continuous_real_toNNReal)
  let e : ℝ → ℝ := fun u => ∑ g : G,
    (U (MvPolynomial.X g ^ 2) u - 2 * Z g u * U (MvPolynomial.X g) u + (Z g u) ^ 2)
  have hec : Continuous e := by dsimp only [e]; fun_prop
  have he0 : e 0 = 0 := by
    dsimp only [e, U, Z]
    simp only [zero_div, hRzero, map_pow, eval_X, Real.toNNReal_zero, hphi0]
    apply Finset.sum_eq_zero
    intro g _
    ring
  let d : ℝ → ℝ := fun u => ∑ g : G,
    (2 / sigma * (U (MvPolynomial.X g) u - U (MvPolynomial.X g ^ 2) u) +
      2 * U (MvPolynomial.X g * b g) u -
      (2 * MvPolynomial.eval (phi u.toNNReal) (b g) * U (MvPolynomial.X g) u +
        2 * Z g u * U (b g) u) +
      2 * Z g u * MvPolynomial.eval (phi u.toNNReal) (b g))
  have hed (u : ℝ) (hu : 0 < u) : HasDerivAt e (d u) u := by
    dsimp only [e, d]
    apply HasDerivAt.fun_sum
    intro g _
    have hp := hphi_deriv u hu g
    have hd := ((hU2 g u hu).sub (((hp.const_mul 2).mul (hU1 g u hu)))).add (hp.pow 2)
    convert hd using 1
    dsimp only [Z, b]
    ring
  have hRC (k u : ℝ) : R (MvPolynomial.C k) u = k := by simp [R, V]
  have hRsum (p : G → MvPolynomial G ℝ) (u : ℝ) :
      R (∑ g, p g) u = ∑ g, R (p g) u := by
    simp only [R, V, map_sum]
    exact integral_finsetSum _ fun g _ => hRi (p g) u
  let err : ℝ → MvPolynomial G ℝ := fun u =>
    ∑ g : G, (MvPolynomial.X g - MvPolynomial.C (Z g u)) ^ 2
  have hErr (u : ℝ) : e u = U (err u) u := by
    have hp : err u = ∑ g : G,
        (MvPolynomial.X g ^ 2 - MvPolynomial.C (2 * Z g u) * MvPolynomial.X g +
          MvPolynomial.C ((Z g u) ^ 2)) := by
      apply Finset.sum_congr rfl
      intro g _
      simp only [map_mul, map_pow, map_ofNat]
      ring
    rw [hp]
    simp only [U, hRsum, hRadd, hRsub, hRmul, hRC, e]
  have heRaw (u : ℝ) : e u =
      ∫ w : E, ∑ g : G, (w (u / sigma).toNNReal g - Z g u) ^ 2 ∂P := by
    rw [hErr]
    dsimp only [U, R]
    apply integral_congr_ae
    filter_upwards [hPc] with w hw
    simp only [V, err, map_sum, map_pow, map_sub, eval_X, eval_C,
      clampVec_of_mem (hw _)]
  have hLip (c : ℝ) (hc : 0 ≤ c) (piA piB : Fin 2 → ℝ) (i0 : Fin 2)
      (z q : Fin 2 × Fin 2 → ℝ)
      (hz : z ∈ gameteSimplex 2 2) (hq : q ∈ gameteSimplex 2 2) :
      (∑ g : Fin 2 × Fin 2, (z g - q g) *
        (MvPolynomial.eval z (twoLocusDrift 0 0 c piA piB i0 1 g) -
          MvPolynomial.eval q (twoLocusDrift 0 0 c piA piB i0 1 g))) ≤
        (9 * c + 5) * ∑ g : Fin 2 × Fin 2, (z g - q g) ^ 2 := by
    classical
    let G := Fin 2 × Fin 2
    let delta : G → ℝ := fun g => z g - q g
    let A : ℝ := ∑ g, |delta g|
    let r : ℝ := ∑ g, delta g ^ 2
    let row : (G → ℝ) → Fin 2 → ℝ := fun x i => ∑ j, x (i, j)
    let col : (G → ℝ) → Fin 2 → ℝ := fun x j => ∑ i, x (i, j)
    have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hrow (x : G → ℝ) (hx : x ∈ gameteSimplex 2 2) (i : Fin 2) :
        row x i ∈ Icc (0 : ℝ) 1 := by
      refine ⟨Finset.sum_nonneg (fun _ _ => hx.1 _), ?_⟩
      calc
        row x i ≤ ∑ i : Fin 2, ∑ j : Fin 2, x (i, j) :=
          Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => hx.1 _)
            (Finset.mem_univ i)
        _ = 1 := by simpa only [Fintype.sum_prod_type] using hx.2
    have hcol (x : G → ℝ) (hx : x ∈ gameteSimplex 2 2) (j : Fin 2) :
        col x j ∈ Icc (0 : ℝ) 1 := by
      refine ⟨Finset.sum_nonneg (fun _ _ => hx.1 _), ?_⟩
      calc
        col x j ≤ ∑ j : Fin 2, ∑ i : Fin 2, x (i, j) :=
          Finset.single_le_sum (f := fun j : Fin 2 => ∑ i : Fin 2, x (i, j))
            (fun j _ => Finset.sum_nonneg fun i _ => hx.1 (i, j)) (Finset.mem_univ j)
        _ = 1 := by rw [Finset.sum_comm]; simpa only [Fintype.sum_prod_type] using hx.2
    have hcoord (x : G → ℝ) (hx : x ∈ gameteSimplex 2 2) (g : G) :
        x g ∈ Icc (0 : ℝ) 1 :=
      ⟨hx.1 g, (Finset.single_le_sum (f := x) (fun h _ => hx.1 h)
        (Finset.mem_univ g)).trans_eq hx.2⟩
    have hrowdelta (i : Fin 2) : |row z i - row q i| ≤ A := by
      calc
        _ = |∑ j : Fin 2, delta (i, j)| := by simp [row, delta, Finset.sum_sub_distrib]
        _ ≤ ∑ j : Fin 2, |delta (i, j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ A := by
          dsimp only [A]
          rw [Fintype.sum_prod_type]
          exact Finset.single_le_sum
            (f := fun i : Fin 2 => ∑ j : Fin 2, |delta (i, j)|)
            (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg (delta (i, j)))
            (Finset.mem_univ i)
    have hcoldelta (j : Fin 2) : |col z j - col q j| ≤ A := by
      calc
        _ = |∑ i : Fin 2, delta (i, j)| := by simp [col, delta, Finset.sum_sub_distrib]
        _ ≤ ∑ i : Fin 2, |delta (i, j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ A := by
          dsimp only [A]
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          exact Finset.single_le_sum
            (f := fun j : Fin 2 => ∑ i : Fin 2, |delta (i, j)|)
            (fun j _ => Finset.sum_nonneg fun i _ => abs_nonneg (delta (i, j)))
            (Finset.mem_univ j)
    have hproduct (i j : Fin 2) :
        |row z i * col z j - row q i * col q j| ≤ 2 * A := by
      have he : row z i * col z j - row q i * col q j =
          (row z i - row q i) * col z j + row q i * (col z j - col q j) := by ring
      rw [he]
      calc
        _ ≤ |(row z i - row q i) * col z j| +
            |row q i * (col z j - col q j)| := abs_add_le _ _
        _ = |row z i - row q i| * col z j + row q i * |col z j - col q j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hcol z hz j).1,
            abs_of_nonneg (hrow q hq i).1]
        _ ≤ A * 1 + 1 * A := add_le_add
          (mul_le_mul (hrowdelta i) (hcol z hz j).2 (hcol z hz j).1 hA)
          (mul_le_mul (hrow q hq i).2 (hcoldelta j) (abs_nonneg _) zero_le_one)
        _ = 2 * A := by ring
    have hindicator (g : G) : |(if g.1 = i0 then (1 : ℝ) else 0) - row z i0| ≤ 1 := by
      have h := hrow z hz i0
      split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith [h.1, h.2]
    have hselection (g : G) :
        |z g * ((if g.1 = i0 then (1 : ℝ) else 0) - row z i0) -
          q g * ((if g.1 = i0 then (1 : ℝ) else 0) - row q i0)| ≤ |delta g| + A := by
      have he : z g * ((if g.1 = i0 then (1 : ℝ) else 0) - row z i0) -
          q g * ((if g.1 = i0 then (1 : ℝ) else 0) - row q i0) =
          delta g * ((if g.1 = i0 then (1 : ℝ) else 0) - row z i0) +
            q g * (row q i0 - row z i0) := by dsimp only [delta]; ring
      rw [he]
      calc
        _ ≤ |delta g * ((if g.1 = i0 then (1 : ℝ) else 0) - row z i0)| +
            |q g * (row q i0 - row z i0)| := abs_add_le _ _
        _ ≤ |delta g| * 1 + 1 * A := by
          rw [abs_mul, abs_mul]
          exact add_le_add
            (mul_le_mul_of_nonneg_left (hindicator g) (abs_nonneg _))
            (mul_le_mul (by rw [abs_of_nonneg (hq.1 _)]; exact (hcoord q hq g).2)
              (by rw [abs_sub_comm]; exact hrowdelta i0) (abs_nonneg _) zero_le_one)
        _ = |delta g| + A := by ring
    have hdrift (g : G) :
        |MvPolynomial.eval z (twoLocusDrift 0 0 c piA piB i0 1 g) -
          MvPolynomial.eval q (twoLocusDrift 0 0 c piA piB i0 1 g)| ≤
            (2 * c + 1) * A + (c + 1) * |delta g| := by
      have he (x : G → ℝ) :
          MvPolynomial.eval x (twoLocusDrift 0 0 c piA piB i0 1 g) =
            c * (row x g.1 * col x g.2 - x g) +
              x g * ((if g.1 = i0 then (1 : ℝ) else 0) - row x i0) := by
        simp [twoLocusDrift, neutralDrift, margA, margB, row, col]
      rw [he z, he q]
      have hid : c * (row z g.1 * col z g.2 - z g) +
          z g * ((if g.1 = i0 then (1 : ℝ) else 0) - row z i0) -
          (c * (row q g.1 * col q g.2 - q g) +
            q g * ((if g.1 = i0 then (1 : ℝ) else 0) - row q i0)) =
          c * ((row z g.1 * col z g.2 - row q g.1 * col q g.2) - delta g) +
            (z g * ((if g.1 = i0 then (1 : ℝ) else 0) - row z i0) -
              q g * ((if g.1 = i0 then (1 : ℝ) else 0) - row q i0)) := by
        dsimp only [delta]; ring
      rw [hid]
      calc
        _ ≤ |c * ((row z g.1 * col z g.2 - row q g.1 * col q g.2) - delta g)| +
            |z g * ((if g.1 = i0 then (1 : ℝ) else 0) - row z i0) -
              q g * ((if g.1 = i0 then (1 : ℝ) else 0) - row q i0)| := abs_add_le _ _
        _ ≤ c * (2 * A + |delta g|) + (|delta g| + A) := by
          apply add_le_add _ (hselection g)
          rw [abs_mul, abs_of_nonneg hc]
          apply mul_le_mul_of_nonneg_left _ hc
          exact (abs_sub _ _).trans (add_le_add (hproduct g.1 g.2) le_rfl)
        _ = (2 * c + 1) * A + (c + 1) * |delta g| := by ring
    have hCS : A ^ 2 ≤ 4 * r := by
      have he := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset G)
        (fun g => |delta g|) (fun _ => (1 : ℝ))
      simpa [G, A, r, sq_abs, mul_comm] using he
    calc
      _ ≤ ∑ g : G, |delta g| *
          |MvPolynomial.eval z (twoLocusDrift 0 0 c piA piB i0 1 g) -
            MvPolynomial.eval q (twoLocusDrift 0 0 c piA piB i0 1 g)| := by
        apply Finset.sum_le_sum
        intro g _
        exact (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ ∑ g : G, |delta g| * ((2 * c + 1) * A + (c + 1) * |delta g|) :=
        Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hdrift g) (abs_nonneg _)
      _ = (2 * c + 1) * A ^ 2 + (c + 1) * r := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib]
        have he : (∑ g : G, |delta g| * ((2 * c + 1) * A)) = (2 * c + 1) * A ^ 2 := by
          rw [← Finset.sum_mul]
          change A * ((2 * c + 1) * A) = _
          ring
        rw [he]
        congr 1
        simp_rw [show ∀ g : G, |delta g| * ((c + 1) * |delta g|) =
          (c + 1) * delta g ^ 2 by intro g; rw [← mul_assoc, mul_comm |delta g|,
            mul_assoc, ← sq, sq_abs]]
        rw [← Finset.mul_sum]
      _ ≤ (2 * c + 1) * (4 * r) + (c + 1) * r :=
        add_le_add (mul_le_mul_of_nonneg_left hCS (show 0 ≤ 2 * c + 1 by positivity)) le_rfl
      _ = _ := by dsimp only [r, delta]; ring
  let L : ℝ := 9 * c + 5
  have hL : 0 ≤ L := by dsimp only [L]; linarith
  let polD : ℝ → MvPolynomial G ℝ := fun u => ∑ g : G,
    (MvPolynomial.C (2 / sigma) * (MvPolynomial.X g - MvPolynomial.X g ^ 2) +
      MvPolynomial.C 2 * (MvPolynomial.X g * b g) -
      (MvPolynomial.C (2 * MvPolynomial.eval (phi u.toNNReal) (b g)) * MvPolynomial.X g +
        MvPolynomial.C (2 * Z g u) * b g) +
      MvPolynomial.C (2 * Z g u * MvPolynomial.eval (phi u.toNNReal) (b g)))
  have hdR (u : ℝ) : d u = U (polD u) u := by
    simp only [U, polD, hRsum, hRadd, hRsub, hRmul, hRC, d]
  have hPoly (u : ℝ) (z : G → ℝ) (hz : z ∈ gameteSimplex 2 2) :
      MvPolynomial.eval z (polD u) ≤ 2 * L * MvPolynomial.eval z (err u) + 2 / sigma := by
    have hnoise : (∑ g : G, z g * (1 - z g)) ≤ 1 := by
      calc
        _ ≤ ∑ g : G, z g := Finset.sum_le_sum fun g _ => by nlinarith [sq_nonneg (z g)]
        _ = 1 := hz.2
    have hlip := hLip c hc piA piB i0 z (phi u.toNNReal) hz (hphi_mem _)
    have hpd : MvPolynomial.eval z (polD u) =
        2 / sigma * ∑ g : G, z g * (1 - z g) +
          2 * ∑ g : G, (z g - Z g u) *
            (MvPolynomial.eval z (b g) - MvPolynomial.eval (phi u.toNNReal) (b g)) := by
      simp only [polD, map_sum, map_add, map_sub, map_mul, map_pow, eval_C, eval_X]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro g _
      ring
    rw [hpd]
    have htwo : 0 ≤ 2 / sigma := div_nonneg (by norm_num) hs.le
    calc
      _ ≤ 2 / sigma * 1 + 2 * ((9 * c + 5) * ∑ g : G, (z g - Z g u) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hnoise htwo)
          (mul_le_mul_of_nonneg_left hlip (by norm_num))
      _ = 2 * L * MvPolynomial.eval z (err u) + 2 / sigma := by
        simp only [L, err, map_sum, map_pow, map_sub, eval_X, eval_C]
        ring
  have hde (u : ℝ) : d u ≤ 2 * L * e u + 2 / sigma := by
    rw [hdR, hErr]
    dsimp only [U, R]
    calc
      _ ≤ ∫ w : E, (2 * L * V (err u) (w (u / sigma).toNNReal) + 2 / sigma) ∂P := by
        apply integral_mono_ae (hRi (polD u) (u / sigma))
          (((hRi (err u) (u / sigma)).const_mul (2 * L)).add (integrable_const _))
        filter_upwards [hP.2.2.1] with w hw
        simpa only [Pi.add_apply, V, clampVec_of_mem (hcube (hw (u / sigma).toNNReal))] using
          hPoly u (w (u / sigma).toNNReal) (hw (u / sigma).toNNReal)
      _ = _ := by
        rw [integral_add ((hRi (err u) (u / sigma)).const_mul (2 * L))
          (integrable_const _), integral_const_mul]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
        rfl
  let J : ℝ → ℝ := fun u => Real.exp (-2 * L * u) * e u - 2 * u / sigma
  have hJc : Continuous J := by dsimp only [J]; fun_prop
  let jD : ℝ → ℝ := fun u => Real.exp (-2 * L * u) * (d u - 2 * L * e u) - 2 / sigma
  have hJd (u : ℝ) (hu : 0 < u) : HasDerivAt J (jD u) u := by
    have hx := (Real.hasDerivAt_exp (-2 * L * u)).comp u
      ((hasDerivAt_id u).const_mul (-2 * L))
    have hj := (hx.mul (hed u hu)).sub (((hasDerivAt_id u).const_mul 2).div_const sigma)
    change HasDerivAt J (Real.exp (-2 * L * u) * (-2 * L * 1) * e u +
      Real.exp (-2 * L * u) * d u - 2 * 1 / sigma) u at hj
    convert hj using 1
    dsimp only [jD]
    ring
  have hjnonpos (u : ℝ) (hu : 0 < u) : jD u ≤ 0 := by
    have hx : Real.exp (-2 * L * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h1 := mul_le_mul_of_nonneg_left (show d u - 2 * L * e u ≤ 2 / sigma by
      linarith [hde u]) (Real.exp_pos (-2 * L * u)).le
    have h2 := mul_le_mul_of_nonneg_right hx (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs.le)
    dsimp only [jD]
    nlinarith
  have hDiff : DifferentiableOn ℝ J (interior (Ici (0 : ℝ))) := by
    intro u hu
    exact (hJd u (by
      simpa only [interior_Ici, mem_Ioi] using hu)).differentiableAt.differentiableWithinAt
  have hDer : ∀ u ∈ interior (Ici (0 : ℝ)), deriv J u ≤ 0 := by
    intro u hu
    have hup : 0 < u := by simpa only [interior_Ici, mem_Ioi] using hu
    rw [(hJd u hup).deriv]
    exact hjnonpos u hup
  have hJT : Real.exp (-2 * L * (T : ℝ)) * e T ≤ 2 * (T : ℝ) / sigma := by
    have h : J (T : ℝ) - J 0 ≤ (0 : ℝ) * ((T : ℝ) - 0) :=
      (convex_Ici (0 : ℝ)).image_sub_le_mul_sub_of_deriv_le (f := J) (C := 0)
        hJc.continuousOn hDiff hDer 0 le_rfl (T : ℝ) T.2 T.2
    dsimp only [J] at h
    rw [he0] at h
    simp only [mul_zero, zero_div, sub_zero, zero_mul] at h
    linarith only [h]
  have hcancel : Real.exp (2 * L * (T : ℝ)) * Real.exp (-2 * L * (T : ℝ)) = 1 := by
    rw [show -2 * L * (T : ℝ) = -(2 * L * (T : ℝ)) by ring, Real.exp_neg]
    exact mul_inv_cancel₀ (Real.exp_ne_zero _)
  have hb : e T ≤ 2 * (T : ℝ) * Real.exp (2 * L * (T : ℝ)) / sigma := by
    have h := mul_le_mul_of_nonneg_left hJT (Real.exp_pos (2 * L * (T : ℝ))).le
    rw [← mul_assoc, hcancel, one_mul] at h
    convert h using 1
    ring
  rw [heRaw] at hb
  simpa only [Z, Real.toNNReal_coe, L] using hb

end Rhone.Diffusion
