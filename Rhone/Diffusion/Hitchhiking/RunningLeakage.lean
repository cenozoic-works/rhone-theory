/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


module

public import Rhone.Diffusion.Hitchhiking.RecombinationLeakage
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Running leakage of a founder marker background -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory MvPolynomial Filter Topology Set
open scoped NNReal BoundedContinuousFunction

set_option maxHeartbeats 800000 in

theorem twoLocus_founder_running_leakage_probability_le
    {KA KB : ℕ} {sigma rho : ℝ} (hRho : 0 ≤ rho)
    {piA : Fin KA → ℝ} {piB : Fin KB → ℝ}
    {i0 : Fin KA} {j0 : Fin KB}
    {x0 : gameteSimplex KA KB}
    {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hP : IsProbabilityMeasure P ∧
      (∀ᵐ w ∂P, w 0 = (x0 : Fin KA × Fin KB → ℝ)) ∧
      (∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ gameteSimplex KA KB) ∧
      (∀ f : MvPolynomial (Fin KA × Fin KB) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 rho piA piB i0 sigma f)) *
              h (fun j => w (r j)) ∂P) = 0))
    (hFounder : ∀ j : Fin KB, j ≠ j0 →
      (x0 : Fin KA × Fin KB → ℝ) (i0, j) = 0)
    (T : ℝ≥0) {epsilon : ℝ} (hEpsilon : 0 < epsilon) :
    P {w | ∃ s : ℝ≥0, s ≤ T ∧
      epsilon < ∑ j ∈ Finset.univ.erase j0, w s (i0, j)} ≤
      ENNReal.ofReal (rho * (T : ℝ) *
        Real.exp ((2 * |sigma| + rho) * (T : ℝ)) / (4 * epsilon)) := by
  classical
  let G := Fin KA × Fin KB
  let E := C(ℝ≥0, G → ℝ)
  let S := Finset.univ.erase j0
  let Z : (G → ℝ) → ℝ := fun x => ∑ j ∈ S, x (i0, j)
  let Y : (G → ℝ) → ℝ := fun x => ∑ j, x (i0, j)
  let M : (G → ℝ) → ℝ := fun x => ∑ j ∈ S, ∑ i, x (i, j)
  let a := |sigma| + rho
  let B : (G → ℝ) → ℝ := fun x =>
    sigma * Z x * (1 - Y x) + rho * (Y x * M x - Z x)
  let : IsProbabilityMeasure P := hP.1
  have ha : 0 ≤ a := add_nonneg (abs_nonneg _) hRho
  have hZc : Continuous Z := by dsimp only [Z]; fun_prop
  have hBc : Continuous B := by dsimp only [B, Z, Y, M]; fun_prop
  have hgeom {x : G → ℝ} (hx : x ∈ gameteSimplex KA KB) :
      0 ≤ Z x ∧ Z x ≤ 1 ∧ 0 ≤ Y x ∧ Y x ≤ 1 ∧ 0 ≤ M x := by
    have hz := Finset.sum_nonneg (s := S) (fun j _ => hx.1 (i0, j))
    have hy := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hx.1 (i0, j))
    have hm : 0 ≤ M x := Finset.sum_nonneg (s := S)
      (fun j _ => Finset.sum_nonneg (fun i _ => hx.1 (i, j)))
    have hzy : Z x ≤ Y x := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset j0 Finset.univ) (fun j _ _ => hx.1 (i0, j))
    have hy1 : Y x ≤ 1 := by
      calc
        Y x ≤ ∑ i, ∑ j, x (i, j) := Finset.single_le_sum
          (fun i _ => Finset.sum_nonneg fun j _ => hx.1 (i, j)) (Finset.mem_univ i0)
        _ = 1 := by simpa only [Fintype.sum_prod_type] using hx.2
    exact ⟨hz, hzy.trans hy1, hy, hy1, hm⟩
  have hlower {x : G → ℝ} (hx : x ∈ gameteSimplex KA KB) : -a * Z x ≤ B x := by
    obtain ⟨hz, _, hy, hy1, hm⟩ := hgeom hx
    have hs : -|sigma| * Z x ≤ sigma * Z x * (1 - Y x) := by
      have hv : 0 ≤ Z x * (1 - Y x) := mul_nonneg hz (sub_nonneg.mpr hy1)
      have h1 := mul_le_mul_of_nonneg_right (neg_abs_le sigma) hv
      have h2 := mul_nonneg (mul_nonneg (abs_nonneg sigma) hz) hy
      nlinarith
    have hr := mul_nonneg hRho (mul_nonneg hy hm)
    dsimp only [B, a]
    nlinarith
  let f : MvPolynomial G ℝ := ∑ j ∈ S, X (i0, j)
  have hef (x : G → ℝ) : MvPolynomial.eval x f = Z x := by simp [f, Z]
  have heB (x : G → ℝ) :
      MvPolynomial.eval x (twoLocusGenerator 0 0 rho piA piB i0 sigma f) = B x := by
    have hlin := map_sum (simplexDiffusionOpLin
      (twoLocusDrift 0 0 rho piA piB i0 sigma)) (fun j : Fin KB => X (i0, j)) S
    have hg : twoLocusGenerator 0 0 rho piA piB i0 sigma f =
        ∑ j ∈ S, twoLocusGenerator 0 0 rho piA piB i0 sigma (X (i0, j)) := by
      simp_rw [twoLocusGenerator_eq_simplexDiffusionOp]
      change simplexDiffusionOpLin (twoLocusDrift 0 0 rho piA piB i0 sigma)
        (∑ j ∈ S, X (i0, j)) =
          ∑ j ∈ S, simplexDiffusionOpLin (twoLocusDrift 0 0 rho piA piB i0 sigma) (X (i0, j))
      exact hlin
    rw [hg]
    have hx (j : Fin KB) : MvPolynomial.eval x
        (twoLocusGenerator 0 0 rho piA piB i0 sigma (X (i0, j))) =
        sigma * x (i0, j) * (1 - Y x) +
          rho * (Y x * (∑ i, x (i, j)) - x (i0, j)) := by
      simp [twoLocusGenerator, neutralGenerator, neutralDrift, selDrift_X,
        margA, margB, Pi.single_apply, apply_ite, Y]
      ring
    simp only [map_sum, hx, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, B, Z, M]
  obtain ⟨CB, hCB⟩ := isCompact_gameteSimplex.exists_bound_of_continuousOn hBc.continuousOn
  have hBbound (t : ℝ) : ∀ᵐ w ∂P, ‖B (w t.toNNReal)‖ ≤ CB :=
    hP.2.2.1.mono fun w hw => hCB _ (hw t.toNNReal)
  have hZbound (t : ℝ) : ∀ᵐ w ∂P, ‖Z (w t.toNNReal)‖ ≤ 1 := by
    filter_upwards [hP.2.2.1] with w hw
    have hg := hgeom (hw t.toNNReal)
    rw [Real.norm_eq_abs, abs_of_nonneg hg.1]
    exact hg.2.1
  have hintZ (t : ℝ) : Integrable (fun w : E => Z (w t.toNNReal)) P :=
    Integrable.of_bound (hZc.comp (continuous_eval_const t.toNNReal)).aestronglyMeasurable
      1 (hZbound t)
  have hweighted (s t : ℝ≥0) (hst : s ≤ t)
      (k : ℕ) (r : Fin k → ℝ≥0) (hr : ∀ j, r j ≤ s)
      (h : (Fin k → G → ℝ) →ᵇ ℝ) (hh : ∀ v, 0 ≤ h v) :
      Real.exp (a * (s : ℝ)) * (∫ w, Z (w s) * h (fun j => w (r j)) ∂P) ≤
      Real.exp (a * (t : ℝ)) * (∫ w, Z (w t) * h (fun j => w (r j)) ∂P) := by
    let H : E → ℝ := fun w => h (fun j => w (r j))
    have hHc : Continuous H := h.continuous.comp (continuous_pi fun j => continuous_eval_const _)
    have hHb (w : E) : ‖H w‖ ≤ ‖h‖ := h.norm_coe_le_norm _
    let v : ℝ → E → ℝ := fun u w => Z (w u.toNNReal) * H w
    let d : ℝ → E → ℝ := fun u w => B (w u.toNNReal) * H w
    have hv (u : ℝ) : Continuous (v u) :=
      (hZc.comp (continuous_eval_const _)).mul hHc
    have hd (u : ℝ) : Continuous (d u) :=
      (hBc.comp (continuous_eval_const _)).mul hHc
    have hvb (u : ℝ) : ∀ᵐ w ∂P, ‖v u w‖ ≤ ‖h‖ := by
      filter_upwards [hZbound u] with w hw
      change ‖Z (w u.toNNReal) * H w‖ ≤ ‖h‖
      rw [norm_mul]
      exact (mul_le_mul hw (hHb w) (norm_nonneg _) (by positivity)).trans_eq (one_mul _)
    have hdb (u : ℝ) : ∀ᵐ w ∂P, ‖d u w‖ ≤ CB * ‖h‖ := by
      filter_upwards [hBbound u] with w hw
      exact (norm_mul_le _ _).trans
        (mul_le_mul hw (hHb w) (norm_nonneg _) (le_trans (norm_nonneg _) hw))
    have hvi (u : ℝ) : Integrable (v u) P :=
      Integrable.of_bound (hv u).aestronglyMeasurable ‖h‖ (hvb u)
    have hdi (u : ℝ) : Integrable (d u) P :=
      Integrable.of_bound (hd u).aestronglyMeasurable (CB * ‖h‖) (hdb u)
    let m : ℝ → ℝ := fun u => ∫ w, v u w ∂P
    let D : ℝ → ℝ := fun u => ∫ w, d u w ∂P
    have hmc : Continuous m := continuous_of_dominated (fun u => (hv u).aestronglyMeasurable)
      hvb (integrable_const ‖h‖) (Eventually.of_forall fun w =>
        ((hZc.comp (w.continuous.comp continuous_real_toNNReal)).mul continuous_const))
    have hDc : Continuous D := continuous_of_dominated (fun u => (hd u).aestronglyMeasurable)
      hdb (integrable_const (CB * ‖h‖)) (Eventually.of_forall fun w =>
        ((hBc.comp (w.continuous.comp continuous_real_toNNReal)).mul continuous_const))
    have hEq (u : ℝ) (hu : (s : ℝ) ≤ u) : m u = m s + ∫ z in (s : ℝ)..u, D z := by
      have hu0 : 0 ≤ u := s.coe_nonneg.trans hu
      let F : E → ℝ := fun w => ∫ z in (s : ℝ)..u, d z w
      have hj : Continuous (Function.uncurry d) := by
        change Continuous (fun z : ℝ × E => B (z.2 z.1.toNNReal) * H z.2)
        exact (hBc.comp (continuous_eval.comp
          (continuous_snd.prodMk (continuous_real_toNNReal.comp continuous_fst)))).mul
          (hHc.comp continuous_snd)
      have : IsFiniteMeasure (volume.restrict (uIoc (s : ℝ) u)) := by
        rw [uIoc_of_le hu]; infer_instance
      have hp : Integrable (Function.uncurry d)
          ((volume.restrict (uIoc (s : ℝ) u)).prod P) :=
        Integrable.of_bound hj.aestronglyMeasurable (CB * ‖h‖)
          ((Measure.ae_prod_iff_ae_ae
            (isClosed_le hj.norm continuous_const).measurableSet).2
            (Eventually.of_forall hdb))
      have hFi : Integrable F P := by
        simpa only [F, intervalIntegral.integral_of_le hu, uIoc_of_le hu, Function.uncurry]
          using hp.integral_prod_right
      have hswap := intervalIntegral_integral_swap hp
      have hm := hP.2.2.2 f s u.toNNReal
        (by rw [← Real.toNNReal_coe (r := s)]; exact Real.toNNReal_monotone hu) k r hr h
      simp only [hef, heB, Real.coe_toNNReal _ hu0] at hm
      have hw (w : E) :
          (Z (w u.toNNReal) - Z (w s) - ∫ z in (s : ℝ)..u, B (w z.toNNReal)) * H w =
          v u w - v s w - F w := by
        simp only [v, F, d, Real.toNNReal_coe, intervalIntegral.integral_mul_const]
        ring
      have hraw : (∫ w, v u w - v s w - F w ∂P) = 0 := by
        simpa only [← hw, H] using hm
      have hi1 := integral_sub ((hvi u).sub (hvi s)) hFi
      have hi2 := integral_sub (hvi u) (hvi s)
      change (∫ w, v u w - v s w - F w ∂P) =
        (∫ w, v u w - v s w ∂P) - ∫ w, F w ∂P at hi1
      change (∫ w, v u w - v s w ∂P) = m u - m s at hi2
      rw [hi1, hi2] at hraw
      change (∫ z in (s : ℝ)..u, D z) = ∫ w, F w ∂P at hswap
      linarith
    have hder (u : ℝ) (hu : (s : ℝ) < u) : HasDerivAt m (D u) u := by
      have he := ((hDc.integral_hasStrictDerivAt s u).hasDerivAt.const_add (m s))
      apply he.congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds hu] with z hz
      exact hEq z hz.le
    have hpos (u : ℝ) : 0 ≤ a * m u + D u := by
      have hdle : -a * m u ≤ D u := by
        rw [← integral_const_mul]
        apply integral_mono_ae ((hvi u).const_mul (-a)) (hdi u)
        filter_upwards [hP.2.2.1] with w hw
        change -a * (Z (w u.toNNReal) * H w) ≤ B (w u.toNNReal) * H w
        nlinarith [mul_le_mul_of_nonneg_right (hlower (hw u.toNNReal)) (hh (fun j => w (r j)))]
      linarith
    let F : ℝ → ℝ := fun u => Real.exp (a * u) * m u
    have hFd (u : ℝ) (hu : (s : ℝ) < u) :
        HasDerivAt F (Real.exp (a * u) * (a * m u + D u)) u := by
      convert (((hasDerivAt_id u).const_mul a).exp.mul (hder u hu)) using 1 <;>
        first | rfl | (simp only [id_eq]; ring)
    have hmono : MonotoneOn F (Icc (s : ℝ) t) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hmc).continuousOn
        (fun u hu => (hFd u ((by simpa only [interior_Icc, mem_Ioo] using hu :
          (s : ℝ) < u ∧ u < t).1)).hasDerivWithinAt)
        (fun u _ => mul_nonneg (Real.exp_pos _).le (hpos u))
    simpa only [F, m, v, Real.toNNReal_coe, H] using
      hmono ⟨le_rfl, by exact_mod_cast hst⟩ ⟨by exact_mod_cast hst, le_rfl⟩
        (by exact_mod_cast hst)
  have hfinite (I : Finset ℝ≥0) (hI : ∀ t ∈ I, t ≤ T)
      (delta : ℝ) (hdelta : 0 < delta) :
      epsilon * (∫ w : E, 1 - ∏ t ∈ I,
        (1 - min (max ((Z (w t) - epsilon) / delta) 0) 1) ∂P) ≤
        Real.exp (a * (T : ℝ)) * (∫ w : E, Z (w T) ∂P) := by
    let q : ℝ → ℝ := fun z => min (max ((z - epsilon) / delta) 0) 1
    have hq0 (z : ℝ) : 0 ≤ q z := le_min (le_max_right _ _) zero_le_one
    have hq1 (z : ℝ) : q z ≤ 1 := min_le_right _ _
    have hqc : Continuous q := by dsimp only [q]; fun_prop
    have hqsoft (z : ℝ) : epsilon * q z ≤ z * q z := by
      by_cases hz : epsilon ≤ z
      · exact mul_le_mul_of_nonneg_right hz (hq0 z)
      · have hqz : q z = 0 := by
          simp only [q, max_eq_right (div_nonpos_of_nonpos_of_nonneg
            (sub_nonpos.mpr (not_le.mp hz).le) hdelta.le), min_eq_left zero_le_one]
        simp only [hqz, mul_zero, le_refl]
    let W : (I → G → ℝ) → I → ℝ := fun v i =>
      q (Z (v i)) * ∏ j ∈ Finset.univ.filter (fun j : I => j < i), (1 - q (Z (v j)))
    let H : I → E → ℝ := fun i w => W (fun j => w j) i
    have hW (v : I → G → ℝ) (i : I) : W v i ∈ Icc (0 : ℝ) 1 := by
      have hp0 : 0 ≤ ∏ j ∈ Finset.univ.filter (fun j : I => j < i),
          (1 - q (Z (v j))) := Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hq1 _)
      have hp1 : (∏ j ∈ Finset.univ.filter (fun j : I => j < i),
          (1 - q (Z (v j)))) ≤ 1 := Finset.prod_le_one₀
        (fun j _ => sub_nonneg.mpr (hq1 _)) (fun j _ => sub_le_self _ (hq0 _))
      exact ⟨mul_nonneg (hq0 _) hp0,
        (mul_le_mul (hq1 _) hp1 hp0 zero_le_one).trans_eq (one_mul 1)⟩
    have hWc (i : I) : Continuous (fun v : I → G → ℝ => W v i) := by
      exact ((hqc.comp hZc).comp (continuous_apply i)).mul
        (continuous_finsetProd _ fun j _ =>
          continuous_const.sub ((hqc.comp hZc).comp (continuous_apply j)))
    have hHc (i : I) : Continuous (H i) :=
      (hWc i).comp (continuous_pi fun j => continuous_eval_const _)
    have hHi (i : I) : Integrable (H i) P := Integrable.of_bound
      (hHc i).aestronglyMeasurable 1 (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hW (fun j => w j) i).1]
        exact (hW (fun j => w j) i).2)
    have hZHi (i : I) (t : ℝ≥0) : Integrable (fun w : E => Z (w t) * H i w) P := by
      apply Integrable.of_bound
        (((hZc.comp (continuous_eval_const t)).mul (hHc i)).aestronglyMeasurable) 1
      filter_upwards [hP.2.2.1] with w hw
      have hz := hgeom (hw t)
      change ‖Z (w t) * H i w‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hz.1 (hW (fun j => w j) i).1)]
      exact (mul_le_mul hz.2.1 (hW (fun j => w j) i).2 (hW (fun j => w j) i).1 zero_le_one).trans_eq
        (one_mul 1)
    have hsum (w : E) : ∑ i : I, H i w = 1 - ∏ i : I, (1 - q (Z (w i))) := by
      have hp := Finset.prod_add_ordered' (Finset.univ : Finset I)
        (fun i => 1 - q (Z (w i))) (fun i => q (Z (w i)))
      simp only [sub_add_cancel, Finset.prod_const_one, mul_one] at hp
      dsimp only [H, W]
      linarith
    have hsum0 (w : E) : 0 ≤ ∑ i : I, H i w :=
      Finset.sum_nonneg fun i _ => (hW (fun j => w j) i).1
    have hsum1 (w : E) : (∑ i : I, H i w) ≤ 1 := by
      rw [hsum]
      exact sub_le_self _ (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hq1 _))
    have hineq (i : I) : epsilon * (∫ w, H i w ∂P) ≤
        Real.exp (a * (T : ℝ)) * (∫ w : E, Z (w T) * H i w ∂P) := by
      let e := Fintype.equivFin I
      let r : Fin (Fintype.card I) → ℝ≥0 := fun k => min (e.symm k : ℝ≥0) i
      have hvc : Continuous (fun v : Fin (Fintype.card I) → G → ℝ =>
          fun j : I => v (e j)) := continuous_pi fun j => continuous_apply (e j)
      let b : (Fin (Fintype.card I) → G → ℝ) →ᵇ ℝ :=
        BoundedContinuousFunction.ofNormedAddCommGroup
          (fun v => W (fun j => v (e j)) i)
          ((hWc i).comp hvc) 1
          (fun v => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hW (fun j => v (e j)) i).1]
            exact (hW (fun j => v (e j)) i).2)
      have hb0 (v) : 0 ≤ b v := (hW (fun j => v (e j)) i).1
      have hrep (w : E) : b (fun k => w (r k)) = H i w := by
        change W (fun j => w (r (e j))) i = H i w
        have hre (j : I) : r (e j) = min (j : ℝ≥0) (i : ℝ≥0) := by
          dsimp only [r]
          rw [e.symm_apply_apply]
        simp_rw [hre]
        dsimp only [W, H]
        rw [min_self]
        congr 1
        apply Finset.prod_congr rfl
        intro j hj
        rw [min_eq_left (show (j : ℝ≥0) ≤ i from (Finset.mem_filter.mp hj).2.le)]
      have hweightedI := hweighted i T (hI i i.property) (Fintype.card I) r
        (fun k => min_le_right _ _) b hb0
      simp_rw [hrep] at hweightedI
      have hbase : epsilon * (∫ w, H i w ∂P) ≤ ∫ w : E, Z (w i) * H i w ∂P := by
        rw [← integral_const_mul]
        apply integral_mono_ae ((hHi i).const_mul epsilon) (hZHi i i)
        exact Eventually.of_forall fun w => by
          change epsilon * (q (Z (w i)) * _) ≤ Z (w i) * (q (Z (w i)) * _)
          have hp : 0 ≤ ∏ j ∈ Finset.univ.filter (fun j : I => j < i),
              (1 - q (Z (w j))) := Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hq1 _)
          have he := mul_le_mul_of_nonneg_right (hqsoft (Z (w i))) hp
          simpa only [mul_assoc] using he
      have hn : 0 ≤ ∫ w : E, Z (w i) * H i w ∂P := integral_nonneg_of_ae (by
        filter_upwards [hP.2.2.1] with w hw
        exact mul_nonneg (hgeom (hw i)).1 (hW (fun j => w j) i).1)
      exact hbase.trans ((le_mul_of_one_le_left hn (Real.one_le_exp_iff.mpr
        (mul_nonneg ha i.val.coe_nonneg))).trans hweightedI)
    have hsumineq := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hineq i)
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hsumineq
    have hleft : (∑ i : I, ∫ w, H i w ∂P) = ∫ w, ∑ i : I, H i w ∂P :=
      (integral_finsetSum _ (fun i _ => hHi i)).symm
    have hright : (∑ i : I, ∫ w : E, Z (w T) * H i w ∂P) =
        ∫ w : E, Z (w T) * (∑ i : I, H i w) ∂P := by
      rw [← integral_finsetSum _ (fun i _ => hZHi i T)]
      simp only [Finset.mul_sum]
    rw [hleft, hright] at hsumineq
    have hmono : (∫ w : E, Z (w T) * (∑ i : I, H i w) ∂P) ≤ ∫ w : E, Z (w T) ∂P := by
      have hi : Integrable (fun w : E => Z (w T) * (∑ i : I, H i w)) P := by
        simpa only [Finset.mul_sum] using integrable_finsetSum Finset.univ (fun i _ => hZHi i T)
      apply integral_mono_ae hi (by simpa only [Real.toNNReal_coe] using hintZ T)
      filter_upwards [hP.2.2.1] with w hw
      exact mul_le_of_le_one_right (hgeom (hw T)).1 (hsum1 w)
    have heq (w : E) : (∑ i : I, H i w) =
        1 - ∏ t ∈ I, (1 - q (Z (w t))) := by
      rw [hsum]
      congr 1
      exact (Finset.prod_subtype I (fun _ => Iff.rfl)
        (fun t : ℝ≥0 => 1 - q (Z (w t)))).symm
    simpa only [heq, q] using hsumineq.trans
      (mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le)
  let : Nonempty (Icc (0 : ℝ≥0) T) := ⟨⟨0, bot_le, bot_le⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (Icc (0 : ℝ≥0) T)
  let A : Set E := {w | ∃ t : ℝ≥0, t ≤ T ∧ epsilon < Z (w t)}
  have hAeq : A = {w | ∃ n : ℕ, epsilon < Z (w (u n))} := by
    ext w
    constructor
    · rintro ⟨t, ht, hz⟩
      have hop : IsOpen {z : Icc (0 : ℝ≥0) T | epsilon < Z (w z)} :=
        isOpen_lt continuous_const ((hZc.comp w.continuous).comp continuous_subtype_val)
      obtain ⟨n, hn⟩ := hu.exists_mem_open hop ⟨⟨t, bot_le, ht⟩, hz⟩
      exact ⟨n, hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨u n, (u n).property.2, hn⟩
  have hAm : MeasurableSet A := by
    rw [hAeq]
    have he : {w : E | ∃ n : ℕ, epsilon < Z (w (u n))} =
        ⋃ n : ℕ, {w : E | epsilon < Z (w (u n))} := by ext w; simp
    rw [he]
    apply MeasurableSet.iUnion
    intro n
    have hc : Continuous (fun w : E => Z (w (u n))) :=
      hZc.comp (continuous_eval_const (u n : ℝ≥0))
    exact (isOpen_lt (continuous_const : Continuous (fun _ : E => epsilon)) hc).measurableSet
  let I : ℕ → Finset ℝ≥0 := fun n => (Finset.range (n + 1)).image (fun j => (u j : ℝ≥0))
  let delta : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let F : ℕ → E → ℝ := fun n w => 1 - ∏ t ∈ I n,
    (1 - min (max ((Z (w t) - epsilon) / delta n) 0) 1)
  have hdp (n : ℕ) : 0 < delta n := by dsimp only [delta]; positivity
  have hF01 (n : ℕ) (w : E) : F n w ∈ Icc (0 : ℝ) 1 := by
    have hp0 : 0 ≤ ∏ t ∈ I n,
        (1 - min (max ((Z (w t) - epsilon) / delta n) 0) 1) :=
      Finset.prod_nonneg fun t _ => sub_nonneg.mpr (min_le_right _ _)
    have hp1 : (∏ t ∈ I n,
        (1 - min (max ((Z (w t) - epsilon) / delta n) 0) 1)) ≤ 1 :=
      Finset.prod_le_one₀ (fun t _ => sub_nonneg.mpr (min_le_right _ _))
        (fun t _ => sub_le_self _ (le_min (le_max_right _ _) zero_le_one))
    exact ⟨sub_nonneg.mpr hp1, sub_le_self _ hp0⟩
  have hFc (n : ℕ) : Continuous (F n) := by dsimp only [F]; fun_prop
  have hFbound (n : ℕ) : ∀ᵐ w ∂P, ‖F n w‖ ≤ 1 := Eventually.of_forall fun w => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hF01 n w).1]
    exact (hF01 n w).2
  have hconv (w : E) : Tendsto (fun n => F n w) atTop (𝓝 (A.indicator (fun _ => (1 : ℝ)) w)) := by
    by_cases hw : w ∈ A
    · rw [Set.indicator_of_mem hw]
      obtain ⟨j, hj⟩ := (Set.ext_iff.mp hAeq w).mp hw
      have hdelta : Tendsto delta atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
      have he := hdelta.eventually (gt_mem_nhds (sub_pos.mpr hj))
      apply tendsto_const_nhds.congr'
      filter_upwards [he, eventually_ge_atTop j] with n hn hjn
      have hmem : (u j : ℝ≥0) ∈ I n := Finset.mem_image.mpr
        ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
      have hq : min (max ((Z (w (u j)) - epsilon) / delta n) 0) 1 = 1 :=
        min_eq_right ((le_div_iff₀ (hdp n)).mpr (by linarith) |>.trans (le_max_left _ _))
      have hp : (∏ t ∈ I n,
          (1 - min (max ((Z (w t) - epsilon) / delta n) 0) 1)) = 0 :=
        Finset.prod_eq_zero_iff.mpr ⟨u j, hmem, by rw [hq]; exact sub_self 1⟩
      simp only [F, hp, sub_zero]
    · rw [Set.indicator_of_notMem hw]
      have hall (n : ℕ) : F n w = 0 := by
        dsimp only [F]
        have hq (t : ℝ≥0) (ht : t ∈ I n) :
            min (max ((Z (w t) - epsilon) / delta n) 0) 1 = 0 := by
          have htT : t ≤ T := by
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
            exact (u j).property.2
          have hz : Z (w t) ≤ epsilon := le_of_not_gt fun hz => hw ⟨t, htT, hz⟩
          rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) (hdp n).le)]
          exact min_eq_left zero_le_one
        have hp : (∏ t ∈ I n,
            (1 - min (max ((Z (w t) - epsilon) / delta n) 0) 1)) = 1 := by
          apply Finset.prod_eq_one
          intro t ht
          rw [hq t ht, sub_zero]
        rw [hp, sub_self]
      simpa only [hall] using tendsto_const_nhds
  have hlim := tendsto_integral_of_dominated_convergence (μ := P) (fun _ : E => (1 : ℝ))
    (fun n => (hFc n).aestronglyMeasurable) (integrable_const 1) hFbound
    (Eventually.of_forall hconv)
  have hbound (n : ℕ) : epsilon * (∫ w, F n w ∂P) ≤
      Real.exp (a * (T : ℝ)) * (∫ w : E, Z (w T) ∂P) :=
    hfinite (I n) (fun t ht => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
      exact (u j).property.2) (delta n) (hdp n)
  have hmass : epsilon * P.real A ≤
      Real.exp (a * (T : ℝ)) * (∫ w : E, Z (w T) ∂P) := by
    have hl := le_of_tendsto (hlim.const_mul epsilon) (Eventually.of_forall hbound)
    have hi := integral_indicator_const (μ := P) (1 : ℝ) hAm
    change (∫ w, A.indicator (fun _ => (1 : ℝ)) w ∂P) = P.real A * 1 at hi
    rw [mul_one] at hi
    rw [hi] at hl
    exact hl
  have hexp : Real.exp (a * (T : ℝ)) * (∫ w : E, Z (w T) ∂P) ≤
      rho * (T : ℝ) * Real.exp ((2 * |sigma| + rho) * (T : ℝ)) / 4 := by
    have he := mul_le_mul_of_nonneg_left
      (twoLocus_founder_leakage_expectation_le hRho hP hFounder T) (Real.exp_pos (a * (T : ℝ))).le
    calc
      _ ≤ Real.exp (a * (T : ℝ)) *
          (rho * (T : ℝ) * Real.exp (|sigma| * (T : ℝ)) / 4) := he
      _ = (rho * (T : ℝ) / 4) *
          (Real.exp (a * (T : ℝ)) * Real.exp (|sigma| * (T : ℝ))) := by ring
      _ = (rho * (T : ℝ) / 4) *
          Real.exp ((2 * |sigma| + rho) * (T : ℝ)) := by
        rw [← Real.exp_add]
        congr 2
        dsimp only [a]
        ring
      _ = _ := by ring
  have hreal : P.real A ≤ rho * (T : ℝ) *
      Real.exp ((2 * |sigma| + rho) * (T : ℝ)) / (4 * epsilon) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * epsilon)).mpr
    nlinarith [hmass.trans hexp]
  apply (ENNReal.toReal_le_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (by positivity)]
  exact hreal

end Rhone.Diffusion
