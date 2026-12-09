/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.Boundary.FirstBoundaryTime
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Data.Finset.Max
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Bounded first exit without absorption -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction

theorem cylinder_martingale_integral_bounded_firstExit
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsProbabilityMeasure P)
    (S : C(ℝ≥0, ℝ) → ℝ≥0 → ℝ)
    (hS : Continuous (Function.uncurry S))
    (l u : ℝ) (hlu : l < u) (T : ℝ≥0) (a K : ℝ)
    (hInside : ∀ᵐ w ∂P, w 0 ∈ Set.Icc l u)
    (hBound : ∀ᵐ w ∂P, ∀ t : ℝ≥0, t ≤ T → |S w t| ≤ K)
    (hStart : ∀ᵐ w ∂P, S w 0 = a)
    (hMart : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      ∀ k : ℕ, ∀ r : Fin k → ℝ≥0, (∀ j, r j ≤ s) →
      ∀ h : (Fin k → ℝ) →ᵇ ℝ,
        (∫ w, (S w t - S w s) * h (fun j => w (r j)) ∂P) = 0) :
    let tauT : C(ℝ≥0, ℝ) → ℝ≥0 := fun w =>
      (min (wfFirstBoundaryTime
        (⟨fun t : ℝ≥0 => (w t - l) / (u - l), by fun_prop⟩ : C(ℝ≥0, ℝ)))
        (T : ℝ≥0∞)).toNNReal
    Integrable (fun w => S w (tauT w)) P ∧
      (∫ w, S w (tauT w) ∂P) = a := by
  classical
  let E := C(ℝ≥0, ℝ)
  let : IsProbabilityMeasure P := hP
  let U : E → ℝ≥0 → ℝ := fun w t => S w (min t T)
  have hUc : Continuous (Function.uncurry U) :=
    hS.comp (continuous_fst.prodMk (continuous_snd.min continuous_const))
  have hUb : ∀ᵐ w ∂P, ∀ t : ℝ≥0, |U w t| ≤ K := by
    filter_upwards [hBound] with w hw t
    exact hw _ (min_le_right _ _)
  have hUmart : ∀ s t : ℝ≥0, s ≤ t →
      ∀ k : ℕ, ∀ r : Fin k → ℝ≥0, (∀ j, r j ≤ s) →
      ∀ h : (Fin k → ℝ) →ᵇ ℝ,
        (∫ w, (U w t - U w s) * h (fun j => w (r j)) ∂P) = 0 := by
    intro s t hst k r hr h
    by_cases hs : T ≤ s
    · simp only [U, min_eq_right hs, min_eq_right (hs.trans hst), sub_self, zero_mul,
        integral_zero]
    · have hsT : s ≤ T := (lt_of_not_ge hs).le
      simpa only [U, min_eq_left hsT] using
        hMart s (min t T) (le_min hst hsT) (min_le_right _ _) k r hr h
  have hK : 0 ≤ K := by
    obtain ⟨w, hw⟩ := hUb.exists
    exact (abs_nonneg (U w 0)).trans (hw 0)
  have hInt (t : ℝ≥0) : Integrable (fun w : E => U w t) P := by
    refine Integrable.of_bound
      (hUc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable K ?_
    filter_upwards [hUb] with w hw
    simpa only [Real.norm_eq_abs] using hw t
  have hstartE : (∫ w : E, U w 0 ∂P) = a := by
    have hz : (fun w : E => U w 0) =ᵐ[P] fun _ => a := by
      filter_upwards [hStart] with w hw
      simpa only [U, min_eq_left (zero_le : (0:ℝ≥0) ≤ T)] using hw
    rw [integral_congr_ae hz]
    simp
  let Y : ℝ → ℝ := id
  have hY : Continuous Y := continuous_id
  let Vsoft : (ℝ → ℝ) → Finset ℝ≥0 → ℝ≥0 → E → ℝ := fun q J t w =>
    (∑ v ∈ J, U w v * (q (w v) *
      ∏ j ∈ J.filter (fun j => j < v), (1-q (w j)))) +
      U w t * ∏ j ∈ J, (1-q (w j))
  have hGrid (q : ℝ → ℝ) (hqc : Continuous q)
      (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∀ y, q y ≤ 1) :
      ∀ J : Finset ℝ≥0, ∀ t : ℝ≥0, (∀ v ∈ J, v ≤ t) →
        (∫ w : E, Vsoft q J t w ∂P) = a := by
    let B : Finset ℝ≥0 → E → ℝ := fun J w => ∏ t ∈ J, (1 - q (Y (w t)))
    have hB01 (J : Finset ℝ≥0) (w : E) : B J w ∈ Icc (0 : ℝ) 1 :=
      ⟨Finset.prod_nonneg fun t _ => sub_nonneg.mpr (hq1 _),
        Finset.prod_le_one₀ (fun t _ => sub_nonneg.mpr (hq1 _))
          (fun t _ => sub_le_self _ (hq0 _))⟩
    have hBc (J : Finset ℝ≥0) : Continuous (B J) :=
      continuous_finsetProd _ fun t _ => continuous_const.sub
        ((hqc).comp (hY.comp (continuous_eval_const t)))
    have hBb (J : Finset ℝ≥0) : ∀ᵐ w ∂P, ‖B J w‖ ≤ 1 :=
      Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hB01 J w).1]
        exact (hB01 J w).2
    have hSBi (J : Finset ℝ≥0) (t : ℝ≥0) :
        Integrable (fun w : E => U w t * B J w) P :=
      (hInt t).mul_bdd (hBc J).aestronglyMeasurable (hBb J)
    have hMartB (J : Finset ℝ≥0) (s t : ℝ≥0) (hst : s ≤ t)
        (hJ : ∀ j ∈ J, j ≤ s) :
        (∫ w : E, (U w t - U w s) * B J w ∂P) = 0 := by
      let e := Fintype.equivFin J
      let r : Fin (Fintype.card J) → ℝ≥0 := fun k => e.symm k
      let b : (Fin (Fintype.card J) → ℝ) → ℝ := fun v =>
        ∏ j : J, (1 - q (Y (v (e j))))
      have hb01 (v) : b v ∈ Icc (0 : ℝ) 1 :=
        ⟨Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hq1 _),
          Finset.prod_le_one₀ (fun j _ => sub_nonneg.mpr (hq1 _))
            (fun j _ => sub_le_self _ (hq0 _))⟩
      have hbc : Continuous b := continuous_finsetProd _ fun j _ =>
        continuous_const.sub ((hqc).comp (hY.comp (continuous_apply (e j))))
      let h : (Fin (Fintype.card J) → ℝ) →ᵇ ℝ :=
        BoundedContinuousFunction.ofNormedAddCommGroup b hbc 1 (fun v => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hb01 v).1]
          exact (hb01 v).2)
      have hrep (w : E) : h (fun k => w (r k)) = B J w := by
        change (∏ j : J, (1 - q (Y (w (r (e j)))))) = B J w
        have hr (j : J) : r (e j) = j := by dsimp only [r]; rw [e.symm_apply_apply]
        simp_rw [hr]
        exact (Finset.prod_subtype J (fun _ => Iff.rfl)
          (fun t : ℝ≥0 => 1 - q (Y (w t)))).symm
      have he := hUmart s t hst (Fintype.card J) r
        (fun k => hJ _ (e.symm k).property) h
      simpa only [hrep] using he
    let H : Finset ℝ≥0 → ℝ≥0 → E → ℝ := fun J t w =>
      q (Y (w t)) * B (J.filter (fun s => s < t)) w
    have hH01 (J : Finset ℝ≥0) (t : ℝ≥0) (w : E) : H J t w ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (hq0 _) (hB01 _ w).1,
        (mul_le_mul (hq1 _) (hB01 _ w).2 (hB01 _ w).1 zero_le_one).trans_eq (one_mul 1)⟩
    have hHc (J : Finset ℝ≥0) (t : ℝ≥0) : Continuous (H J t) :=
      ((hqc).comp (hY.comp (continuous_eval_const t))).mul (hBc _)
    have hSHi (J : Finset ℝ≥0) (t : ℝ≥0) :
        Integrable (fun w : E => U w t * H J t w) P :=
      (hInt t).mul_bdd (hHc J t).aestronglyMeasurable (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hH01 J t w).1]
        exact (hH01 J t w).2)
    let V : Finset ℝ≥0 → ℝ≥0 → E → ℝ := fun J T w =>
      (∑ t ∈ J, U w t * H J t w) + U w T * B J w
    have hVi (J : Finset ℝ≥0) (T : ℝ≥0) : Integrable (V J T) P :=
      (integrable_finsetSum J (fun t _ => hSHi J t)).add (hSBi J T)
    have hVeq : ∀ J : Finset ℝ≥0, ∀ T : ℝ≥0, (∀ t ∈ J, t ≤ T) →
        (∫ w : E, V J T w ∂P) = a := by
      intro J
      induction J using Finset.induction_on_max with
      | empty =>
        intro T _
        have he := hMartB ∅ 0 T zero_le (fun _ ht => by simp at ht)
        simp only [B, Finset.prod_empty, mul_one] at he
        rw [integral_sub (hInt T) (hInt 0), hstartE] at he
        simpa only [V, B, Finset.sum_empty, Finset.prod_empty, zero_add, mul_one] using
          (show (∫ w : E, U w T ∂P) = a by linarith)
      | insert t J hlt ih =>
        intro T hJT
        have htJ : t ∉ J := fun ht => (lt_irrefl t) (hlt t ht)
        have htT : t ≤ T := hJT t (Finset.mem_insert_self t J)
        have hbefore : ∀ j ∈ J, j ≤ t := fun j hj => (hlt j hj).le
        have he := hMartB (insert t J) t T htT (fun j hj => by
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact le_rfl
          · exact hbefore j hj)
        have hinsert (w : E) : V (insert t J) T w =
            V J t w + (U w T - U w t) * B (insert t J) w := by
          have hBt : B (insert t J) w = (1 - q (Y (w t))) * B J w := by
            dsimp only [B]
            rw [Finset.prod_insert htJ]
          have hHt : H (insert t J) t w = q (Y (w t)) * B J w := by
            have hfilter : (insert t J).filter (fun j => j < t) = J := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hj, h⟩
                · exact (lt_irrefl _ h).elim
                · exact hj
              · intro hj
                exact ⟨Or.inr hj, hlt j hj⟩
            simp only [H, hfilter]
          have hHs (j : ℝ≥0) (hj : j ∈ J) : H (insert t J) j w = H J j w := by
            have hfilter : (insert t J).filter (fun s => s < j) = J.filter (fun s => s < j) := by
              rw [Finset.filter_insert]
              simp only [not_lt.mpr (hlt j hj).le, ite_false]
            simp only [H, hfilter]
          have hsum : (∑ j ∈ J, U w j * H (insert t J) j w) =
              ∑ j ∈ J, U w j * H J j w :=
            Finset.sum_congr rfl fun j hj => by rw [hHs j hj]
          dsimp only [V]
          rw [Finset.sum_insert htJ, hsum, hHt, hBt]
          ring
        have hii : Integrable (fun w : E => (U w T - U w t) * B (insert t J) w) P :=
          ((hInt T).sub (hInt t)).mul_bdd (hBc _).aestronglyMeasurable (hBb _)
        have hsum := integral_add (hVi J t) hii
        change (∫ w : E, V J t w + (U w T - U w t) * B (insert t J) w ∂P) =
          (∫ w : E, V J t w ∂P) +
            ∫ w : E, (U w T - U w t) * B (insert t J) w ∂P at hsum
        rw [integral_congr_ae (Eventually.of_forall hinsert), hsum]
        rw [he, add_zero]
        exact ih t hbefore
    exact hVeq
  have hUtime (t : ℝ≥0) : Continuous (fun w : E => U w t) :=
    hUc.comp (continuous_id.prodMk continuous_const)
  have hVcont (q : ℝ → ℝ) (hqc : Continuous q) (J : Finset ℝ≥0) (t : ℝ≥0) :
      Continuous (Vsoft q J t) := by
    dsimp only [Vsoft]
    fun_prop
  have hVbound (q : ℝ → ℝ) (hq0 : ∀ z, 0 ≤ q z) (hq1 : ∀ z, q z ≤ 1) :
      ∀ᵐ w ∂P, ∀ J : Finset ℝ≥0, ∀ t : ℝ≥0, |Vsoft q J t w| ≤ K := by
    filter_upwards [hUb] with w hw J t
    let B : ℝ := ∏ j ∈ J, (1-q (w j))
    let H : ℝ≥0 → ℝ := fun v => q (w v)*∏ j ∈ J.filter (fun j => j < v), (1-q (w j))
    have hB0 : 0 ≤ B := Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hq1 _)
    have hH0 (v : ℝ≥0) : 0 ≤ H v := mul_nonneg (hq0 _)
      (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hq1 _))
    have hs : (∑ v ∈ J, H v) + B = 1 := by
      have hh := Finset.prod_add_ordered' J (fun v => 1-q (w v)) (fun v => q (w v))
      simp only [sub_add_cancel, Finset.prod_const_one, mul_one] at hh
      dsimp only [H, B]
      linarith
    change |(∑ v ∈ J, U w v*H v) + U w t*B| ≤ K
    rw [abs_le]
    constructor
    · calc
        -K = (∑ v ∈ J, (-K)*H v) + (-K)*B := by
          rw [← Finset.mul_sum, ← mul_add, hs, mul_one]
        _ ≤ _ := add_le_add (Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_right (abs_le.mp (hw v)).1 (hH0 v))
            (mul_le_mul_of_nonneg_right (abs_le.mp (hw t)).1 hB0)
    · calc
        _ ≤ (∑ v ∈ J, K*H v) + K*B := add_le_add (Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_right (abs_le.mp (hw v)).2 (hH0 v))
            (mul_le_mul_of_nonneg_right (abs_le.mp (hw t)).2 hB0)
        _ = K := by rw [← Finset.mul_sum, ← mul_add, hs, mul_one]
  let stop : ℝ → ℝ → Finset ℝ≥0 → ℝ≥0 → E → ℝ≥0 := fun L R J t w =>
    if hb : (J.filter (fun v => w v ∉ Ioo L R)).Nonempty then
      (J.filter (fun v => w v ∉ Ioo L R)).min' hb else t
  have hStopLe (L R : ℝ) (J : Finset ℝ≥0) (t : ℝ≥0)
      (hJ : ∀ v ∈ J, v ≤ t) (w : E) : stop L R J t w ≤ t := by
    dsimp only [stop]
    split_ifs with hb
    · exact hJ _ (Finset.mem_filter.mp (Finset.min'_mem _ hb)).1
    · exact le_rfl
  have hStopGrid (L R : ℝ) (J : Finset ℝ≥0) (t : ℝ≥0)
      (hJ : ∀ v ∈ J, v ≤ t) :
      Integrable (fun w : E => U w (stop L R J t w)) P ∧
        (∫ w : E, U w (stop L R J t w) ∂P) = a := by
    let hard : ℝ → ℝ := fun z => if z ∈ Ioo L R then 0 else 1
    have hval (w : E) : Vsoft hard J t w = U w (stop L R J t w) := by
      let bad := J.filter (fun v => w v ∉ Ioo L R)
      by_cases hb : bad.Nonempty
      · let m := bad.min' hb
        have hm : m ∈ bad := Finset.min'_mem bad hb
        have hmJ : m ∈ J := (Finset.mem_filter.mp hm).1
        have hmout : w m ∉ Ioo L R := (Finset.mem_filter.mp hm).2
        have hmin (j : ℝ≥0) (hj : j ∈ bad) : m ≤ j := Finset.min'_le bad j hj
        have hbefore (j : ℝ≥0) (hj : j ∈ J) (hjm : j < m) : w j ∈ Ioo L R := by
          by_contra hh
          exact (not_le_of_gt hjm) (hmin j (Finset.mem_filter.mpr ⟨hj, hh⟩))
        have hp : (∏ j ∈ J.filter (fun j => j < m), (1-hard (w j))) = 1 := by
          apply Finset.prod_eq_one
          intro j hj
          have hj' := Finset.mem_filter.mp hj
          simp only [hard, ite_eq_left (hbefore j hj'.1 hj'.2), sub_zero]
        have hzero : (∏ j ∈ J, (1-hard (w j))) = 0 := by
          apply Finset.prod_eq_zero hmJ
          simp only [hard, ite_eq_right hmout, sub_self]
        have hs : (∑ v ∈ J, U w v * (hard (w v) *
            ∏ j ∈ J.filter (fun j => j < v), (1-hard (w j)))) = U w m := by
          rw [Finset.sum_eq_single m]
          · simp only [hard, ite_eq_right hmout, hp, mul_one]
          · intro j hj hjm
            rcases lt_or_gt_of_ne hjm with hjm' | hmj
            · simp only [hard, ite_eq_left (hbefore j hj hjm'), zero_mul, mul_zero]
            · have hz : (∏ v ∈ J.filter (fun v => v < j), (1-hard (w v))) = 0 := by
                apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨hmJ, hmj⟩)
                simp only [hard, ite_eq_right hmout, sub_self]
              rw [hz, mul_zero, mul_zero]
          · intro hn
            exact (hn hmJ).elim
        have hstop : stop L R J t w = m := by
          simp only [stop, show (J.filter fun v => w v ∉ Ioo L R).Nonempty from hb,
            dite_true]
          rfl
        rw [hstop]
        change (∑ v ∈ J, U w v * (hard (w v) *
          ∏ j ∈ J.filter (fun j => j < v), (1-hard (w j)))) +
            U w t * (∏ j ∈ J, (1-hard (w j))) = U w m
        rw [hs, hzero, mul_zero, add_zero]
      · have hall (j : ℝ≥0) (hj : j ∈ J) : w j ∈ Ioo L R := by
          by_contra hh
          exact hb ⟨j, Finset.mem_filter.mpr ⟨hj, hh⟩⟩
        have hs : stop L R J t w = t := by simp only [stop, show
          ¬(J.filter fun v => w v ∉ Ioo L R).Nonempty from hb, dite_false]
        rw [hs]
        dsimp only [Vsoft]
        have hz : (∑ v ∈ J, U w v * (hard (w v) *
            ∏ j ∈ J.filter (fun j => j < v), (1-hard (w j)))) = 0 := by
          apply Finset.sum_eq_zero
          intro v hv
          simp only [hard, ite_eq_left (hall v hv), zero_mul, mul_zero]
        have hp : (∏ j ∈ J, (1-hard (w j))) = 1 := by
          apply Finset.prod_eq_one
          intro j hj
          simp only [hard, ite_eq_left (hall j hj), sub_zero]
        rw [hz, hp, zero_add, mul_one]
    let soft : ℕ → ℝ → ℝ := fun n z =>
      1 - max 0 (min 1 (((n : ℝ)+1) * min (z-L) (R-z)))
    have hsoftc (n : ℕ) : Continuous (soft n) := by dsimp only [soft]; fun_prop
    have hsoft0 (n : ℕ) (z : ℝ) : 0 ≤ soft n z := by
      dsimp only [soft]
      exact sub_nonneg.mpr (max_le zero_le_one (min_le_left _ _))
    have hsoft1 (n : ℕ) (z : ℝ) : soft n z ≤ 1 := by
      dsimp only [soft]
      exact sub_le_self _ (le_max_left _ _)
    have hsoftlim (z : ℝ) : Tendsto (fun n => soft n z) atTop (𝓝 (hard z)) := by
      by_cases hz : z ∈ Ioo L R
      · have hd : 0 < min (z-L) (R-z) := lt_min (sub_pos.mpr hz.1) (sub_pos.mpr hz.2)
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / min (z-L) (R-z))
        have he : ∀ᶠ n : ℕ in atTop, soft n z = 0 := by
          filter_upwards [eventually_ge_atTop N] with n hn
          have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
          have hg : 1 ≤ ((n : ℝ)+1) * min (z-L) (R-z) := by
            have hh := (div_lt_iff₀ hd).mp hN
            nlinarith
          simp only [soft, min_eq_left hg, max_eq_right zero_le_one, sub_self]
        have hh : hard z = 0 := by simp only [hard, ite_eq_left hz]
        rw [hh]
        apply tendsto_const_nhds.congr'
        filter_upwards [he] with n hn using hn.symm
      · have hd : min (z-L) (R-z) ≤ 0 := by
          by_contra hh
          have hp := lt_of_not_ge hh
          exact hz ⟨by linarith [lt_of_lt_of_le hp (min_le_left _ _)],
            by linarith [lt_of_lt_of_le hp (min_le_right _ _)]⟩
        have he (n : ℕ) : soft n z = 1 := by
          have hh : ((n : ℝ)+1) * min (z-L) (R-z) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) hd
          simp only [soft, max_eq_left (le_trans (min_le_right _ _) hh), sub_zero]
        simpa only [hard, ite_eq_right hz] using
          (show Tendsto (fun n => soft n z) atTop (𝓝 1) from by
            simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ))
              atTop (𝓝 1)))
    have hlim (w : E) : Tendsto (fun n => Vsoft (soft n) J t w) atTop
        (𝓝 (U w (stop L R J t w))) := by
      rw [← hval w]
      dsimp only [Vsoft]
      exact (tendsto_finsetSum J fun v _ => tendsto_const_nhds.mul
        ((hsoftlim (w v)).mul (tendsto_finsetProd _ fun j _ =>
          tendsto_const_nhds.sub (hsoftlim (w j))))).add
        (tendsto_const_nhds.mul (tendsto_finsetProd _ fun j _ =>
          tendsto_const_nhds.sub (hsoftlim (w j))))
    have hm : AEStronglyMeasurable (fun w : E => U w (stop L R J t w)) P :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun n => (hVcont _ (hsoftc n) J t).aestronglyMeasurable)
        (Eventually.of_forall hlim)
    have hb : ∀ᵐ w ∂P, ‖U w (stop L R J t w)‖ ≤ K := by
      filter_upwards [hUb] with w hw
      simpa only [Real.norm_eq_abs] using hw (stop L R J t w)
    refine ⟨Integrable.of_bound hm K hb, ?_⟩
    have hi := tendsto_integral_of_dominated_convergence (fun _ : E => K)
      (fun n => (hVcont _ (hsoftc n) J t).aestronglyMeasurable) (integrable_const _)
      (fun n => (hVbound _ (hsoft0 n) (hsoft1 n)).mono fun w hw => by
        simpa only [Real.norm_eq_abs] using hw J t) (Eventually.of_forall hlim)
    have he : Tendsto (fun n => ∫ w : E, Vsoft (soft n) J t w ∂P) atTop (𝓝 a) := by
      simp only [hGrid _ (hsoftc _) (hsoft0 _) (hsoft1 _) J t hJ]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hi he
  have hStopBad (L R : ℝ) (J : Finset ℝ≥0) (t v : ℝ≥0) (w : E)
      (hv : v ∈ J) (hbad : w v ∉ Ioo L R) : stop L R J t w ≤ v := by
    have hb : (J.filter (fun j => w j ∉ Ioo L R)).Nonempty :=
      ⟨v, Finset.mem_filter.mpr ⟨hv, hbad⟩⟩
    simp only [stop, hb, dite_true]
    exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hv, hbad⟩)
  have hStopLower (L R : ℝ) (J : Finset ℝ≥0) (t c : ℝ≥0) (w : E)
      (hc : c ≤ t) (hpre : ∀ v ∈ J, v < c → w v ∈ Ioo L R) :
      c ≤ stop L R J t w := by
    dsimp only [stop]
    split_ifs with hb
    · have hm := Finset.mem_filter.mp (Finset.min'_mem _ hb)
      by_contra hh
      exact hm.2 (hpre _ hm.1 (lt_of_not_ge hh))
    · exact hc
  have hStopMono (L R : ℝ) (I J : Finset ℝ≥0) (t : ℝ≥0) (w : E)
      (hIJ : I ⊆ J) (hJ : ∀ v ∈ J, v ≤ t) :
      stop L R J t w ≤ stop L R I t w := by
    by_cases hb : (I.filter (fun j => w j ∉ Ioo L R)).Nonempty
    · have hm := Finset.mem_filter.mp (Finset.min'_mem _ hb)
      have he : stop L R I t w = (I.filter fun j => w j ∉ Ioo L R).min' hb := by
        simp only [stop, hb, dite_true]
      rw [he]
      exact hStopBad L R J t _ w (hIJ hm.1) hm.2
    · have he : stop L R I t w = t := by simp only [stop, hb, dite_false]
      rw [he]
      exact hStopLe L R J t hJ w
  let : Nonempty (Icc (0 : ℝ≥0) T) := ⟨⟨0, zero_le, zero_le⟩⟩
  obtain ⟨r, hr⟩ := TopologicalSpace.exists_dense_seq (Icc (0 : ℝ≥0) T)
  let J : ℕ → Finset ℝ≥0 := fun N =>
    insert 0 (insert T ((Finset.range (N+1)).image fun j => (r j : ℝ≥0)))
  have hJle (N : ℕ) : ∀ v ∈ J N, v ≤ T := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact zero_le
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact le_rfl
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact (r j).property.2
  have hJmono : Monotone J := by
    intro N M hNM v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact Finset.mem_insert_self _ _
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact Finset.mem_insert_self _ _
    apply Finset.mem_insert_of_mem
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr
      ((Finset.mem_range.mp hj).trans_le (Nat.add_le_add_right hNM 1)), rfl⟩
  have hrmem (j : ℕ) : (r j : ℝ≥0) ∈ J j := by
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), rfl⟩
  let delta : ℕ → ℝ := fun n => 1 / ((n : ℝ)+1)
  have hdpos (n : ℕ) : 0 < delta n := by dsimp only [delta]; positivity
  have hdlim : Tendsto delta atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let D : ℕ → ℕ → E → ℝ≥0 := fun n N w => stop (l+delta n) (u-delta n) (J N) T w
  let tau : ℕ → E → ℝ≥0 := fun n w => ⨅ N, D n N w
  have hDanti (n : ℕ) (w : E) : Antitone (fun N => D n N w) := by
    intro N M hNM
    exact hStopMono _ _ _ _ T w (hJmono hNM) (hJle M)
  have hDlim (n : ℕ) (w : E) : Tendsto (fun N => D n N w) atTop (𝓝 (tau n w)) :=
    tendsto_atTop_ciInf (hDanti n w) (OrderBot.bddBelow _)
  have hDle (n N : ℕ) (w : E) : D n N w ≤ T := hStopLe _ _ _ T (hJle N) w
  have hTauLe (n : ℕ) (w : E) : tau n w ≤ T :=
    (ciInf_le' (fun N => D n N w) 0).trans (hDle n 0 w)
  have hTauscore (n : ℕ) : Integrable (fun w : E => U w (tau n w)) P ∧
      (∫ w : E, U w (tau n w) ∂P) = a := by
    have hlim (w : E) : Tendsto (fun N => U w (D n N w)) atTop (𝓝 (U w (tau n w))) :=
      ((hUc.comp (continuous_const.prodMk continuous_id)).tendsto _).comp (hDlim n w)
    have hm : AEStronglyMeasurable (fun w : E => U w (tau n w)) P :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun N => (hStopGrid _ _ (J N) T (hJle N)).1.aestronglyMeasurable)
        (Eventually.of_forall hlim)
    have hb : ∀ᵐ w ∂P, ‖U w (tau n w)‖ ≤ K := by
      filter_upwards [hUb] with w hw
      simpa only [Real.norm_eq_abs] using hw _
    refine ⟨Integrable.of_bound hm K hb, ?_⟩
    have hi := tendsto_integral_of_dominated_convergence (fun _ : E => K)
      (fun N => (hStopGrid _ _ (J N) T (hJle N)).1.aestronglyMeasurable)
      (integrable_const _) (fun N => hUb.mono fun w hw => by
        simpa only [Real.norm_eq_abs] using hw (D n N w)) (Eventually.of_forall hlim)
    have he : Tendsto (fun N => ∫ w : E, U w (D n N w) ∂P) atTop (𝓝 a) := by
      have he (N : ℕ) : (∫ w : E, U w (D n N w) ∂P) = a :=
        (hStopGrid _ _ (J N) T (hJle N)).2
      simp only [he]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hi he
  intro tauT
  let affine : C(ℝ, ℝ) := ⟨fun z => (z-l)/(u-l), by fun_prop⟩
  let A : E → C(ℝ≥0, ℝ) := fun w => affine.comp w
  let theta : E → ℝ≥0∞ := fun w => wfFirstBoundaryTime (A w)
  have hcap (w : E) : tauT w = (min (theta w) (T : ℝ≥0∞)).toNNReal := rfl
  have hcapLe (w : E) : tauT w ≤ T := by
    apply ENNReal.coe_le_coe.mp
    have hnf : min (theta w) (T : ℝ≥0∞) ≠ ⊤ :=
      ne_top_of_le_ne_top (by finiteness) (min_le_right _ _)
    rw [hcap, ENNReal.coe_toNNReal hnf]
    exact min_le_right _ _
  have hCapHit (w : E) (v : ℝ≥0) (hv : w v = l ∨ w v = u) : tauT w ≤ v := by
    have hh : theta w ≤ (v : ℝ≥0∞) := by
      apply (wfFirstBoundaryTime_le_iff (A w) v).2
      rcases hv with hv | hv
      · left
        refine ⟨v, le_rfl, ?_⟩
        simp only [A, affine, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hv,
          sub_self, zero_div]
      · right
        refine ⟨v, le_rfl, ?_⟩
        simp only [A, affine, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hv,
          div_self (sub_pos.mpr hlu).ne']
    apply ENNReal.coe_le_coe.mp
    have hnf : min (theta w) (T : ℝ≥0∞) ≠ ⊤ :=
      ne_top_of_le_ne_top (by finiteness) (min_le_right _ _)
    rw [hcap, ENNReal.coe_toNNReal hnf]
    exact (min_le_left _ _).trans hh
  have hPre (w : E) (hw : w 0 ∈ Icc l u) (v : ℝ≥0) (hv : v < tauT w) :
      w v ∈ Ioo l u := by
    constructor
    · by_contra hh
      have hvl : w v ≤ l := le_of_not_gt hh
      obtain ⟨z, hz, he⟩ := intermediate_value_Icc'
        (zero_le : (0 : ℝ≥0) ≤ v) w.continuous.continuousOn
        (show l ∈ Icc (w v) (w 0) from ⟨hvl, hw.1⟩)
      exact (not_le_of_gt hv) ((hCapHit w z (Or.inl he)).trans hz.2)
    · by_contra hh
      have huv : u ≤ w v := le_of_not_gt hh
      obtain ⟨z, hz, he⟩ := intermediate_value_Icc
        (zero_le : (0 : ℝ≥0) ≤ v) w.continuous.continuousOn
        (show u ∈ Icc (w 0) (w v) from ⟨hw.2, huv⟩)
      exact (not_le_of_gt hv) ((hCapHit w z (Or.inr he)).trans hz.2)
  have hTauUpper (n : ℕ) (w : E) : tau n w ≤ tauT w := by
    by_cases htheta : (T : ℝ≥0∞) ≤ theta w
    · have he : tauT w = T := by rw [hcap, min_eq_right htheta, ENNReal.toNNReal_coe]
      rw [he]
      exact hTauLe n w
    · have hthetaT : theta w ≤ (T : ℝ≥0∞) := (lt_of_not_ge htheta).le
      have hnf : theta w ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) hthetaT
      have hcoe : (tauT w : ℝ≥0∞) = theta w := by
        rw [hcap, min_eq_left hthetaT, ENNReal.coe_toNNReal hnf]
      have hh : theta w ≤ (tauT w : ℝ≥0∞) := hcoe.ge
      have hh' := (wfFirstBoundaryTime_le_iff (A w) (tauT w)).1 hh
      have hit : ∃ v : ℝ≥0, v ≤ tauT w ∧ (w v = l ∨ w v = u) := by
        rcases hh' with ⟨v, hv, he⟩ | ⟨v, hv, he⟩
        · refine ⟨v, hv, Or.inl ?_⟩
          change (w v-l)/(u-l) = 0 at he
          have hz := (div_eq_iff (sub_pos.mpr hlu).ne').mp he
          linarith
        · refine ⟨v, hv, Or.inr ?_⟩
          change (w v-l)/(u-l) = 1 at he
          have hz := (div_eq_iff (sub_pos.mpr hlu).ne').mp he
          linarith
      by_contra hno
      have hgt : tauT w < tau n w := lt_of_not_ge hno
      obtain ⟨v, hv, he⟩ := hit
      let O : Set (Icc (0 : ℝ≥0) T) :=
        {z | (z : ℝ≥0) < tau n w ∧
          (w z < l+delta n ∨ u-delta n < w z)}
      have hO : IsOpen O := by
        apply IsOpen.inter
        · exact isOpen_lt (f := fun z : Icc (0 : ℝ≥0) T => (z : ℝ≥0))
            (g := fun _ => tau n w) continuous_subtype_val continuous_const
        · exact (isOpen_lt (w.continuous.comp continuous_subtype_val) continuous_const).union
            (isOpen_lt continuous_const (w.continuous.comp continuous_subtype_val))
      have hOne : O.Nonempty := by
        refine ⟨⟨v, zero_le, hv.trans (hcapLe w)⟩, hv.trans_lt hgt, ?_⟩
        rcases he with he | he
        · left
          change w v < l+delta n
          rw [he]
          linarith [hdpos n]
        · right
          change u-delta n < w v
          rw [he]
          linarith [hdpos n]
      obtain ⟨j, hj⟩ := hr.exists_mem_open hO hOne
      have hjt : (r j : ℝ≥0) < tau n w := hj.1
      have hjout : w (r j) ∉ Ioo (l+delta n) (u-delta n) := by
        intro hm
        rcases hj.2 with hh | hh
        · exact (not_lt_of_ge hm.1.le) hh
        · exact (not_lt_of_ge hm.2.le) hh
      have hb : D n j w ≤ (r j : ℝ≥0) := hStopBad _ _ _ T _ w (hrmem j) hjout
      exact (not_le_of_gt hjt) ((ciInf_le' (fun N => D n N w) j).trans hb)
  have hTauLower (w : E) (hw : w 0 ∈ Icc l u) (s : ℝ≥0) (hs : s < tauT w) :
      ∀ᶠ n : ℕ in atTop, s ≤ tau n w := by
    let g : ℝ≥0 → ℝ := fun v => min (w v-l) (u-w v)
    have hgc : Continuous g := by dsimp only [g]; fun_prop
    obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn
      (show (Icc (0 : ℝ≥0) s).Nonempty from ⟨0, zero_le, zero_le⟩) hgc.continuousOn
    have hzi := hPre w hw z (hz.2.trans_lt hs)
    have hgz : 0 < g z := lt_min (sub_pos.mpr hzi.1) (sub_pos.mpr hzi.2)
    have he : ∀ᶠ n : ℕ in atTop, delta n < g z := (tendsto_order.1 hdlim).2 _ hgz
    filter_upwards [he] with n hn
    apply le_ciInf
    intro N
    apply hStopLower _ _ _ T s w (hs.le.trans (hcapLe w))
    intro v _ hv
    have hh : delta n < g v := hn.trans_le (hmin ⟨zero_le, hv.le⟩)
    constructor
    · have hh' := hh.trans_le (min_le_left _ _)
      linarith
    · have hh' := hh.trans_le (min_le_right _ _)
      linarith
  have hTauLim (w : E) (hw : w 0 ∈ Icc l u) :
      Tendsto (fun n => tau n w) atTop (𝓝 (tauT w)) := by
    apply tendsto_order.2
    constructor
    · intro s hs
      obtain ⟨v, hsv, hv⟩ := exists_between hs
      exact (hTauLower w hw v hv).mono fun n hn => hsv.trans_le hn
    · intro s hs
      exact Eventually.of_forall fun n => (hTauUpper n w).trans_lt hs
  have hlim : ∀ᵐ w ∂P, Tendsto (fun n => U w (tau n w)) atTop (𝓝 (S w (tauT w))) := by
    filter_upwards [hInside] with w hw
    have he : U w (tauT w) = S w (tauT w) := by
      simp only [U, min_eq_left (hcapLe w)]
    rw [← he]
    exact ((hUc.comp (continuous_const.prodMk continuous_id)).tendsto _).comp (hTauLim w hw)
  have hm : AEStronglyMeasurable (fun w : E => S w (tauT w)) P :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hTauscore n).1.aestronglyMeasurable) hlim
  have hb : ∀ᵐ w ∂P, ‖S w (tauT w)‖ ≤ K := by
    filter_upwards [hBound] with w hw
    simpa only [Real.norm_eq_abs] using hw _ (hcapLe w)
  refine ⟨Integrable.of_bound hm K hb, ?_⟩
  have hi := tendsto_integral_of_dominated_convergence (fun _ : E => K)
    (fun n => (hTauscore n).1.aestronglyMeasurable) (integrable_const _)
    (fun n => hUb.mono fun w hw => by
      simpa only [Real.norm_eq_abs] using hw (tau n w)) hlim
  have he : Tendsto (fun n => ∫ w : E, U w (tau n w) ∂P) atTop (𝓝 a) := by
    simp only [(hTauscore _).2]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hi he

end Rhone.Diffusion
