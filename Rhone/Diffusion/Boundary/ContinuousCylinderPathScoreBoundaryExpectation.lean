/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module

public import Rhone.Diffusion.Boundary.FirstBoundaryTime
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Data.Finset.Max

/-!
# Jointly continuous path and time scores at an absorbed boundary -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction

theorem cylinder_pathScore_supermartingale_integral_firstBoundaryTime_le
    {ι : Type*}
    {P : Measure C(ℝ≥0, ι → ℝ)} (hP : IsProbabilityMeasure P)
    (S : C(ℝ≥0, ι → ℝ) → ℝ≥0 → ℝ)
    (Y : (ι → ℝ) → ℝ)
    (hS : Continuous (Function.uncurry S)) (hY : Continuous Y)
    (a K : ℝ)
    (hBound : ∀ᵐ w ∂P, ∀ t : ℝ≥0,
      S w t ∈ Set.Icc (0 : ℝ) K)
    (hStart : ∀ᵐ w ∂P, S w 0 = a)
    (hSuper : ∀ s t : ℝ≥0, s ≤ t →
      ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin k → ι → ℝ) →ᵇ ℝ,
        (∀ z, 0 ≤ h z) →
        (∫ w, (S w t - S w s) * h (fun j => w (r j)) ∂P) ≤ 0)
    (hFinite : ∀ᵐ w ∂P,
      wfFirstBoundaryTime ((⟨Y, hY⟩ : C(ι → ℝ, ℝ)).comp w) ≠ ⊤)
    (hAbsorb : ∀ᵐ w ∂P, ∀ t : ℝ≥0,
      (wfFirstBoundaryTime ((⟨Y, hY⟩ : C(ι → ℝ, ℝ)).comp w)).toNNReal ≤ t →
        Y (w t) = 0 ∨ Y (w t) = 1) :
    Integrable (fun w => S w
      ((wfFirstBoundaryTime ((⟨Y, hY⟩ : C(ι → ℝ, ℝ)).comp w)).toNNReal)) P ∧
      (∫ w, S w
        ((wfFirstBoundaryTime ((⟨Y, hY⟩ : C(ι → ℝ, ℝ)).comp w)).toNNReal) ∂P) ≤ a := by
  classical
  let E := C(ℝ≥0, ι → ℝ)
  let : IsProbabilityMeasure P := hP
  have hK : 0 ≤ K := by
    obtain ⟨w, hw⟩ := hBound.exists
    exact (hw 0).1.trans (hw 0).2
  have hSc (t : ℝ≥0) : Continuous (fun w : E => S w t) :=
    hS.comp (continuous_id.prodMk continuous_const)
  have hSt (w : E) : Continuous (S w) :=
    hS.comp (continuous_const.prodMk continuous_id)
  have hInt (t : ℝ≥0) : Integrable (fun w : E => S w t) P := by
    apply Integrable.of_bound (hSc t).aestronglyMeasurable K
    filter_upwards [hBound] with w hw
    change ‖S w t‖ ≤ K
    rw [Real.norm_eq_abs, abs_of_nonneg (hw t).1]
    exact (hw t).2
  have hstartE : (∫ w : E, S w 0 ∂P) = a := by
    rw [integral_congr_ae hStart]
    simp
  let q : ℕ → ℝ → ℝ := fun n y => 1 - min 1 (((n : ℝ) + 1) * |y * (1 - y)|)
  have hq0 (n : ℕ) (y : ℝ) : 0 ≤ q n y := sub_nonneg.mpr (min_le_left _ _)
  have hq1 (n : ℕ) (y : ℝ) : q n y ≤ 1 := by
    dsimp only [q]
    exact sub_le_self _ (le_min zero_le_one (mul_nonneg (by positivity) (abs_nonneg _)))
  have hqc (n : ℕ) : Continuous (q n) := by dsimp only [q]; fun_prop
  let B : ℕ → Finset ℝ≥0 → E → ℝ := fun n J w => ∏ t ∈ J, (1 - q n (Y (w t)))
  let H : ℕ → Finset ℝ≥0 → ℝ≥0 → E → ℝ := fun n J t w =>
    q n (Y (w t)) * B n (J.filter (fun s => s < t)) w
  let V : ℕ → Finset ℝ≥0 → ℝ≥0 → E → ℝ := fun n J T w =>
    (∑ t ∈ J, S w t * H n J t w) + S w T * B n J w
  have hB01 (n : ℕ) (J : Finset ℝ≥0) (w : E) : B n J w ∈ Icc (0 : ℝ) 1 :=
    ⟨Finset.prod_nonneg fun t _ => sub_nonneg.mpr (hq1 n _),
      Finset.prod_le_one₀ (fun t _ => sub_nonneg.mpr (hq1 n _))
        (fun t _ => sub_le_self _ (hq0 n _))⟩
  have hH01 (n : ℕ) (J : Finset ℝ≥0) (t : ℝ≥0) (w : E) : H n J t w ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (hq0 n _) (hB01 n _ w).1,
      (mul_le_mul (hq1 n _) (hB01 n _ w).2 (hB01 n _ w).1 zero_le_one).trans_eq (one_mul 1)⟩
  have hsumH (n : ℕ) (J : Finset ℝ≥0) (w : E) :
      (∑ t ∈ J, H n J t w) + B n J w = 1 := by
    have he := Finset.prod_add_ordered' J (fun t => 1 - q n (Y (w t)))
      (fun t => q n (Y (w t)))
    simp only [sub_add_cancel, Finset.prod_const_one, mul_one] at he
    dsimp only [H, B]
    linarith
  have hVi (n : ℕ) (J : Finset ℝ≥0) (T : ℝ≥0) : Integrable (V n J T) P := by
    have hHc (t : ℝ≥0) : Continuous (H n J t) := by dsimp only [H, B]; fun_prop
    have hBc : Continuous (B n J) := by dsimp only [B]; fun_prop
    exact (integrable_finsetSum J (fun t _ => (hInt t).mul_bdd
      (hHc t).aestronglyMeasurable (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hH01 n J t w).1]
        exact (hH01 n J t w).2))).add ((hInt T).mul_bdd hBc.aestronglyMeasurable
          (Eventually.of_forall fun w => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hB01 n J w).1]
            exact (hB01 n J w).2))
  have hV01 (n : ℕ) (J : Finset ℝ≥0) (T : ℝ≥0) :
      ∀ᵐ w ∂P, V n J T w ∈ Icc (0 : ℝ) K := by
    filter_upwards [hBound] with w hw
    constructor
    · exact add_nonneg (Finset.sum_nonneg fun t _ => mul_nonneg (hw t).1 (hH01 n J t w).1)
        (mul_nonneg (hw T).1 (hB01 n J w).1)
    · calc
        V n J T w ≤ (∑ t ∈ J, K * H n J t w) + K * B n J w :=
          add_le_add (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hw t).2
            (hH01 n J t w).1) (mul_le_mul_of_nonneg_right (hw T).2 (hB01 n J w).1)
        _ = K := by rw [← Finset.mul_sum, ← mul_add, hsumH, mul_one]
  have hfinite (n : ℕ) : ∀ J : Finset ℝ≥0, ∀ T : ℝ≥0, (∀ t ∈ J, t ≤ T) →
      (∫ w : E, V n J T w ∂P) ≤ a := by
    let q := q n
    let B : Finset ℝ≥0 → E → ℝ := fun J w => ∏ t ∈ J, (1 - q (Y (w t)))
    have hB01 (J : Finset ℝ≥0) (w : E) : B J w ∈ Icc (0 : ℝ) 1 :=
      ⟨Finset.prod_nonneg fun t _ => sub_nonneg.mpr (hq1 n _),
        Finset.prod_le_one₀ (fun t _ => sub_nonneg.mpr (hq1 n _))
          (fun t _ => sub_le_self _ (hq0 n _))⟩
    have hBc (J : Finset ℝ≥0) : Continuous (B J) :=
      continuous_finsetProd _ fun t _ => continuous_const.sub
        ((hqc n).comp (hY.comp (continuous_eval_const t)))
    have hBb (J : Finset ℝ≥0) : ∀ᵐ w ∂P, ‖B J w‖ ≤ 1 :=
      Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hB01 J w).1]
        exact (hB01 J w).2
    have hSBi (J : Finset ℝ≥0) (t : ℝ≥0) :
        Integrable (fun w : E => S w t * B J w) P :=
      (hInt t).mul_bdd (hBc J).aestronglyMeasurable (hBb J)
    have hSuperB (J : Finset ℝ≥0) (s t : ℝ≥0) (hst : s ≤ t)
        (hJ : ∀ j ∈ J, j ≤ s) :
        (∫ w : E, (S w t - S w s) * B J w ∂P) ≤ 0 := by
      let e := Fintype.equivFin J
      let r : Fin (Fintype.card J) → ℝ≥0 := fun k => e.symm k
      let b : (Fin (Fintype.card J) → ι → ℝ) → ℝ := fun v =>
        ∏ j : J, (1 - q (Y (v (e j))))
      have hb01 (v) : b v ∈ Icc (0 : ℝ) 1 :=
        ⟨Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hq1 n _),
          Finset.prod_le_one₀ (fun j _ => sub_nonneg.mpr (hq1 n _))
            (fun j _ => sub_le_self _ (hq0 n _))⟩
      have hbc : Continuous b := continuous_finsetProd _ fun j _ =>
        continuous_const.sub ((hqc n).comp (hY.comp (continuous_apply (e j))))
      let h : (Fin (Fintype.card J) → ι → ℝ) →ᵇ ℝ :=
        BoundedContinuousFunction.ofNormedAddCommGroup b hbc 1 (fun v => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hb01 v).1]
          exact (hb01 v).2)
      have hrep (w : E) : h (fun k => w (r k)) = B J w := by
        change (∏ j : J, (1 - q (Y (w (r (e j)))))) = B J w
        have hr (j : J) : r (e j) = j := by dsimp only [r]; rw [e.symm_apply_apply]
        simp_rw [hr]
        exact (Finset.prod_subtype J (fun _ => Iff.rfl)
          (fun t : ℝ≥0 => 1 - q (Y (w t)))).symm
      have he := hSuper s t hst (Fintype.card J) r
        (fun k => hJ _ (e.symm k).property) h (fun v => (hb01 v).1)
      simpa only [hrep] using he
    let H : Finset ℝ≥0 → ℝ≥0 → E → ℝ := fun J t w =>
      q (Y (w t)) * B (J.filter (fun s => s < t)) w
    have hH01 (J : Finset ℝ≥0) (t : ℝ≥0) (w : E) : H J t w ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (hq0 n _) (hB01 _ w).1,
        (mul_le_mul (hq1 n _) (hB01 _ w).2 (hB01 _ w).1 zero_le_one).trans_eq (one_mul 1)⟩
    have hHc (J : Finset ℝ≥0) (t : ℝ≥0) : Continuous (H J t) :=
      ((hqc n).comp (hY.comp (continuous_eval_const t))).mul (hBc _)
    have hSHi (J : Finset ℝ≥0) (t : ℝ≥0) :
        Integrable (fun w : E => S w t * H J t w) P :=
      (hInt t).mul_bdd (hHc J t).aestronglyMeasurable (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hH01 J t w).1]
        exact (hH01 J t w).2)
    let V : Finset ℝ≥0 → ℝ≥0 → E → ℝ := fun J T w =>
      (∑ t ∈ J, S w t * H J t w) + S w T * B J w
    have hVi (J : Finset ℝ≥0) (T : ℝ≥0) : Integrable (V J T) P :=
      (integrable_finsetSum J (fun t _ => hSHi J t)).add (hSBi J T)
    have hVbound : ∀ J : Finset ℝ≥0, ∀ T : ℝ≥0, (∀ t ∈ J, t ≤ T) →
        (∫ w : E, V J T w ∂P) ≤ a := by
      intro J
      induction J using Finset.induction_on_max with
      | empty =>
        intro T _
        have he := hSuperB ∅ 0 T zero_le (fun _ ht => by simp at ht)
        simp only [B, Finset.prod_empty, mul_one] at he
        rw [integral_sub (hInt T) (hInt 0), hstartE] at he
        simpa only [V, B, Finset.sum_empty, Finset.prod_empty, zero_add, mul_one] using
          (show (∫ w : E, S w T ∂P) ≤ a by linarith)
      | insert t J hlt ih =>
        intro T hJT
        have htJ : t ∉ J := fun ht => (lt_irrefl t) (hlt t ht)
        have htT : t ≤ T := hJT t (Finset.mem_insert_self t J)
        have hbefore : ∀ j ∈ J, j ≤ t := fun j hj => (hlt j hj).le
        have he := hSuperB (insert t J) t T htT (fun j hj => by
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact le_rfl
          · exact hbefore j hj)
        have hinsert (w : E) : V (insert t J) T w =
            V J t w + (S w T - S w t) * B (insert t J) w := by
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
          have hsum : (∑ j ∈ J, S w j * H (insert t J) j w) =
              ∑ j ∈ J, S w j * H J j w :=
            Finset.sum_congr rfl fun j hj => by rw [hHs j hj]
          dsimp only [V]
          rw [Finset.sum_insert htJ, hsum, hHt, hBt]
          ring
        have hii : Integrable (fun w : E => (S w T - S w t) * B (insert t J) w) P :=
          ((hInt T).sub (hInt t)).mul_bdd (hBc _).aestronglyMeasurable (hBb _)
        have hsum := integral_add (hVi J t) hii
        change (∫ w : E, V J t w + (S w T - S w t) * B (insert t J) w ∂P) =
          (∫ w : E, V J t w ∂P) +
            ∫ w : E, (S w T - S w t) * B (insert t J) w ∂P at hsum
        rw [integral_congr_ae (Eventually.of_forall hinsert), hsum]
        exact (add_le_of_nonpos_right he).trans (ih t hbefore)
    exact hVbound
  let theta : E → ℝ≥0∞ := fun w =>
    wfFirstBoundaryTime ((⟨Y, hY⟩ : C(ι → ℝ, ℝ)).comp w)
  have hthetam : Measurable theta := measurable_wfFirstBoundaryTime.comp
    (ContinuousMap.continuous_postcomp ⟨Y, hY⟩).measurable
  let L : E → ℝ := fun w => S w (theta w).toNNReal
  have hLm : Measurable L := hS.measurable.comp
    (measurable_id.prodMk hthetam.ennreal_toNNReal)
  have hLb : ∀ᵐ w ∂P, ‖L w‖ ≤ K := by
    filter_upwards [hBound] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (hw _).1]
    exact (hw _).2
  have hLi : Integrable L P := Integrable.of_bound hLm.aestronglyMeasurable K hLb
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  let I : ℕ → Finset ℝ≥0 := fun n => insert 0 ((Finset.range (n + 1)).image u)
  let F : ℕ → E → ℝ := fun n => V n (I n) ((I n).sup id)
  have hconv : ∀ᵐ w ∂P, Tendsto (fun n => F n w) atTop (𝓝 (L w)) := by
    filter_upwards [hFinite, hAbsorb] with w hf habs
    let tau := (theta w).toNNReal
    have hno (t : ℝ≥0) (ht : t < tau) : Y (w t) ≠ 0 ∧ Y (w t) ≠ 1 := by
      have hn : ¬ theta w ≤ (t : ℝ≥0∞) := by
        intro h
        have h' : (tau : ℝ≥0∞) ≤ (t : ℝ≥0∞) := by
          change ↑((theta w).toNNReal) ≤ (t : ℝ≥0∞)
          rw [ENNReal.coe_toNNReal (show theta w ≠ ⊤ from hf)]
          exact h
        exact (not_le_of_gt ht) (ENNReal.coe_le_coe.mp h')
      constructor
      · intro hz
        exact hn ((wfFirstBoundaryTime_le_iff _ t).mpr (Or.inl ⟨t, le_rfl, hz⟩))
      · intro hz
        exact hn ((wfFirstBoundaryTime_le_iff _ t).mpr (Or.inr ⟨t, le_rfl, hz⟩))
    apply Metric.tendsto_atTop.mpr
    intro eps heps
    obtain ⟨d, hd, hcont⟩ := Metric.continuousAt_iff.mp
      (hSt w).continuousAt (eps / 2) (half_pos heps)
    let b : ℝ≥0 := Real.toNNReal ((tau : ℝ) - d / 2)
    have hbcoe : (tau : ℝ) - d / 2 ≤ (b : ℝ) := le_max_left _ _
    have hearly : ∀ᶠ n : ℕ in atTop, ∀ t : ℝ≥0, t < b → q n (Y (w t)) = 0 := by
      by_cases htau : tau = 0
      · apply Eventually.of_forall
        intro n t ht
        have hb : b = 0 := by simp only [b, htau, NNReal.coe_zero, zero_sub,
          Real.toNNReal_eq_zero.mpr (neg_nonpos.mpr (half_pos hd).le)]
        exact (not_lt_of_ge (show 0 ≤ t from zero_le) (hb ▸ ht)).elim
      · have htaupos : 0 < tau := pos_iff_ne_zero.mpr htau
        have hb : b < tau := by
          have hreal : (b : ℝ) < (tau : ℝ) := by
            change max ((tau : ℝ) - d / 2) 0 < (tau : ℝ)
            exact max_lt (sub_lt_self _ (half_pos hd)) (by exact_mod_cast htaupos)
          exact_mod_cast hreal
        let g : ℝ≥0 → ℝ := fun t => |Y (w t) * (1 - Y (w t))|
        have hgc : Continuous g := by dsimp only [g]; fun_prop
        obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn
          (show (Icc (0 : ℝ≥0) b).Nonempty from ⟨0, le_rfl, zero_le⟩) hgc.continuousOn
        have hgz : 0 < g z := abs_pos.mpr (mul_ne_zero (hno z (hz.2.trans_lt hb)).1
          (sub_ne_zero.mpr (hno z (hz.2.trans_lt hb)).2.symm))
        obtain ⟨N, hN⟩ := exists_nat_ge (1 / g z)
        filter_upwards [eventually_ge_atTop N] with n hn t ht
        have hng : 1 ≤ ((n : ℝ) + 1) * g z := by
          have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have he := (div_le_iff₀ hgz).mp hN
          nlinarith
        have hgt : g z ≤ g t := hmin ⟨zero_le, ht.le⟩
        have he := mul_le_mul_of_nonneg_left hgt (show 0 ≤ (n : ℝ) + 1 by positivity)
        have hge : 1 ≤ ((n : ℝ) + 1) * |Y (w t) * (1 - Y (w t))| := hng.trans he
        simp only [q, min_eq_left hge, sub_self]
    let dnn : ℝ≥0 := ⟨d / 2, (half_pos hd).le⟩
    have hupper : tau < tau + dnn := lt_add_of_pos_right tau (by
      change 0 < d / 2
      exact half_pos hd)
    obtain ⟨j, hj⟩ := hu.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr hupper)
    have hqj (n : ℕ) : q n (Y (w (u j))) = 1 := by
      rcases habs (u j) hj.1.le with hz | hz <;> simp [q, hz]
    have hevent : ∀ᶠ n : ℕ in atTop, dist (F n w) (L w) < eps := by
      filter_upwards [hearly, eventually_ge_atTop j] with n hn hjn
      have hjI : u j ∈ I n := Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)
      have hBzero : B n (I n) w = 0 := Finset.prod_eq_zero_iff.mpr
        ⟨u j, hjI, by rw [hqj]; exact sub_self 1⟩
      have hsum : (∑ t ∈ I n, H n (I n) t w) = 1 := by
        have he := hsumH n (I n) w
        rw [hBzero, add_zero] at he
        exact he
      have hnear (t : ℝ≥0) (_ht : t ∈ I n) (hH : H n (I n) t w ≠ 0) :
          |S w t - S w tau| < eps / 2 := by
        have hbt : b ≤ t := by
          by_contra h
          have hqz := hn t (lt_of_not_ge h)
          exact hH (by dsimp only [H]; rw [hqz, zero_mul])
        have htr : t ≤ u j := by
          by_contra h
          have hm : u j ∈ (I n).filter (fun s => s < t) :=
            Finset.mem_filter.mpr ⟨hjI, lt_of_not_ge h⟩
          have hp : B n ((I n).filter (fun s => s < t)) w = 0 :=
            Finset.prod_eq_zero_iff.mpr ⟨u j, hm, by rw [hqj]; exact sub_self 1⟩
          exact hH (by dsimp only [H]; rw [hp, mul_zero])
        have hb' : (b : ℝ) ≤ (t : ℝ) := by exact_mod_cast hbt
        have ht' : (t : ℝ) ≤ (u j : ℝ) := by exact_mod_cast htr
        have hr' : (u j : ℝ) < (tau : ℝ) + d / 2 := by exact_mod_cast hj.2
        have hdist : dist t tau < d := by
          change |(t : ℝ) - (tau : ℝ)| < d
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
        exact (show dist (S w t) (S w tau) < eps / 2 from hcont hdist)
      have heq : F n w - L w = ∑ t ∈ I n, (S w t - S w tau) * H n (I n) t w := by
        dsimp only [F, V, L]
        rw [hBzero, mul_zero, add_zero]
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one]
      rw [Real.dist_eq, heq]
      calc
        |∑ t ∈ I n, (S w t - S w tau) * H n (I n) t w| ≤
            ∑ t ∈ I n, |(S w t - S w tau) * H n (I n) t w| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t ∈ I n, (eps / 2) * H n (I n) t w := by
          apply Finset.sum_le_sum
          intro t ht
          by_cases hzero : H n (I n) t w = 0
          · simp only [hzero, mul_zero, abs_zero, le_refl]
          · rw [abs_mul, abs_of_nonneg (hH01 n (I n) t w).1]
            exact mul_le_mul_of_nonneg_right (hnear t ht hzero).le (hH01 n (I n) t w).1
        _ = eps / 2 := by rw [← Finset.mul_sum, hsum, mul_one]
        _ < eps := half_lt_self heps
    exact eventually_atTop.mp hevent
  have hlim := tendsto_integral_of_dominated_convergence (μ := P) (fun _ : E => K)
    (fun n => (hVi n (I n) ((I n).sup id)).aestronglyMeasurable)
    (integrable_const K) (fun n => by
      filter_upwards [hV01 n (I n) ((I n).sup id)] with w hw
      rw [Real.norm_eq_abs, abs_of_nonneg hw.1]
      exact hw.2) hconv
  exact ⟨hLi, le_of_tendsto hlim (Eventually.of_forall fun n =>
    hfinite n (I n) ((I n).sup id) (fun t ht => Finset.le_sup (f := id) ht))⟩

end Rhone.Diffusion
