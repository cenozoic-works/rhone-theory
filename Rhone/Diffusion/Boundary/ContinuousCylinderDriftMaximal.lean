/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.Boundary.ContinuousPathHitting
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Data.Finset.Max

/-!
# Finite-horizon crossing probability from continuous cylinders with bounded drift -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction

set_option linter.unusedFintypeInType false in
theorem cylinder_additive_drift_crossing_probability_le
    {ι : Type*} [Fintype ι]
    {P : Measure C(ℝ≥0, ι → ℝ)} (hP : IsProbabilityMeasure P)
    (S : (ι → ℝ) → ℝ) (hS : Continuous S) (a c : ℝ) (hc : 0 ≤ c)
    (hNonneg : ∀ᵐ w ∂P, ∀ t : ℝ≥0, 0 ≤ S (w t))
    (hStart : ∀ᵐ w ∂P, S (w 0) = a)
    (hInt : ∀ t : ℝ≥0, Integrable (fun w => S (w t)) P)
    (hDrift : ∀ s t : ℝ≥0, s ≤ t →
      ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin k → ι → ℝ) →ᵇ ℝ,
        (∀ z, 0 ≤ h z) →
        (∫ w, (S (w t) - S (w s)) * h (fun j => w (r j)) ∂P) ≤
          c * ((t : ℝ) - s) * ∫ w, h (fun j => w (r j)) ∂P)
    (T : ℝ≥0) (eps : ℝ) (hEps : 0 < eps) :
    P {w | ∃ t : ℝ≥0, t ≤ T ∧ eps < S (w t)} ≤
      ENNReal.ofReal ((a + c * T) / eps) := by
  classical
  let E := C(ℝ≥0, ι → ℝ)
  let : IsProbabilityMeasure P := hP
  have ha : 0 ≤ a := by
    obtain ⟨w, hw, hs⟩ := (hNonneg.and hStart).exists
    simpa only [hs] using hw 0
  have hstartE : (∫ w : E, S (w 0) ∂P) = a := by
    rw [integral_congr_ae hStart]
    simp
  have hfinite (I : Finset ℝ≥0) (delta : ℝ) (hdelta : 0 < delta) :
      eps * (∫ w : E, 1 - ∏ t ∈ I,
        (1 - min (max ((S (w t) - eps) / delta) 0) 1) ∂P) ≤ a + c * (I.sup id : ℝ≥0) := by
    let q : ℝ → ℝ := fun z => min (max ((z - eps) / delta) 0) 1
    have hq0 (z : ℝ) : 0 ≤ q z := le_min (le_max_right _ _) zero_le_one
    have hq1 (z : ℝ) : q z ≤ 1 := min_le_right _ _
    have hqc : Continuous q := by dsimp only [q]; fun_prop
    have hqsoft (z : ℝ) : eps * q z ≤ z * q z := by
      by_cases hz : eps ≤ z
      · exact mul_le_mul_of_nonneg_right hz (hq0 z)
      · have hqz : q z = 0 := by
          simp only [q, max_eq_right (div_nonpos_of_nonpos_of_nonneg
            (sub_nonpos.mpr (not_le.mp hz).le) hdelta.le), min_eq_left zero_le_one]
        simp only [hqz, mul_zero, le_refl]
    let B : Finset ℝ≥0 → E → ℝ := fun J w => ∏ t ∈ J, (1 - q (S (w t)))
    have hB01 (J : Finset ℝ≥0) (w : E) : B J w ∈ Icc (0 : ℝ) 1 :=
      ⟨Finset.prod_nonneg fun t _ => sub_nonneg.mpr (hq1 _),
        Finset.prod_le_one₀ (fun t _ => sub_nonneg.mpr (hq1 _))
          (fun t _ => sub_le_self _ (hq0 _))⟩
    have hBc (J : Finset ℝ≥0) : Continuous (B J) :=
      continuous_finsetProd _ fun t _ => continuous_const.sub
        (hqc.comp (hS.comp (continuous_eval_const t)))
    have hBb (J : Finset ℝ≥0) : ∀ᵐ w ∂P, ‖B J w‖ ≤ 1 :=
      Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hB01 J w).1]
        exact (hB01 J w).2
    have hSBi (J : Finset ℝ≥0) (t : ℝ≥0) :
        Integrable (fun w : E => S (w t) * B J w) P :=
      (hInt t).mul_bdd (hBc J).aestronglyMeasurable (hBb J)
    have hSuperB (J : Finset ℝ≥0) (s t : ℝ≥0) (hst : s ≤ t)
        (hJ : ∀ j ∈ J, j ≤ s) :
        (∫ w : E, (S (w t) - S (w s)) * B J w ∂P) ≤ c * ((t : ℝ) - s) := by
      let e := Fintype.equivFin J
      let r : Fin (Fintype.card J) → ℝ≥0 := fun k => e.symm k
      let b : (Fin (Fintype.card J) → ι → ℝ) → ℝ := fun v =>
        ∏ j : J, (1 - q (S (v (e j))))
      have hb01 (v) : b v ∈ Icc (0 : ℝ) 1 :=
        ⟨Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hq1 _),
          Finset.prod_le_one₀ (fun j _ => sub_nonneg.mpr (hq1 _))
            (fun j _ => sub_le_self _ (hq0 _))⟩
      have hbc : Continuous b := continuous_finsetProd _ fun j _ =>
        continuous_const.sub (hqc.comp (hS.comp (continuous_apply (e j))))
      let h : (Fin (Fintype.card J) → ι → ℝ) →ᵇ ℝ :=
        BoundedContinuousFunction.ofNormedAddCommGroup b hbc 1 (fun v => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hb01 v).1]
          exact (hb01 v).2)
      have hrep (w : E) : h (fun k => w (r k)) = B J w := by
        change (∏ j : J, (1 - q (S (w (r (e j)))))) = B J w
        have hr (j : J) : r (e j) = j := by dsimp only [r]; rw [e.symm_apply_apply]
        simp_rw [hr]
        exact (Finset.prod_subtype J (fun _ => Iff.rfl)
          (fun t : ℝ≥0 => 1 - q (S (w t)))).symm
      have he := hDrift s t hst (Fintype.card J) r
        (fun k => hJ _ (e.symm k).property) h (fun v => (hb01 v).1)
      simp only [hrep] at he
      have hBi : Integrable (B J) P := Integrable.of_bound (hBc J).aestronglyMeasurable 1 (hBb J)
      have hb : (∫ w, B J w ∂P) ≤ 1 := by
        simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
          integral_mono_ae hBi (integrable_const (1 : ℝ))
            (Eventually.of_forall fun w => (hB01 J w).2)
      exact he.trans (mul_le_of_le_one_right (mul_nonneg hc
        (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))) hb)
    let H : Finset ℝ≥0 → ℝ≥0 → E → ℝ := fun J t w =>
      q (S (w t)) * B (J.filter (fun s => s < t)) w
    have hH01 (J : Finset ℝ≥0) (t : ℝ≥0) (w : E) : H J t w ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (hq0 _) (hB01 _ w).1,
        (mul_le_mul (hq1 _) (hB01 _ w).2 (hB01 _ w).1 zero_le_one).trans_eq (one_mul 1)⟩
    have hHc (J : Finset ℝ≥0) (t : ℝ≥0) : Continuous (H J t) :=
      (hqc.comp (hS.comp (continuous_eval_const t))).mul (hBc _)
    have hSHi (J : Finset ℝ≥0) (t : ℝ≥0) :
        Integrable (fun w : E => S (w t) * H J t w) P :=
      (hInt t).mul_bdd (hHc J t).aestronglyMeasurable (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hH01 J t w).1]
        exact (hH01 J t w).2)
    let V : Finset ℝ≥0 → ℝ≥0 → E → ℝ := fun J T w =>
      (∑ t ∈ J, S (w t) * H J t w) + S (w T) * B J w
    have hVi (J : Finset ℝ≥0) (T : ℝ≥0) : Integrable (V J T) P :=
      (integrable_finsetSum J (fun t _ => hSHi J t)).add (hSBi J T)
    have hVbound : ∀ J : Finset ℝ≥0, ∀ T : ℝ≥0, (∀ t ∈ J, t ≤ T) →
        (∫ w : E, V J T w ∂P) ≤ a + c * T := by
      intro J
      induction J using Finset.induction_on_max with
      | empty =>
        intro T _
        have he := hSuperB ∅ 0 T zero_le (fun _ ht => by simp at ht)
        simp only [B, Finset.prod_empty, mul_one] at he
        rw [integral_sub (hInt T) (hInt 0), hstartE] at he
        simpa only [V, B, Finset.sum_empty, Finset.prod_empty, zero_add, mul_one] using
          (show (∫ w : E, S (w T) ∂P) ≤ a + c * T by simpa [add_comm] using he)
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
            V J t w + (S (w T) - S (w t)) * B (insert t J) w := by
          have hBt : B (insert t J) w = (1 - q (S (w t))) * B J w := by
            dsimp only [B]
            rw [Finset.prod_insert htJ]
          have hHt : H (insert t J) t w = q (S (w t)) * B J w := by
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
          have hsum : (∑ j ∈ J, S (w j) * H (insert t J) j w) =
              ∑ j ∈ J, S (w j) * H J j w :=
            Finset.sum_congr rfl fun j hj => by rw [hHs j hj]
          dsimp only [V]
          rw [Finset.sum_insert htJ, hsum, hHt, hBt]
          ring
        have hii : Integrable (fun w : E => (S (w T) - S (w t)) * B (insert t J) w) P :=
          ((hInt T).sub (hInt t)).mul_bdd (hBc _).aestronglyMeasurable (hBb _)
        have hsum := integral_add (hVi J t) hii
        change (∫ w : E, V J t w + (S (w T) - S (w t)) * B (insert t J) w ∂P) =
          (∫ w : E, V J t w ∂P) +
            ∫ w : E, (S (w T) - S (w t)) * B (insert t J) w ∂P at hsum
        rw [integral_congr_ae (Eventually.of_forall hinsert), hsum]
        have hi := ih t hbefore
        linarith
    have hsumH (w : E) : (∑ t ∈ I, H I t w) = 1 - B I w := by
      have he := Finset.prod_add_ordered' I (fun t => 1 - q (S (w t))) (fun t => q (S (w t)))
      simp only [sub_add_cancel, Finset.prod_const_one, mul_one] at he
      dsimp only [H, B]
      linarith
    have hcuti : Integrable (fun w : E => 1 - B I w) P :=
      Integrable.of_bound (continuous_const.sub (hBc I)).aestronglyMeasurable 1
        (Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hB01 I w).2)]
          exact sub_le_self _ (hB01 I w).1)
    have hpoint : ∀ᵐ w ∂P, eps * (1 - B I w) ≤ V I (I.sup id) w := by
      filter_upwards [hNonneg] with w hw
      calc
        eps * (1 - B I w) = ∑ t ∈ I, eps * H I t w := by
          rw [← hsumH, Finset.mul_sum]
        _ ≤ ∑ t ∈ I, S (w t) * H I t w := by
          apply Finset.sum_le_sum
          intro t ht
          have he := mul_le_mul_of_nonneg_right (hqsoft (S (w t)))
            (hB01 (I.filter (fun s => s < t)) w).1
          simpa only [H, mul_assoc] using he
        _ ≤ V I (I.sup id) w := le_add_of_nonneg_right
          (mul_nonneg (hw _) (hB01 I w).1)
    have he := (integral_mono_ae (hcuti.const_mul eps) (hVi I (I.sup id)) hpoint).trans
      (hVbound I (I.sup id) (fun t ht => Finset.le_sup (f := id) ht))
    rw [integral_const_mul] at he
    exact he
  let : Nonempty (Icc (0 : ℝ≥0) T) := ⟨⟨0, zero_le, zero_le⟩⟩
  obtain ⟨v, hv⟩ := TopologicalSpace.exists_dense_seq (Icc (0 : ℝ≥0) T)
  let u : ℕ → ℝ≥0 := fun n => v n
  let A : Set E := {w | ∃ t : ℝ≥0, t ≤ T ∧ eps < S (w t)}
  have hAeq : A = {w | ∃ n : ℕ, eps < S (w (u n))} := by
    ext w
    constructor
    · rintro ⟨t, htT, ht⟩
      have hop : IsOpen {z : Icc (0 : ℝ≥0) T | eps < S (w z)} :=
        isOpen_lt continuous_const ((hS.comp w.continuous).comp continuous_subtype_val)
      exact hv.exists_mem_open hop ⟨⟨t, zero_le, htT⟩, ht⟩
    · rintro ⟨n, hn⟩
      exact ⟨u n, (v n).property.2, hn⟩
  have hAm : MeasurableSet A := by
    rw [hAeq]
    have he : {w : E | ∃ n : ℕ, eps < S (w (u n))} =
        ⋃ n : ℕ, {w : E | eps < S (w (u n))} := by ext w; simp
    rw [he]
    apply MeasurableSet.iUnion
    intro n
    exact (isOpen_lt (continuous_const : Continuous (fun _ : E => eps))
      (hS.comp (continuous_eval_const (u n)))).measurableSet
  let I : ℕ → Finset ℝ≥0 := fun n => (Finset.range (n + 1)).image u
  let delta : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let F : ℕ → E → ℝ := fun n w => 1 - ∏ t ∈ I n,
    (1 - min (max ((S (w t) - eps) / delta n) 0) 1)
  have hdp (n : ℕ) : 0 < delta n := by dsimp only [delta]; positivity
  have hF01 (n : ℕ) (w : E) : F n w ∈ Icc (0 : ℝ) 1 := by
    have hp0 : 0 ≤ ∏ t ∈ I n,
        (1 - min (max ((S (w t) - eps) / delta n) 0) 1) :=
      Finset.prod_nonneg fun t _ => sub_nonneg.mpr (min_le_right _ _)
    have hp1 : (∏ t ∈ I n,
        (1 - min (max ((S (w t) - eps) / delta n) 0) 1)) ≤ 1 :=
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
      have hmem : u j ∈ I n := Finset.mem_image.mpr
        ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
      have hq : min (max ((S (w (u j)) - eps) / delta n) 0) 1 = 1 :=
        min_eq_right ((le_div_iff₀ (hdp n)).mpr (by linarith) |>.trans (le_max_left _ _))
      have hp : (∏ t ∈ I n,
          (1 - min (max ((S (w t) - eps) / delta n) 0) 1)) = 0 :=
        Finset.prod_eq_zero_iff.mpr ⟨u j, hmem, by rw [hq]; exact sub_self 1⟩
      simp only [F, hp, sub_zero]
    · rw [Set.indicator_of_notMem hw]
      have hall (n : ℕ) : F n w = 0 := by
        dsimp only [F]
        have hq (t : ℝ≥0) (_ht : t ∈ I n) :
            min (max ((S (w t) - eps) / delta n) 0) 1 = 0 := by
          have hz : S (w t) ≤ eps := le_of_not_gt fun hz => hw ⟨t, (by
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp _ht
            exact (v j).property.2), hz⟩
          rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) (hdp n).le)]
          exact min_eq_left zero_le_one
        have hp : (∏ t ∈ I n,
            (1 - min (max ((S (w t) - eps) / delta n) 0) 1)) = 1 := by
          apply Finset.prod_eq_one
          intro t ht
          rw [hq t ht, sub_zero]
        rw [hp, sub_self]
      simpa only [hall] using tendsto_const_nhds
  have hlim := tendsto_integral_of_dominated_convergence (μ := P) (fun _ : E => (1 : ℝ))
    (fun n => (hFc n).aestronglyMeasurable) (integrable_const 1) hFbound
    (Eventually.of_forall hconv)
  have hmass : eps * P.real A ≤ a + c * T := by
    have he := le_of_tendsto (hlim.const_mul eps)
      (Eventually.of_forall fun n => by
        have hh := hfinite (I n) (delta n) (hdp n)
        have hs : (I n).sup id ≤ T := by
          apply Finset.sup_le
          intro t ht
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
          exact (v j).property.2
        exact hh.trans (add_le_add_right
          (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs) hc) a))
    have hi := integral_indicator_const (μ := P) (1 : ℝ) hAm
    change (∫ w, A.indicator (fun _ => (1 : ℝ)) w ∂P) = P.real A * 1 at hi
    rw [mul_one] at hi
    rw [hi] at he
    exact he
  have hreal : P.real A ≤ (a + c * T) / eps := (le_div_iff₀ hEps).mpr (by nlinarith)
  apply (ENNReal.toReal_le_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (div_nonneg (add_nonneg ha (mul_nonneg hc T.coe_nonneg)) hEps.le)]
  exact hreal

end Rhone.Diffusion
