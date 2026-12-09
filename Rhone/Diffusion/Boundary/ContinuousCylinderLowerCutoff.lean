/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.Boundary.ContinuousPathHitting
public import Rhone.Diffusion.ChainPathLimit
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Lower-boundary cutoff estimate for coordinate supermartingales -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Polynomial Filter Topology Set Rhone.Probability
open scoped NNReal BoundedContinuousFunction

theorem integral_lower_boundary_cutoff_le_of_coordinate_supermartingale
    {P : Measure C(ℝ≥0, ℝ)} [IsProbabilityMeasure P]
    (hmem : ∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ Set.Icc (0 : ℝ) 1)
    (hSuper : ∀ s t : ℝ≥0, s ≤ t →
      ∀ k : ℕ, ∀ r : Fin k → ℝ≥0, (∀ j, r j ≤ s) →
      ∀ h : (Fin k → ℝ) →ᵇ ℝ, (∀ z, 0 ≤ h z) →
        (∫ w, (w t-w s)*h (fun j => w (r j)) ∂P) ≤ 0)
    (T : ℝ≥0) {eps : ℝ} (heps : 0 < eps) :
    (∫ w, clampUnit (w T) * max (1-wfPathMinDist 0 T w/eps) 0 ∂P) ≤ eps := by
  classical
  let d : ℝ → ℝ := clampUnit
  let q : ℝ → ℝ := fun z => max (1 - d z / eps) 0
  have hd0 (z : ℝ) : 0 ≤ d z := (clampUnit_mem z).1
  have hd1 (z : ℝ) : d z ≤ 1 := (clampUnit_mem z).2
  have hdc : Continuous d := continuous_clampUnit
  have hqc : Continuous q := (continuous_const.sub (hdc.div_const eps)).max continuous_const
  have hq0 (z : ℝ) : 0 ≤ q z := le_max_right _ _
  have hq1 (z : ℝ) : q z ≤ 1 :=
    max_le (sub_le_self _ (div_nonneg (hd0 z) heps.le)) zero_le_one
  have hsoft (z : ℝ) : d z * q z ≤ eps * q z := by
    by_cases hz : d z ≤ eps
    · exact mul_le_mul_of_nonneg_right hz (hq0 z)
    · have hh : 1 - d z / eps ≤ 0 := by
        have hdiv : (1 : ℝ) ≤ d z / eps :=
          (le_div_iff₀ heps).2 (by linarith [not_le.mp hz])
        linarith
      have hqz : q z = 0 := max_eq_right hh
      simp only [hqz, mul_zero, le_refl]
  let D : ℝ≥0 → C(ℝ≥0, ℝ) →ᵇ ℝ := fun t =>
    BoundedContinuousFunction.ofNormedAddCommGroup (fun w => d (w t))
      (hdc.comp (continuous_eval_const t)) 1
      (fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (hd0 _)]; exact hd1 _)
  have hfinite (I : Finset ℝ≥0) (hI : ∀ t ∈ I, t ≤ T) :
      (∫ w, d (w T) * (1 - ∏ t ∈ I, (1 - q (w t))) ∂P) ≤ eps := by
    let W : (I → ℝ) → I → ℝ := fun v i =>
      q (v i) * ∏ j ∈ Finset.univ.filter (fun j : I => j < i), (1 - q (v j))
    let H : I → C(ℝ≥0, ℝ) → ℝ := fun i w => W (fun j => w j) i
    have hW (v : I → ℝ) (i : I) : W v i ∈ Icc (0 : ℝ) 1 := by
      have hp0 : 0 ≤ ∏ j ∈ Finset.univ.filter (fun j : I => j < i), (1 - q (v j)) :=
        Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hq1 _)
      have hp1 : (∏ j ∈ Finset.univ.filter (fun j : I => j < i), (1 - q (v j))) ≤ 1 :=
        Finset.prod_le_one₀ (fun j _ => sub_nonneg.mpr (hq1 _))
          (fun j _ => sub_le_self _ (hq0 _))
      constructor
      · exact mul_nonneg (hq0 _) hp0
      · calc W v i ≤ 1 * 1 := mul_le_mul (hq1 _) hp1 hp0 zero_le_one
             _ = 1 := one_mul 1
    have hWc (i : I) : Continuous (fun v : I → ℝ => W v i) :=
      (hqc.comp (continuous_apply i)).mul
        (continuous_finsetProd _ fun j _ => continuous_const.sub (hqc.comp (continuous_apply j)))
    have hHc (i : I) : Continuous (H i) := by
      change Continuous (fun w : C(ℝ≥0, ℝ) => q (w i) *
        ∏ j ∈ Finset.univ.filter (fun j : I => j < i), (1 - q (w j)))
      apply Continuous.mul
      · exact hqc.comp (continuous_eval_const (i : ℝ≥0))
      · apply continuous_finsetProd
        intro j hj
        exact continuous_const.sub (hqc.comp (continuous_eval_const (j : ℝ≥0)))
    let BH : I → C(ℝ≥0, ℝ) →ᵇ ℝ := fun i =>
      BoundedContinuousFunction.ofNormedAddCommGroup (H i) (hHc i) 1
        (fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (hW (fun j => w j) i).1]
                     exact (hW (fun j => w j) i).2)
    have hIH (i : I) : Integrable (H i) P := (BH i).integrable P
    have hIDH (i : I) (t : ℝ≥0) : Integrable (fun w => d (w t) * H i w) P :=
      (D t * BH i).integrable P
    have hsum (w : C(ℝ≥0, ℝ)) :
        ∑ i : I, H i w = 1 - ∏ i : I, (1 - q (w i)) := by
      have hp := Finset.prod_add_ordered' (Finset.univ : Finset I)
        (fun i => 1 - q (w i)) (fun i => q (w i))
      simp only [sub_add_cancel, Finset.prod_const_one, mul_one] at hp
      dsimp only [H, W]
      linarith
    have hsum1 (w : C(ℝ≥0, ℝ)) : (∑ i : I, H i w) ≤ 1 := by
      rw [hsum]
      have hp : 0 ≤ ∏ i : I, (1 - q (w i)) :=
        Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hq1 _)
      linarith
    have hmean (i : I) :
        (∫ w, d (w T) * H i w ∂P) ≤ ∫ w, d (w i) * H i w ∂P := by
      let E := Fintype.equivFin I
      let r : Fin (Fintype.card I) → ℝ≥0 := fun k => min (E.symm k : ℝ≥0) (i : ℝ≥0)
      have hvc : Continuous (fun v : Fin (Fintype.card I) → ℝ => fun j : I => v (E j)) :=
        continuous_pi fun j => continuous_apply (E j)
      let b : (Fin (Fintype.card I) → ℝ) →ᵇ ℝ :=
        BoundedContinuousFunction.ofNormedAddCommGroup
          (fun v => W (fun j => v (E j)) i)
          ((hWc i).comp hvc) 1
          (fun v => by rw [Real.norm_eq_abs, abs_of_nonneg (hW (fun j => v (E j)) i).1]
                       exact (hW (fun j => v (E j)) i).2)
      have hr (k : Fin (Fintype.card I)) : r k ≤ (i : ℝ≥0) := min_le_right _ _
      have hrep (w : C(ℝ≥0, ℝ)) : b (fun k => w (r k)) = H i w := by
        change W (fun j => w (r (E j))) i = H i w
        have hre (j : I) : r (E j) = min (j : ℝ≥0) (i : ℝ≥0) := by
          dsimp only [r]
          rw [E.symm_apply_apply]
        simp_rw [hre]
        dsimp only [W, H]
        rw [min_self]
        congr 1
        apply Finset.prod_congr rfl
        intro j hj
        have hji : j < i := (Finset.mem_filter.mp hj).2
        rw [min_eq_left (show (j : ℝ≥0) ≤ i from hji.le)]
      have hm := hSuper (i : ℝ≥0) T (hI i i.property) (Fintype.card I) r hr b
        (fun v => (hW (fun j => v (E j)) i).1)
      simp_rw [hrep] at hm
      have hdelta : (∫ w, (d (w T) - d (w i)) * H i w ∂P) ≤ 0 := by
        calc
          _ = ∫ w, (w T - w i) * H i w ∂P :=
            integral_congr_ae (hmem.mono fun w hw => by
              dsimp only [d]
              rw [clampUnit_of_mem (hw T), clampUnit_of_mem (hw i)])
          _ ≤ 0 := hm
      have he (w : C(ℝ≥0, ℝ)) : (d (w T) - d (w i)) * H i w =
          d (w T) * H i w - d (w i) * H i w := by ring
      simp_rw [he] at hdelta
      rw [integral_sub (hIDH i T) (hIDH i i)] at hdelta
      exact sub_nonpos.mp hdelta
    have hpt (i : I) (w : C(ℝ≥0, ℝ)) : d (w i) * H i w ≤ eps * H i w := by
      have hp0 : 0 ≤ ∏ j ∈ Finset.univ.filter (fun j : I => j < i), (1 - q (w j)) :=
        Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hq1 _)
      dsimp only [H, W]
      calc
        _ = (d (w i) * q (w i)) *
            (∏ j ∈ Finset.univ.filter (fun j : I => j < i), (1 - q (w j))) := by ring
        _ ≤ (eps * q (w i)) *
            (∏ j ∈ Finset.univ.filter (fun j : I => j < i), (1 - q (w j))) :=
          mul_le_mul_of_nonneg_right (hsoft _) hp0
        _ = _ := by ring
    have hIsum : Integrable (fun w => ∑ i : I, H i w) P :=
      integrable_finsetSum _ fun i _ => hIH i
    have hsumInt : (∫ w, ∑ i : I, H i w ∂P) ≤ 1 := by
      calc
        _ ≤ ∫ _w, (1 : ℝ) ∂P := integral_mono hIsum (integrable_const _) hsum1
        _ = 1 := by simp
    have he (w : C(ℝ≥0, ℝ)) : d (w T) * (1 - ∏ t ∈ I, (1 - q (w t))) =
        ∑ i : I, d (w T) * H i w := by
      rw [← Finset.prod_coe_sort I, ← hsum, Finset.mul_sum]
    calc
      _ = ∫ w, ∑ i : I, d (w T) * H i w ∂P :=
        integral_congr_ae (Eventually.of_forall he)
      _ = ∑ i : I, ∫ w, d (w T) * H i w ∂P :=
        integral_finsetSum _ fun i _ => hIDH i T
      _ ≤ ∑ i : I, ∫ w, d (w i) * H i w ∂P :=
        Finset.sum_le_sum fun i _ => hmean i
      _ ≤ ∑ i : I, ∫ w, eps * H i w ∂P :=
        Finset.sum_le_sum fun i _ =>
          integral_mono (hIDH i i) ((hIH i).const_mul eps) (hpt i)
      _ = eps * (∫ w, ∑ i : I, H i w ∂P) := by
        simp_rw [integral_const_mul]
        rw [← Finset.mul_sum, integral_finsetSum _ fun i _ => hIH i]
      _ ≤ eps * 1 := mul_le_mul_of_nonneg_left hsumInt heps.le
      _ = eps := mul_one _
  have : Nonempty (Icc (0 : ℝ≥0) T) := ⟨⟨0, bot_le, bot_le⟩⟩
  obtain ⟨r, hr⟩ := TopologicalSpace.exists_dense_seq (Icc (0 : ℝ≥0) T)
  let M : ℕ → C(ℝ≥0, ℝ) → ℝ := fun N w =>
    wfDensePrefixMin r (fun u => |w u - (0 : ℝ)|) N
  let F : ℕ → C(ℝ≥0, ℝ) → ℝ := fun N w =>
    d (w T) * max (1 - M N w / eps) 0
  have hM0 (N : ℕ) (w : C(ℝ≥0, ℝ)) : 0 ≤ M N w := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨j, rfl⟩
    exact abs_nonneg _
  have hMc (N : ℕ) : Continuous (M N) := by
    have hj : Continuous (fun p : C(ℝ≥0, ℝ) × Fin (N + 1) => |p.1 (r p.2.val) - (0 : ℝ)|) :=
      (continuous_eval.comp (continuous_fst.prodMk
        ((continuous_of_discreteTopology : Continuous (fun j : Fin (N + 1) =>
          (r j.val : ℝ≥0))).comp continuous_snd))).sub continuous_const |>.abs
    simpa only [M, wfDensePrefixMin, Set.image_univ] using
      (isCompact_univ : IsCompact (univ : Set (Fin (N + 1)))).continuous_sInf hj
  have hFc (N : ℕ) : Continuous (F N) :=
    (hdc.comp (continuous_eval_const T)).mul
      ((continuous_const.sub ((hMc N).div_const eps)).max continuous_const)
  have hFbound (N : ℕ) (w : C(ℝ≥0, ℝ)) : ‖F N w‖ ≤ 1 := by
    have hcut0 : 0 ≤ max (1 - M N w / eps) 0 := le_max_right _ _
    have hcut1 : max (1 - M N w / eps) 0 ≤ 1 :=
      max_le (sub_le_self _ (div_nonneg (hM0 N w) heps.le)) zero_le_one
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hd0 _) hcut0)]
    calc F N w ≤ 1 * 1 := mul_le_mul (hd1 _) hcut1 hcut0 zero_le_one
         _ = 1 := one_mul 1
  have hFI (N : ℕ) : Integrable (F N) P :=
    Integrable.of_bound (hFc N).aestronglyMeasurable 1 (Eventually.of_forall (hFbound N))
  have hFle (N : ℕ) : (∫ w, F N w ∂P) ≤ eps := by
    let I : Finset ℝ≥0 := (Finset.range (N + 1)).image (fun j => (r j : ℝ≥0))
    have hI (t : ℝ≥0) (ht : t ∈ I) : t ≤ T := by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
      exact (r j).property.2
    let G : C(ℝ≥0, ℝ) → ℝ := fun w => d (w T) * (1 - ∏ t ∈ I, (1 - q (w t)))
    have hGprod (w : C(ℝ≥0, ℝ)) :
        (∏ t ∈ I, (1 - q (w t))) ∈ Icc (0 : ℝ) 1 :=
      ⟨Finset.prod_nonneg fun t _ => sub_nonneg.mpr (hq1 _),
        Finset.prod_le_one₀ (fun t _ => sub_nonneg.mpr (hq1 _))
          (fun t _ => sub_le_self _ (hq0 _))⟩
    have hGc : Continuous G :=
      (hdc.comp (continuous_eval_const T)).mul
        (continuous_const.sub (continuous_finsetProd I fun t _ =>
          continuous_const.sub (hqc.comp (continuous_eval_const t))))
    have hGI : Integrable G P := Integrable.of_bound hGc.aestronglyMeasurable 1
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hd0 _) (by linarith [(hGprod w).2]))]
        calc G w ≤ 1 * 1 :=
              mul_le_mul (hd1 _) (by linarith [(hGprod w).1])
                (by linarith [(hGprod w).2]) zero_le_one
             _ = 1 := one_mul 1)
    have hFG : F N ≤ᵐ[P] G := by
      filter_upwards [hmem] with w hw
      have hK : IsCompact (Set.range (fun j : Fin (N + 1) => |w (r j.val) - (0 : ℝ)|)) :=
        (Set.finite_range _).isCompact
      obtain ⟨j, hj⟩ := hK.sInf_mem (Set.range_nonempty _)
      change |w (r j.val) - (0 : ℝ)| = M N w at hj
      have hji : (r j.val : ℝ≥0) ∈ I :=
        Finset.mem_image.mpr ⟨j.val, Finset.mem_range.mpr j.isLt, rfl⟩
      have hp : (∏ t ∈ I, (1 - q (w t))) ≤ 1 - q (w (r j.val)) := by
        have hp := Finset.prod_le_prod_of_subset_of_le_one₀
          (Finset.singleton_subset_iff.mpr hji)
          (fun t _ => sub_nonneg.mpr (hq1 (w t)))
          (fun t _ _ => sub_le_self _ (hq0 (w t)))
        simpa using hp
      have hmin : max (1 - M N w / eps) 0 = q (w (r j.val)) := by
        dsimp only [q, d]
        rw [clampUnit_of_mem (hw _)]
        rw [← abs_of_nonneg (hw _).1, ← sub_zero (w (r j.val)), hj]
      dsimp only [F, G]
      rw [hmin]
      exact mul_le_mul_of_nonneg_left (by linarith) (hd0 _)
    exact (integral_mono_ae (hFI N) hGI hFG).trans (hfinite I hI)
  have hlim : ∀ w : C(ℝ≥0, ℝ), Tendsto (fun N => F N w) atTop
      (𝓝 (d (w T) * max (1 - wfPathMinDist 0 T w / eps) 0)) := by
    intro w
    have hm := tendsto_wfDensePrefixMin T r hr (fun u => |w u - (0 : ℝ)|)
      ((w.continuous.sub continuous_const).abs)
    change Tendsto (fun N => d (w T) *
      max (1 - wfDensePrefixMin r (fun u => |w u - (0 : ℝ)|) N / eps) 0) atTop
      (𝓝 (d (w T) * max (1 - sInf ((fun u => |w u - (0 : ℝ)|) '' Icc 0 T) / eps) 0))
    exact (tendsto_const_nhds (x := d (w T))).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).sub (hm.div_const eps)).max
        (tendsto_const_nhds (x := (0 : ℝ))))
  have hIntlim := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => (1 : ℝ))
    (fun N => (hFc N).aestronglyMeasurable) (integrable_const (1 : ℝ))
    (fun N => Eventually.of_forall (hFbound N)) (Eventually.of_forall hlim)
  exact le_of_tendsto hIntlim (Eventually.of_forall hFle)

end Rhone.Diffusion
