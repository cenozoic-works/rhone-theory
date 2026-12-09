/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.PhysicalSampleOccupation
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Finite-part all-sample occupation limits -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Filter Topology Set Probability
open scoped NNReal ENNReal BoundedContinuousFunction

theorem kimura_allSampleEntrance_difference_tendsto
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Filter.Tendsto
      (fun sigma : ℝ =>
        (∫ y in (0 : ℝ)..1, kimuraOccupationEntranceDensity sigma y * y ^ n) -
          (∫ y in (0 : ℝ)..1, kimuraOccupationEntranceDensity sigma y * y ^ m))
      Filter.atTop
      (nhds ((harmonic (m - 1) - harmonic (n - 1) : ℚ) : ℝ)) := by
  let G : ℕ → ℝ → ℝ := fun r y => ∑ j ∈ Finset.range r, y ^ j
  let g : ℝ → ℝ := fun y => G (m - 1) y - G (n - 1) y
  have hGc (r : ℕ) : Continuous (G r) := by dsimp only [G]; fun_prop
  have hgc : Continuous g := (hGc (m - 1)).sub (hGc (n - 1))
  have hGeom (r : ℕ) (y : ℝ) : G r y * (1 - y) = 1 - y ^ r :=
    geom_sum_mul_neg y r
  have hfactor (y : ℝ) : y ^ n - y ^ m = y * (1 - y) * g y := by
    have hpn : y ^ n = y * y ^ (n - 1) := by
      rw [mul_comm, ← pow_succ, show n - 1 + 1 = n by omega]
    have hpm : y ^ m = y * y ^ (m - 1) := by
      rw [mul_comm, ← pow_succ, show m - 1 + 1 = m by omega]
    calc
      _ = y * (y ^ (n - 1) - y ^ (m - 1)) := by rw [hpn, hpm]; ring
      _ = y * ((G (m - 1) y - G (n - 1) y) * (1 - y)) := by
        rw [sub_mul, hGeom, hGeom]
        ring
      _ = _ := by dsimp only [g]; ring
  have hGb (r : ℕ) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      G r y ∈ Icc (0 : ℝ) (r : ℝ) := by
    constructor
    · exact Finset.sum_nonneg (fun j _ => pow_nonneg hy.1 j)
    · calc
        G r y ≤ ∑ _j ∈ Finset.range r, (1 : ℝ) :=
          Finset.sum_le_sum (fun j _ => pow_le_one₀ hy.1 hy.2)
        _ = _ := by simp
  have hgb (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      |g y| ≤ (m : ℝ) + (n : ℝ) := by
    have hGm := hGb (m - 1) y ⟨hy.1.le, hy.2.le⟩
    have hGn := hGb (n - 1) y ⟨hy.1.le, hy.2.le⟩
    have hmp : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    have hnp : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    calc
      |g y| ≤ |G (m - 1) y| + |G (n - 1) y| := abs_sub _ _
      _ = G (m - 1) y + G (n - 1) y := by
        rw [abs_of_nonneg hGm.1, abs_of_nonneg hGn.1]
      _ ≤ _ := add_le_add (hGm.2.trans hmp) (hGn.2.trans hnp)
  have hDm (sigma : ℝ) : Measurable (kimuraOccupationEntranceDensity sigma) := by
    have hc := (kimuraFixationFn_geometry sigma).1
    have hdc : Continuous (deriv (kimuraFixationFn sigma)) :=
      (hc.deriv' (n := 1)).continuous
    exact ((measurable_const.mul (measurable_const.sub hc.continuous.measurable)).div
      ((measurable_id.mul (measurable_const.sub measurable_id)).mul hdc.measurable))
  have hqc : Continuous (fun y : ℝ => y ^ n - y ^ m) := by fun_prop
  have hcancel (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      (1 / (y * (1 - y))) * (y ^ n - y ^ m) = g y := by
    rw [hfactor]
    field_simp [hy.1.ne', (sub_pos.mpr hy.2).ne']
  have hbound (sigma y : ℝ) (hs : 0 ≤ sigma) (hy : y ∈ Ioo (0 : ℝ) 1) :
      ‖kimuraOccupationEntranceDensity sigma y * (y ^ n - y ^ m)‖ ≤
        (m : ℝ) + (n : ℝ) := by
    have hd := (kimuraOccupationEntranceDensity_selection_bounds sigma y hy).1 hs
    have hd0 : 0 ≤ kimuraOccupationEntranceDensity sigma y :=
      (one_div_pos.mpr hy.1).le.trans hd.1
    have hq : 0 < y * (1 - y) := mul_pos hy.1 (sub_pos.mpr hy.2)
    have hb : kimuraOccupationEntranceDensity sigma y * (y * (1 - y)) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg hd0 hq.le, ?_⟩
      calc
        _ ≤ (1 / (y * (1 - y))) * (y * (1 - y)) :=
          mul_le_mul_of_nonneg_right hd.2 hq.le
        _ = 1 := div_mul_cancel₀ (1 : ℝ) hq.ne'
    rw [hfactor]
    have he : kimuraOccupationEntranceDensity sigma y * (y * (1 - y) * g y) =
        (kimuraOccupationEntranceDensity sigma y * (y * (1 - y))) * g y := by ring
    rw [he, Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1]
    calc
      _ ≤ 1 * |g y| := mul_le_mul_of_nonneg_right hb.2 (abs_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using hgb y hy
  have hlim : Tendsto (fun sigma : ℝ =>
      ∫ y in Ioo (0 : ℝ) 1, kimuraOccupationEntranceDensity sigma y * (y ^ n - y ^ m))
      atTop (nhds (∫ y in Ioo (0 : ℝ) 1, g y)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (m : ℝ) + (n : ℝ))
    · exact Eventually.of_forall fun sigma =>
        ((hDm sigma).mul hqc.measurable).aestronglyMeasurable.restrict
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with sigma hs
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact hbound sigma y hs hy
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [← hcancel y hy]
      exact (kimuraOccupationEntranceDensity_tendsto_atTop y hy).mul_const (y ^ n - y ^ m)
  have hGint (r : ℕ) : (∫ y in (0 : ℝ)..1, G r y) = (harmonic r : ℝ) := by
    dsimp only [G]
    rw [intervalIntegral.integral_finsetSum (f := fun (j : ℕ) (y : ℝ) => y ^ j)
      (fun j _ => (by fun_prop : Continuous (fun y : ℝ => y ^ j)).intervalIntegrable 0 1)]
    rw [harmonic]
    push_cast
    apply Finset.sum_congr rfl
    intro j hj
    simp only [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero j), sub_zero, one_div]
  have hgint : (∫ y in (0 : ℝ)..1, g y) =
      ((harmonic (m - 1) - harmonic (n - 1) : ℚ) : ℝ) := by
    dsimp only [g]
    rw [intervalIntegral.integral_sub ((hGc (m - 1)).intervalIntegrable 0 1)
      ((hGc (n - 1)).intervalIntegrable 0 1), hGint, hGint]
    push_cast
    rfl
  have hlim' : Tendsto (fun sigma : ℝ =>
      ∫ y in (0 : ℝ)..1, kimuraOccupationEntranceDensity sigma y * (y ^ n - y ^ m))
      atTop (nhds ((harmonic (m - 1) - harmonic (n - 1) : ℚ) : ℝ)) := by
    have ht : Tendsto (fun sigma : ℝ =>
        ∫ y in (0 : ℝ)..1, kimuraOccupationEntranceDensity sigma y * (y ^ n - y ^ m))
        atTop (nhds (∫ y in (0 : ℝ)..1, g y)) := by
      simpa only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
        using hlim
    rwa [hgint] at ht
  apply hlim'.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with sigma hs
  have hin := (kimura_allSampleEntrance_scaled_log_error_bound n hn sigma hs).1
  have him := (kimura_allSampleEntrance_scaled_log_error_bound m hm sigma hs).1
  calc
    _ = ∫ y in (0 : ℝ)..1,
        (kimuraOccupationEntranceDensity sigma y * y ^ n -
          kimuraOccupationEntranceDensity sigma y * y ^ m) :=
      intervalIntegral.integral_congr (fun y _ => by ring)
    _ = _ := intervalIntegral.integral_sub hin him

theorem wrightFisher_physical_allSample_difference_iterated_limit_exists :
    ∃ P : ℝ → ℝ → Measure C(ℝ≥0, ℝ),
      let W : ℝ → ℝ → ℕ → ℕ → ℝ → ℝ := fun sigma theta n m delta =>
        (theta / (2 * delta)) *
          (∫ w, ((∫ t in (0 : ℝ)..(wfFirstBoundaryTime w).toReal,
            (w t.toNNReal) ^ n) -
            (∫ t in (0 : ℝ)..(wfFirstBoundaryTime w).toReal,
              (w t.toNNReal) ^ m)) ∂P sigma delta)
      (∀ sigma delta : ℝ, delta ∈ Set.Ioo (0 : ℝ) 1 →
        IsWrightFisherSelectionMutationDiffusionLaw sigma 0 0 delta (P sigma delta)) ∧
      (∀ (sigma : ℝ) (n m : ℕ), 1 ≤ n → 1 ≤ m →
        ∀ delta : ℝ, delta ∈ Set.Ioo (0 : ℝ) 1 →
          Integrable (fun w =>
            (∫ t in (0 : ℝ)..(wfFirstBoundaryTime w).toReal, (w t.toNNReal) ^ n) -
              (∫ t in (0 : ℝ)..(wfFirstBoundaryTime w).toReal, (w t.toNNReal) ^ m))
            (P sigma delta)) ∧
      (∀ (sigma theta : ℝ) (n m : ℕ), 0 ≤ theta → 1 ≤ n → 1 ≤ m →
        Filter.Tendsto (W sigma theta n m)
          (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
          (nhds (theta *
            ((∫ y in (0 : ℝ)..1, kimuraOccupationEntranceDensity sigma y * y ^ n) -
              (∫ y in (0 : ℝ)..1, kimuraOccupationEntranceDensity sigma y * y ^ m))))) ∧
      (∀ (theta : ℝ) (n m : ℕ), 0 ≤ theta → 1 ≤ n → 1 ≤ m →
        Filter.Tendsto
          (fun sigma : ℝ => Filter.limUnder
            (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (W sigma theta n m))
          Filter.atTop
          (nhds (theta * ((harmonic (m - 1) - harmonic (n - 1) : ℚ) : ℝ)))) := by
  classical
  obtain ⟨P, hLaw, hBaseInt, hPhysical, _, _, _⟩ :=
    wrightFisher_physical_sample_occupation_iterated_limits_exists
  let Z : ℕ → C(ℝ≥0, ℝ) → ℝ := fun r w =>
    ∫ t in (0 : ℝ)..(wfFirstBoundaryTime w).toReal, (w t.toNNReal) ^ r
  let W : ℝ → ℝ → ℕ → ℕ → ℝ → ℝ := fun sigma theta n m delta =>
    (theta / (2 * delta)) * (∫ w, Z n w - Z m w ∂P sigma delta)
  have hMonoInt (sigma : ℝ) (r : ℕ) (hr : 1 ≤ r)
      (delta : ℝ) (hd : delta ∈ Ioo (0 : ℝ) 1) :
      Integrable (Z r) (P sigma delta) := by
    simpa only [Z, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, mul_one]
      using hBaseInt sigma r r hr le_rfl delta hd
  have hCostInt (sigma : ℝ) (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
      (delta : ℝ) (hd : delta ∈ Ioo (0 : ℝ) 1) :
      Integrable (fun w => Z n w - Z m w) (P sigma delta) :=
    (hMonoInt sigma n hn delta hd).sub (hMonoInt sigma m hm delta hd)
  have hSingle (sigma theta : ℝ) (r : ℕ) (htheta : 0 ≤ theta) (hr : 1 ≤ r) :
      Tendsto (fun delta : ℝ => (theta / (2 * delta)) * (∫ w, Z r w ∂P sigma delta))
        (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ)))
        (nhds (theta * (∫ y in (0 : ℝ)..1,
          kimuraOccupationEntranceDensity sigma y * y ^ r))) := by
    simpa only [Z, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, mul_one]
      using hPhysical sigma theta r r htheta hr le_rfl
  have hInner (sigma theta : ℝ) (n m : ℕ) (htheta : 0 ≤ theta)
      (hn : 1 ≤ n) (hm : 1 ≤ m) :
      Tendsto (W sigma theta n m) (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ)))
        (nhds (theta *
          ((∫ y in (0 : ℝ)..1, kimuraOccupationEntranceDensity sigma y * y ^ n) -
            (∫ y in (0 : ℝ)..1, kimuraOccupationEntranceDensity sigma y * y ^ m)))) := by
    have ht := (hSingle sigma theta n htheta hn).sub (hSingle sigma theta m htheta hm)
    have ht' : Tendsto (fun delta : ℝ =>
        (theta / (2 * delta)) * (∫ w, Z n w ∂P sigma delta) -
          (theta / (2 * delta)) * (∫ w, Z m w ∂P sigma delta))
        (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ)))
        (nhds (theta *
          ((∫ y in (0 : ℝ)..1, kimuraOccupationEntranceDensity sigma y * y ^ n) -
            (∫ y in (0 : ℝ)..1, kimuraOccupationEntranceDensity sigma y * y ^ m)))) := by
      simpa only [mul_sub] using ht
    apply ht'.congr'
    have hpos : ∀ᶠ delta : ℝ in nhdsWithin 0 (Ioi 0), 0 < delta := self_mem_nhdsWithin
    have hsmall : ∀ᶠ delta : ℝ in nhdsWithin 0 (Ioi 0), delta < 1 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [hpos, hsmall] with delta hd0 hd1
    dsimp only [W]
    rw [MeasureTheory.integral_sub (hMonoInt sigma n hn delta ⟨hd0, hd1⟩)
      (hMonoInt sigma m hm delta ⟨hd0, hd1⟩)]
    ring
  have hLimit (sigma theta : ℝ) (n m : ℕ) (htheta : 0 ≤ theta)
      (hn : 1 ≤ n) (hm : 1 ≤ m) :
      Filter.limUnder (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))) (W sigma theta n m) =
        theta *
          ((∫ y in (0 : ℝ)..1, kimuraOccupationEntranceDensity sigma y * y ^ n) -
            (∫ y in (0 : ℝ)..1, kimuraOccupationEntranceDensity sigma y * y ^ m)) :=
    (hInner sigma theta n m htheta hn hm).limUnder_eq
  refine ⟨P, hLaw, hCostInt, hInner, ?_⟩
  intro theta n m htheta hn hm
  have ht := (kimura_allSampleEntrance_difference_tendsto n m hn hm).const_mul theta
  apply ht.congr'
  exact Eventually.of_forall fun sigma => (hLimit sigma theta n m htheta hn hm).symm

end Rhone.Diffusion
