/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.AllSampleEntranceAsymptotic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Physical-input actual sample occupation and iterated selection limits -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Filter Topology Set Probability
open scoped NNReal ENNReal BoundedContinuousFunction

theorem kimuraFixationFn_physical_entrance_ratio_tendsto_one (sigma : ℝ) :
    let h : ℝ → ℝ := kimuraFixationFn sigma
    Filter.Tendsto (fun delta : ℝ => h delta / (delta * deriv h 0))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (1 : ℝ)) := by
  dsimp only
  have hc := (kimuraFixationFn_geometry sigma).1
  have hd : HasDerivAt (kimuraFixationFn sigma) (deriv (kimuraFixationFn sigma) 0) 0 :=
    ((hc.differentiable (by norm_num)) 0).hasDerivAt
  obtain ⟨m, _, hm, _, hg⟩ := (kimuraFixationFn_geometry sigma).2
  have hp : 0 < deriv (kimuraFixationFn sigma) 0 := hm.trans_le (hg 0 (by simp)).1
  have hs : Tendsto (fun delta : ℝ => kimuraFixationFn sigma delta / delta)
      (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ)))
      (nhds (deriv (kimuraFixationFn sigma) 0)) := by
    simpa only [zero_add, kimuraFixationFn_zero, sub_zero, smul_eq_mul,
      div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero_right
  simpa only [div_div, div_self hp.ne'] using hs.div_const (deriv (kimuraFixationFn sigma) 0)

theorem wrightFisher_physical_sample_occupation_iterated_limits_exists :
    ∃ P : ℝ → ℝ → Measure C(ℝ≥0, ℝ),
      let V : ℝ → ℝ → ℕ → ℕ → ℝ → ℝ := fun sigma theta n k delta =>
        (theta / (2 * delta)) *
          (∫ w, (∫ t in (0 : ℝ)..(wfFirstBoundaryTime w).toReal,
            (n.choose k : ℝ) * (w t.toNNReal) ^ k *
              (1 - w t.toNNReal) ^ (n - k)) ∂P sigma delta)
      (∀ sigma delta : ℝ, delta ∈ Set.Ioo (0 : ℝ) 1 →
        IsWrightFisherSelectionMutationDiffusionLaw sigma 0 0 delta (P sigma delta)) ∧
      (∀ (sigma : ℝ) (n k : ℕ), 1 ≤ k → k ≤ n →
        ∀ delta : ℝ, delta ∈ Set.Ioo (0 : ℝ) 1 →
          Integrable (fun w => ∫ t in (0 : ℝ)..(wfFirstBoundaryTime w).toReal,
            (n.choose k : ℝ) * (w t.toNNReal) ^ k *
              (1 - w t.toNNReal) ^ (n - k)) (P sigma delta)) ∧
      (∀ (sigma theta : ℝ) (n k : ℕ), 0 ≤ theta → 1 ≤ k → k ≤ n →
        Filter.Tendsto (V sigma theta n k)
          (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
          (nhds (theta * (∫ y in (0 : ℝ)..1,
            kimuraOccupationEntranceDensity sigma y *
              ((n.choose k : ℝ) * y ^ k * (1 - y) ^ (n - k)))))) ∧
      (∀ (theta : ℝ) (n k : ℕ), 0 ≤ theta → 1 ≤ k → k < n →
        Filter.Tendsto
          (fun sigma : ℝ => Filter.limUnder
            (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (V sigma theta n k))
          Filter.atTop (nhds (theta * (n : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ))))) ∧
      (∀ (theta : ℝ) (n k : ℕ), 0 ≤ theta → 1 ≤ k → k ≤ n →
        Filter.Tendsto
          (fun sigma : ℝ => Filter.limUnder
            (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (V sigma theta n k))
          Filter.atBot (nhds (0 : ℝ))) ∧
      (∀ (theta : ℝ) (n : ℕ), 0 ≤ theta → 1 ≤ n →
        Filter.Tendsto
          (fun sigma : ℝ => (Filter.limUnder
            (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (V sigma theta n n)) /
              Real.log sigma)
          Filter.atTop (nhds theta)) := by
  classical
  let P : ℝ → ℝ → Measure C(ℝ≥0, ℝ) := fun sigma =>
    Classical.choose (wrightFisher_selected_binomial_occupation_entrance_exists sigma)
  have hSB (sigma : ℝ) :=
    Classical.choose_spec (wrightFisher_selected_binomial_occupation_entrance_exists sigma)
  let O : ℝ → ℕ → ℕ → ℝ → ℝ := fun sigma n k delta =>
    ∫ w, (∫ t in (0 : ℝ)..(wfFirstBoundaryTime w).toReal,
      (n.choose k : ℝ) * (w t.toNNReal) ^ k *
        (1 - w t.toNNReal) ^ (n - k)) ∂P sigma delta
  let V : ℝ → ℝ → ℕ → ℕ → ℝ → ℝ := fun sigma theta n k delta =>
    (theta / (2 * delta)) * O sigma n k delta
  have hLaw (sigma delta : ℝ) (hd : delta ∈ Ioo (0 : ℝ) 1) :
      IsWrightFisherSelectionMutationDiffusionLaw sigma 0 0 delta (P sigma delta) :=
    (hSB sigma).1 delta hd
  have hInt (sigma : ℝ) (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
      (delta : ℝ) (hd : delta ∈ Ioo (0 : ℝ) 1) :
      Integrable (fun w => ∫ t in (0 : ℝ)..(wfFirstBoundaryTime w).toReal,
        (n.choose k : ℝ) * (w t.toNNReal) ^ k *
          (1 - w t.toNNReal) ^ (n - k)) (P sigma delta) :=
    ((hSB sigma).2 0 (by norm_num) n k hk hkn).2.1 delta hd
  have hPhysical (sigma theta : ℝ) (n k : ℕ) (htheta : 0 ≤ theta)
      (hk : 1 ≤ k) (hkn : k ≤ n) :
      Tendsto (V sigma theta n k) (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ)))
        (nhds (theta * (∫ y in (0 : ℝ)..1,
          kimuraOccupationEntranceDensity sigma y *
            ((n.choose k : ℝ) * y ^ k * (1 - y) ^ (n - k))))) := by
    have hs := ((hSB sigma).2 theta htheta n k hk hkn).2.2
    have ht := (kimuraFixationFn_physical_entrance_ratio_tendsto_one sigma).mul hs
    have ht' : Tendsto (fun delta : ℝ =>
        (kimuraFixationFn sigma delta / (delta * deriv (kimuraFixationFn sigma) 0)) *
          ((theta * deriv (kimuraFixationFn sigma) 0 / (2 * kimuraFixationFn sigma delta)) *
            O sigma n k delta)) (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ)))
        (nhds (theta * (∫ y in (0 : ℝ)..1,
          kimuraOccupationEntranceDensity sigma y *
            ((n.choose k : ℝ) * y ^ k * (1 - y) ^ (n - k))))) := by
      simpa only [one_mul, kimuraOccupationEntranceDensity] using ht
    apply ht'.congr'
    have hpos : ∀ᶠ delta : ℝ in nhdsWithin 0 (Ioi 0), 0 < delta := self_mem_nhdsWithin
    have hsmall : ∀ᶠ delta : ℝ in nhdsWithin 0 (Ioi 0), delta < 1 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [hpos, hsmall] with delta hd0 hd1
    obtain ⟨_, m, _, hm, _, hg⟩ := kimuraFixationFn_geometry sigma
    have hp0 : deriv (kimuraFixationFn sigma) 0 ≠ 0 :=
      (hm.trans_le (hg 0 (by simp)).1).ne'
    have hpd : kimuraFixationFn sigma delta ≠ 0 :=
      ((mul_pos hm hd0).trans_le (hg delta ⟨hd0.le, hd1.le⟩).2.2.1).ne'
    dsimp only [V]
    field_simp [hd0.ne', hp0, hpd]
  have hInner (sigma theta : ℝ) (n k : ℕ) (htheta : 0 ≤ theta)
      (hk : 1 ≤ k) (hkn : k ≤ n) :
      Filter.limUnder (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))) (V sigma theta n k) =
        theta * (∫ y in (0 : ℝ)..1, kimuraOccupationEntranceDensity sigma y *
          ((n.choose k : ℝ) * y ^ k * (1 - y) ^ (n - k))) :=
    (hPhysical sigma theta n k htheta hk hkn).limUnder_eq
  refine ⟨P, hLaw, hInt, hPhysical, ?_, ?_, ?_⟩
  · intro theta n k htheta hk hkn
    have ht : Tendsto (fun sigma : ℝ => theta *
        (∫ y in (0 : ℝ)..1, kimuraOccupationEntranceDensity sigma y *
          ((n.choose k : ℝ) * y ^ k * (1 - y) ^ (n - k))))
        atTop (nhds (theta * (n : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ)))) := by
      simpa only [mul_div_assoc] using
        (integral_kimuraOccupationEntranceDensity_binomial_tendsto_atTop n k hk hkn).const_mul
          theta
    apply ht.congr'
    exact Eventually.of_forall fun sigma => (hInner sigma theta n k htheta hk hkn.le).symm
  · intro theta n k htheta hk hkn
    have ht : Tendsto (fun sigma : ℝ => theta *
        (∫ y in (0 : ℝ)..1, kimuraOccupationEntranceDensity sigma y *
          ((n.choose k : ℝ) * y ^ k * (1 - y) ^ (n - k)))) atBot (nhds 0) := by
      simpa only [mul_zero] using
        (integral_kimuraOccupationEntranceDensity_binomial_tendsto_atBot n k hk hkn).const_mul
          theta
    apply ht.congr'
    exact Eventually.of_forall fun sigma => (hInner sigma theta n k htheta hk hkn).symm
  · intro theta n htheta hn
    have ht : Tendsto (fun sigma : ℝ => theta *
        ((∫ y in (0 : ℝ)..1, kimuraOccupationEntranceDensity sigma y * y ^ n) /
          Real.log sigma)) atTop (nhds theta) := by
      simpa only [mul_one] using
        (kimura_allSampleEntrance_div_log_tendsto_one n hn).const_mul theta
    apply ht.congr'
    exact Eventually.of_forall fun sigma => by
      change theta *
        ((∫ y in (0 : ℝ)..1, kimuraOccupationEntranceDensity sigma y * y ^ n) /
          Real.log sigma) =
        (Filter.limUnder (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ)))
          (V sigma theta n n)) / Real.log sigma
      rw [hInner sigma theta n n htheta hn le_rfl]
      simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, mul_one,
        mul_div_assoc]

end Rhone.Diffusion
