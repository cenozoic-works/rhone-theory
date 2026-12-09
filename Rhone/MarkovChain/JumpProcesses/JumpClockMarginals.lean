/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.JumpClockCoupling

/-! # Exact holding-time marginals of the common clocks -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory ProbabilityTheory

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem expMeasure_one_map_div {r : ℝ} (hr : 0 < r) :
    (expMeasure 1).map (fun e => e / r) = expMeasure r := by
  have hM : Measurable (fun e : ℝ => e / r) := measurable_id.div_const _
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure ((expMeasure 1).map (fun e => e / r)) :=
    (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).mpr inferInstance
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_eq_real, measureReal_def, Measure.map_apply hM measurableSet_Iic]
  have hset : (fun e : ℝ => e / r) ⁻¹' Set.Iic x = Set.Iic (r * x) := by
    ext e
    change e / r ≤ x ↔ e ≤ r * x
    rw [div_le_iff₀ hr, mul_comm x r]
  rw [hset, ← measureReal_def, ← cdf_eq_real,
    cdf_expMeasure_eq one_pos, cdf_expMeasure_eq hr, one_mul]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, ite_eq_left (mul_nonneg hr.le hx)]
  · rw [ite_eq_right hx, ite_eq_right (not_le.mpr (mul_neg_of_pos_of_neg hr (lt_of_not_ge hx)))]

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem expMeasure_geometric_quantile_mass {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (k : ℕ) :
    (expMeasure 1).real {e | 0 ≤ e ∧ ⌊e / -Real.log (1 - p)⌋₊ + 1 = k + 1} =
      (1 - p) ^ k * p := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  by_cases hlast : p = 1
  · subst p
    have hpos : (expMeasure 1).real (Set.Ici 0) = 1 := by
      have hnull : expMeasure 1 {0} = 0 := by
        unfold expMeasure gammaMeasure
        exact withDensity_absolutelyContinuous _ _ (measure_singleton 0)
      rw [measureReal_congr (Ioi_ae_eq_Ici' hnull).symm, ← Set.compl_Iic,
        measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
        cdf_expMeasure_eq one_pos]
      simp
    cases k with
    | zero =>
      have hs : {e : ℝ | 0 ≤ e ∧ ⌊e / -Real.log (1 - 1)⌋₊ + 1 = 0 + 1} =
          Set.Ici 0 := by ext e; simp
      rw [hs, hpos]
      norm_num
    | succ k => simp
  · have hp' := lt_of_le_of_ne hp1 hlast
    let A (i : ℕ) : Set ℝ := {e | 0 ≤ e ∧ i < ⌊e / -Real.log (1 - p)⌋₊ + 1}
    have hsub : A (k + 1) ⊆ A k := fun _ h => ⟨h.1, (Nat.lt_succ_self k).trans h.2⟩
    have hA : MeasurableSet (A (k + 1)) := by
      have hs : A (k + 1) = Set.Ici ((↑(k + 1) : ℝ) * -Real.log (1 - p)) := by
        have hlog : 0 ≤ -Real.log (1 - p) := by
          apply neg_nonneg.mpr
          exact Real.log_nonpos (sub_nonneg.mpr hp1) (by linarith)
        ext e
        constructor
        · exact fun h => (lt_geometric_quantile_iff hp hp' h.1 _).1 h.2
        · intro h
          have he : 0 ≤ e := (mul_nonneg (Nat.cast_nonneg _) hlog).trans h
          exact ⟨he, (lt_geometric_quantile_iff hp hp' he _).2 h⟩
      exact hs ▸ measurableSet_Ici
    have hs : {e : ℝ | 0 ≤ e ∧ ⌊e / -Real.log (1 - p)⌋₊ + 1 = k + 1} =
        A k \ A (k + 1) := by
      ext e
      simp only [A, Set.mem_ofPred_eq, Set.mem_sdiff]
      constructor
      · rintro ⟨he, h⟩
        exact ⟨⟨he, h ▸ Nat.lt_succ_self k⟩, fun h' => h'.2.ne (Eq.symm h)⟩
      · rintro ⟨⟨he, hlt⟩, hnot⟩
        refine ⟨he, le_antisymm (le_of_not_gt fun hg => hnot ⟨he, hg⟩) (Nat.succ_le_of_lt hlt)⟩
    rw [hs, measureReal_sdiff hsub hA, show (expMeasure 1).real (A k) = _ from
      expMeasure_geometric_quantile_survival hp hp' k,
      show (expMeasure 1).real (A (k + 1)) = _ from
      expMeasure_geometric_quantile_survival hp hp' (k + 1), pow_succ]
    ring

private theorem ae_expMeasure_one_nonneg : ∀ᵐ e ∂expMeasure 1, 0 ≤ e := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h : (expMeasure 1).real (Set.Iic 0) = 0 := by
    rw [← cdf_eq_real, cdf_expMeasure_eq one_pos]
    simp
  rw [ae_iff]
  apply measure_mono_null _ ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h)
  exact fun e he => (lt_of_not_ge he).le

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem expMeasure_scaledGeometricHold_mass {c p : ℝ}
    (hc : 0 < c) (hp : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    expMeasure 1 {e | scaledGeometricHold c p e = (↑(((k + 1 : ℕ) : ℝ) * c) : WithTop ℝ)} =
      ENNReal.ofReal ((1 - p) ^ k * p) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  by_cases hz : p = 0
  · subst p
    simp only [scaledGeometricHold, ite_true, WithTop.top_ne_coe, Set.ofPred_false,
      measure_empty, mul_zero, ENNReal.ofReal_zero]
  have hp' := lt_of_le_of_ne hp (Ne.symm hz)
  rw [← expMeasure_geometric_quantile_mass hp' hp1 k, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply measure_congr
  filter_upwards [ae_expMeasure_one_nonneg] with e he
  apply propext
  simp only [scaledGeometricHold, ite_eq_right hz, WithTop.coe_eq_coe, he, true_and]
  constructor
  · intro h
    exact_mod_cast mul_right_cancel₀ hc.ne' h
  · intro h
    rw [h]

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem expMeasure_scaledGeometricHold_survival {c p : ℝ}
    (hc : 0 < c) (hp : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    expMeasure 1 {e | (↑((k : ℝ) * c) : WithTop ℝ) < scaledGeometricHold c p e} =
      ENNReal.ofReal ((1 - p) ^ k) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  by_cases hz : p = 0
  · subst p
    simp only [scaledGeometricHold, ite_true, WithTop.coe_lt_top, Set.ofPred_true,
      measure_univ, sub_zero, one_pow, ENNReal.ofReal_one]
  by_cases ho : p = 1
  · subst p
    cases k with
    | zero => simp [scaledGeometricHold, hc]
    | succ k =>
      have hk : ¬ ((k : ℝ) + 1) * c < c := by
        have hn : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hnot : ¬ (↑(((k + 1 : ℕ) : ℝ) * c) : WithTop ℝ) < (c : WithTop ℝ) := by
        rw [WithTop.coe_lt_coe, Nat.cast_add, Nat.cast_one]
        exact hk
      have hd (e : ℝ) : scaledGeometricHold c 1 e = (c : WithTop ℝ) := by
        simp [scaledGeometricHold]
      simp only [hd, hnot, Set.ofPred_false, measure_empty, sub_self,
        zero_pow (Nat.succ_ne_zero k), ENNReal.ofReal_zero]
  have hp' := lt_of_le_of_ne hp (Ne.symm hz)
  rw [← expMeasure_geometric_quantile_survival hp' (lt_of_le_of_ne hp1 ho) k, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply measure_congr
  filter_upwards [ae_expMeasure_one_nonneg] with e he
  apply propext
  simp only [scaledGeometricHold, ite_eq_right hz, WithTop.coe_lt_coe, he, true_and,
    mul_lt_mul_iff_of_pos_right hc, Nat.cast_lt]

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem expMeasure_exponentialHold_preimage {r : ℝ} (hr : 0 < r) {A : Set (WithTop ℝ)}
    (hA : MeasurableSet A) :
    expMeasure 1 (exponentialHold r ⁻¹' A) =
      expMeasure r ((fun t : ℝ => (t : WithTop ℝ)) ⁻¹' A) := by
  have hM : Measurable (fun e : ℝ => e / r) := measurable_id.div_const _
  rw [← expMeasure_one_map_div hr, Measure.map_apply hM (WithTop.measurable_coe hA)]
  congr 1
  ext e
  simp [exponentialHold, hr.ne']

end Rhone.MarkovChain
