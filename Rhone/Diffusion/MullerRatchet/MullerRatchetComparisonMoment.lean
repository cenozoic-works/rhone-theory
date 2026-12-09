/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.OneWayBoundaryExtinction
public import Rhone.Diffusion.WrightFisher.OneWayFiniteAbsorption

/-!
# Scalar one-way ratchet click-time exponential moment and infinite-simplex load obstruction

Lemmas for Muller's ratchet in the Wright–Fisher diffusion with selection
(`audiffren_pardoux2013`, eq. (1.1), Theorems 1 and 2):
1. On any finite `(K + 1)`-class truncated ratchet simplex, the zero-load class drift is bounded
   above by the scalar one-way WF drift `s K x_0 (1 - x_0) - u x_0`.
2. On the infinite simplex `Δ_∞` of Audiffren–Pardoux eq. (1.1), the mean load `∑' j, j x_j` is
   unbounded even with `x_0 = 1/2`, witnessing why no fixed finite-`K` scalar comparison dominates
   the infinite-dimensional load-class diffusion.
3. For the scalar one-way comparison diffusion
   `IsWrightFisherSelectionMutationDiffusionLaw b 0 a x P` (`b > 0, a > 0`), the first click
   time `τ` is a.s. finite and has finite exponential moment `E[exp(α τ)] < ∞` for every
   `0 < α < wfDegreeExtinctionRate b a`.
-/

@[expose] public section

namespace Rhone.Diffusion.MullerRatchetComparison

open Finset MeasureTheory Filter Topology
open scoped NNReal ENNReal

/-- On the `(K + 1)`-class truncated ratchet simplex, the zero-load drift
`s * (∑ j, j * x j) * x 0 - u * x 0` is bounded above by the scalar one-way WF drift
`s * K * x 0 * (1 - x 0) - u * x 0`. -/
theorem truncated_ratchet_zero_class_drift_le (K : ℕ) {s u : ℝ} (hs : 0 ≤ s)
    (x : Fin (K + 1) → ℝ) (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∑ j, x j = 1) :
    s * (∑ j : Fin (K + 1), (j.val : ℝ) * x j) * x 0 - u * x 0 ≤
      s * (K : ℝ) * x 0 * (1 - x 0) - u * x 0 := by
  have hmean : (∑ j : Fin (K + 1), (j.val : ℝ) * x j) ≤ (K : ℝ) * (1 - x 0) := by
    rw [← add_sum_erase univ (fun j : Fin (K + 1) => (j.val : ℝ) * x j) (mem_univ 0)]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add]
    have hle : (∑ j ∈ univ.erase (0 : Fin (K + 1)), (j.val : ℝ) * x j) ≤
        ∑ j ∈ univ.erase (0 : Fin (K + 1)), (K : ℝ) * x j := by
      apply sum_le_sum
      intro j _
      have hj : (j.val : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show j.val ≤ K by omega)
      exact mul_le_mul_of_nonneg_right hj (hx0 j)
    have hrest : (∑ j ∈ univ.erase (0 : Fin (K + 1)), x j) = 1 - x 0 := by
      have h := hx1
      rw [← add_sum_erase univ x (mem_univ 0)] at h
      linarith
    rw [← mul_sum, hrest] at hle
    exact hle
  have hsx : 0 ≤ s * x 0 := mul_nonneg hs (hx0 0)
  have hmul := mul_le_mul_of_nonneg_left hmean hsx
  linarith

/-- Obstruction to finite-`K` scalar domination of Audiffren–Pardoux eq. (1.1): on the infinite
simplex `Δ_∞`, the mean load `∑' j, j * x j` is arbitrarily large even with `x 0 = 1/2`. -/
theorem unbounded_mean_load_on_infinite_simplex (M : ℝ) :
    ∃ x : ℕ → ℝ, (∀ j, 0 ≤ x j) ∧ HasSum x 1 ∧ x 0 = 1 / 2 ∧
      ∃ L : ℝ, HasSum (fun j : ℕ => (j : ℝ) * x j) L ∧ M ≤ L := by
  let m : ℕ := max 1 (Nat.ceil (2 * max M 0))
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm0 : m ≠ 0 := by omega
  let x : ℕ → ℝ := fun j => if j = 0 then 1 / 2 else if j = m then 1 / 2 else 0
  refine ⟨x, ?_, ?_, ?_, (m : ℝ) / 2, ?_, ?_⟩
  · intro j
    dsimp [x]
    split_ifs <;> norm_num
  · have hsupp : ∀ j ∉ ({0, m} : Finset ℕ), x j = 0 := by
      intro j hj
      simp only [mem_insert, mem_singleton, not_or] at hj
      simp [x, hj.1, hj.2]
    have hsum : (∑ j ∈ ({0, m} : Finset ℕ), x j) = 1 := by
      rw [sum_pair (Ne.symm hm0)]
      simp [x, hm0]
      norm_num
    rw [← hsum]
    exact hasSum_sum_of_ne_finset_zero hsupp
  · simp [x]
  · have hsupp : ∀ j ∉ ({m} : Finset ℕ), (j : ℝ) * x j = 0 := by
      intro j hj
      have hjm : j ≠ m := by simpa using hj
      by_cases hj0 : j = 0
      · simp [hj0]
      · simp [x, hj0, hjm]
    have hsum : (∑ j ∈ ({m} : Finset ℕ), (j : ℝ) * x j) = (m : ℝ) / 2 := by
      simp [x, hm0]
      ring
    rw [← hsum]
    exact hasSum_sum_of_ne_finset_zero hsupp
  · have hceil : 2 * max M 0 ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (2 * max M 0)))
    have hM : M ≤ max M 0 := le_max_left M 0
    linarith

/-- Exponential moment finiteness for the click time `τ = inf {t | w t = 0}` of the scalar
one-way deleterious-mutation + selection Wright–Fisher diffusion: `τ < ∞` a.s. and for every
`0 < α < wfDegreeExtinctionRate b a`, `E[exp(α τ)] < ∞`. -/
theorem oneWay_lower_click_exp_moment_finite {b a x α : ℝ}
    (hb : 0 < b) (ha : 0 < a) (hα0 : 0 < α) (hαl : α < wfDegreeExtinctionRate b a)
    {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw b 0 a x P) :
    let τ : C(ℝ≥0, ℝ) → ℝ≥0∞ := fun w =>
      sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t : ℝ≥0 | w t = 0})
    (∀ᵐ w ∂P, τ w < ⊤) ∧
      (∫⁻ w, ENNReal.ofReal (Real.exp (α * (τ w).toReal)) ∂P) < ⊤ := by
  intro τ
  let _ := hP.isProbabilityMeasure
  let lam := wfDegreeExtinctionRate b a
  have hfin_ae : ∀ᵐ w ∂P, τ w < ⊤ := by
    filter_upwards [ae_wfSelected_oneWay_lower_eventually hb ha hP] with w hw
    obtain ⟨N, hN⟩ := hw
    have hle : τ w ≤ (N : ℝ≥0∞) := by
      apply csInf_le (OrderBot.bddBelow _)
      exact ⟨(N : ℝ≥0), hN (N : ℝ≥0) le_rfl, rfl⟩
    exact lt_of_le_of_lt hle (by simp)
  refine ⟨hfin_ae, ?_⟩
  let E (n : ℕ) : Set C(ℝ≥0, ℝ) := {w | w (n : ℝ≥0) ≠ 0}
  have hEm (n : ℕ) : MeasurableSet (E n) :=
    (measurableSet_eq_fun (continuous_eval_const (n : ℝ≥0)).measurable measurable_const).compl
  have hpoint :
      ∀ᵐ w ∂P, ENNReal.ofReal (Real.exp (α * (τ w).toReal)) ≤
        ENNReal.ofReal (Real.exp α) +
          ∑' n : ℕ, (E n).indicator
            (fun _ => ENNReal.ofReal (Real.exp (α * ((n : ℝ) + 2)))) w := by
    filter_upwards [hfin_ae] with w _
    let k : ℕ := Nat.floor (τ w).toReal
    by_cases hk : k = 0
    · have hlt : (τ w).toReal < 1 := by
        have := Nat.lt_floor_add_one (τ w).toReal
        change (τ w).toReal < (k : ℝ) + 1 at this
        rw [hk] at this
        simpa using this
      have hexp : Real.exp (α * (τ w).toReal) ≤ Real.exp α :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact (ENNReal.ofReal_le_ofReal hexp).trans le_self_add
    · let n : ℕ := k - 1
      have hnk : n + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)
      have hge : (k : ℝ) ≤ (τ w).toReal := Nat.floor_le ENNReal.toReal_nonneg
      have hlt : (τ w).toReal < (k : ℝ) + 1 := Nat.lt_floor_add_one (τ w).toReal
      have hwE : w ∈ E n := by
        intro hwn0
        have hle : τ w ≤ ((n : ℝ≥0) : ℝ≥0∞) :=
          csInf_le (OrderBot.bddBelow _) ⟨(n : ℝ≥0), hwn0, rfl⟩
        have htr : (τ w).toReal ≤ (n : ℝ) := by
          have := ENNReal.toReal_mono (by simp : ((n : ℝ≥0) : ℝ≥0∞) ≠ ⊤) hle
          simpa using this
        have hkn : (n : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hnk
        linarith
      have hlt2 : (τ w).toReal ≤ (n : ℝ) + 2 := by
        have hkn : (n : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hnk
        linarith
      have hexp : ENNReal.ofReal (Real.exp (α * (τ w).toReal)) ≤
          (E n).indicator (fun _ => ENNReal.ofReal (Real.exp (α * ((n : ℝ) + 2)))) w := by
        rw [Set.indicator_of_mem hwE]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
      exact hexp.trans
        ((ENNReal.le_tsum (f := fun k : ℕ =>
          (E k).indicator (fun _ => ENNReal.ofReal (Real.exp (α * ((k : ℝ) + 2)))) w) n).trans
          le_add_self)
  have hmono := lintegral_mono_ae hpoint
  have hmeas (n : ℕ) :
      AEMeasurable ((E n).indicator (fun _ => ENNReal.ofReal (Real.exp (α * ((n : ℝ) + 2))))) P :=
    (measurable_const.indicator (hEm n)).aemeasurable
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum hmeas] at hmono
  have hterm (n : ℕ) :
      (∫⁻ w, (E n).indicator (fun _ => ENNReal.ofReal (Real.exp (α * ((n : ℝ) + 2)))) w ∂P) ≤
        ENNReal.ofReal ((2 * Real.exp (2 * α)) * Real.exp (-(lam - α) * (n : ℝ))) := by
    rw [lintegral_indicator (hEm n), setLIntegral_const]
    have hsub : E n ≤ᵐ[P] {w : C(ℝ≥0, ℝ) | ∀ s : ℝ≥0, s ≤ (n : ℝ≥0) → w s ≠ 0} := by
      filter_upwards [hP.lower_boundary_absorbing_ae ha.le] with w habs hwE s hs hws0
      exact hwE (habs s (n : ℝ≥0) hs hws0)
    have hle_meas : P (E n) ≤ P {w : C(ℝ≥0, ℝ) | ∀ s : ℝ≥0, s ≤ (n : ℝ≥0) → w s ≠ 0} :=
      measure_mono_ae hsub
    have htail := wfSelected_oneWay_lower_notHit_le hb ha hP (n : ℝ≥0)
    have hPn : P (E n) ≤ ENNReal.ofReal (2 * Real.exp (-lam * (n : ℝ))) := by
      refine hle_meas.trans ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
      exact ENNReal.ofReal_le_ofReal (by simpa [lam, Measure.real] using htail)
    calc
      ENNReal.ofReal (Real.exp (α * ((n : ℝ) + 2))) * P (E n)
        ≤ ENNReal.ofReal (Real.exp (α * ((n : ℝ) + 2))) *
            ENNReal.ofReal (2 * Real.exp (-lam * (n : ℝ))) := by gcongr
      _ = ENNReal.ofReal (Real.exp (α * ((n : ℝ) + 2)) * (2 * Real.exp (-lam * (n : ℝ)))) :=
          (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
      _ = ENNReal.ofReal ((2 * Real.exp (2 * α)) * Real.exp (-(lam - α) * (n : ℝ))) := by
          congr 1
          rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have hsum : Summable (fun n : ℕ =>
      (2 * Real.exp (2 * α)) * Real.exp (-(lam - α) * (n : ℝ))) :=
    (Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos (sub_pos.mpr hαl))
      (fun _ => le_rfl)).mul_left _
  have htsum_lt : (∑' n : ℕ,
      ∫⁻ w, (E n).indicator (fun _ => ENNReal.ofReal (Real.exp (α * ((n : ℝ) + 2)))) w ∂P) < ⊤ :=
    lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm) hsum.tsum_ofReal_ne_top.lt_top
  exact lt_of_le_of_lt hmono (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, htsum_lt⟩)

end Rhone.Diffusion.MullerRatchetComparison
