/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.BackgroundAncestry.LinkedNeutralUniformGenerator

/-! # Single-generation approximation to continuously driven pair ancestry -/

@[expose] public section

namespace Rhone.Statistics.LinkedNeutralBackgroundFlow.Background

open Filter Topology Set MeasureTheory Rhone.MarkovChain Rhone.MarkovChain.TwoTypeAugmented
  Rhone.Statistics.Identifiability
open scoped Matrix.Norms.Operator

theorem flow_linearization (B : Background) {s t ε : ℝ} (hst : s ≤ t)
    (h : ∀ u ∈ Icc s t, ‖B.transition s u * B.generator u - B.generator s‖ ≤ ε) :
    ‖B.transition s t - 1 - (t-s) • B.generator s‖ ≤ (t-s)*ε := by
  have hc : Continuous B.generator := continuous_pi fun i => continuous_pi (B.generator_continuous i)
  have hp : Continuous (B.transition s) :=
    (inhomogeneousTransition_continuous B.generator B.generator_continuous).comp
      (continuous_const.prodMk continuous_id)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => inhomogeneousTransition_matrix_hasDerivAt_right B.generator B.generator_continuous s u)
    ((hp.mul hc).intervalIntegrable s t)
  change (∫ u in s..t, B.transition s u * B.generator u) = B.transition s t - B.transition s s at hi
  rw [B.transition_self] at hi
  have eq := intervalIntegral.integral_sub ((hp.mul hc).intervalIntegrable s t)
    (intervalIntegrable_const (μ := volume) (c := B.generator s))
  simp only [Pi.mul_apply] at eq
  rw [hi, intervalIntegral.integral_const] at eq
  rw [← eq]
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
    (fun u hu => h u (by rw [uIoc_of_le hst] at hu; exact ⟨hu.1.le,hu.2⟩))
  simpa [abs_of_nonneg (sub_nonneg.mpr hst),mul_comm] using bound

theorem flow_uniform_linearization (B : Background) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc s T, t-s ≤ δ →
      ‖B.transition s t - 1 - (t-s) • B.generator s‖ ≤ (t-s)*ε := by
  let F : ℝ × ℝ → Matrix LinkedPairState LinkedPairState ℝ := fun z =>
    B.transition z.1 z.2 * B.generator z.2
  have hg : Continuous B.generator := continuous_pi fun i => continuous_pi (B.generator_continuous i)
  have hc : Continuous F := (inhomogeneousTransition_continuous B.generator B.generator_continuous).mul
    (hg.comp continuous_snd)
  have hcompact : IsCompact ((Icc 0 T) ×ˢ (Icc 0 T)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hcompact.uniformContinuousOn_of_continuous hc.continuousOn) ε hε
  refine ⟨δ,hδ,?_⟩
  intro s hs t ht hh
  apply B.flow_linearization ht.1
  intro u hu
  have hu' : u ∈ Icc 0 T := ⟨hs.1.trans hu.1,hu.2.trans ht.2⟩
  have hb := hd (s,u) ⟨hs,hu'⟩ (s,s) ⟨hs,hs⟩ (by
    rw [Prod.dist_eq,dist_self]
    change max 0 (dist u s) ≤ δ
    rw [max_eq_right dist_nonneg,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu.1)]
    linarith [hu.2])
  simpa [F,dist_eq_norm,B.transition_self] using hb

noncomputable def generationTime (n k : ℕ) : ℝ := (k:ℝ)/census n

theorem generationTime_succ (n k : ℕ) :
    generationTime n (k+1) = generationTime n k + (census n : ℝ)⁻¹ := by
  simp [generationTime,add_div,one_div]

noncomputable def generationProduct (B : Background) (n : ℕ) : ℕ → Matrix LinkedPairState LinkedPairState ℝ
  | 0 => 1
  | k+1 => B.generationProduct n k * (B.finiteStep n (generationTime n k)).P

theorem finiteStep_scaled (B : Background) (n : ℕ) (s : ℝ) :
    (census n : ℝ)⁻¹ • B.finiteGenerator n s = (B.finiteStep n s).P - 1 := by
  simp [finiteGenerator,smul_smul,show (census n : ℝ) ≠ 0 by exact_mod_cast (census_pos n).ne']

theorem generation_one_error (B : Background) (n k : ℕ) {ε : ℝ}
    (hg : ‖B.finiteGenerator n (generationTime n k) - B.generator (generationTime n k)‖ ≤ ε)
    (hp : ‖B.transition (generationTime n k) (generationTime n (k+1)) - 1 -
        (census n : ℝ)⁻¹ • B.generator (generationTime n k)‖ ≤ (census n : ℝ)⁻¹*ε) :
    ‖(B.finiteStep n (generationTime n k)).P - B.transition (generationTime n k) (generationTime n (k+1))‖ ≤
      (census n : ℝ)⁻¹*(2*ε) := by
  let s := generationTime n k
  let t := generationTime n (k+1)
  let h := (census n : ℝ)⁻¹
  have hh : 0 ≤ h := inv_nonneg.mpr (Nat.cast_nonneg _)
  have he : (B.finiteStep n s).P - B.transition s t =
      h • (B.finiteGenerator n s - B.generator s) - (B.transition s t - 1 - h • B.generator s) := by
    rw [smul_sub,B.finiteStep_scaled]
    abel
  change ‖(B.finiteStep n s).P - B.transition s t‖ ≤ h*(2*ε)
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hh]
  nlinarith [mul_le_mul_of_nonneg_left hg hh]

theorem generationProduct_error (B : Background) (n k : ℕ) {ε : ℝ}
    (he : ∀ j < k, ‖(B.finiteStep n (generationTime n j)).P -
      B.transition (generationTime n j) (generationTime n (j+1))‖ ≤ (census n : ℝ)⁻¹*ε) :
    ‖B.generationProduct n k - B.transition 0 (generationTime n k)‖ ≤ generationTime n k * ε := by
  induction k with
  | zero => simp [generationProduct,generationTime,B.transition_self]
  | succ k ih =>
    let s := generationTime n k
    let t := generationTime n (k+1)
    let A := B.generationProduct n k
    let P := B.transition 0 s
    let S := (B.finiteStep n s).P
    let E := B.transition s t
    have hs : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hp : ‖P‖ ≤ 1 := finiteMatrix_norm_le_one_of_substochastic _
      (B.intervalChain le_rfl hs).nonneg (fun i => ((B.intervalChain le_rfl hs).row_sum i).le)
    have hS : ‖S‖ ≤ 1 := finiteMatrix_norm_le_one_of_substochastic _
      (B.finiteStep n s).nonneg (fun i => ((B.finiteStep n s).row_sum i).le)
    have ha : ‖A-P‖ ≤ s*ε := ih (fun j hj => he j (Nat.lt_succ_of_lt hj))
    have hb : ‖S-E‖ ≤ _ := he k (Nat.lt_succ_self k)
    rw [generationProduct,B.transition_compose 0 s t]
    change ‖A*S-P*E‖ ≤ t*ε
    calc
      _ = ‖(A-P)*S+P*(S-E)‖ := by rw [sub_mul,mul_sub]; abel_nf
      _ ≤ ‖(A-P)*S‖+‖P*(S-E)‖ := norm_add_le _ _
      _ ≤ ‖A-P‖+‖S-E‖ := add_le_add
        ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hS))
        ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hp))
      _ ≤ t*ε := by
        change _ ≤ generationTime n (k+1)*ε
        rw [generationTime_succ,add_mul]
        exact add_le_add ha hb

theorem generationProduct_uniform_bound (B : Background) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k, generationTime n k ≤ T →
      ‖B.generationProduct n k - B.transition 0 (generationTime n k)‖ ≤ generationTime n k*(2*ε) := by
  obtain ⟨δ,hδ,h⟩ := B.flow_uniform_linearization T hε
  have hc := (Metric.tendstoUniformlyOn_iff (α := Matrix LinkedPairState LinkedPairState ℝ)).mp
    (B.finiteGenerator_uniform (K := Icc 0 T) isCompact_Icc) ε hε
  filter_upwards [hc,census_infty.inv_tendsto_atTop.eventually_lt_const hδ] with n hgen hδn
  intro k hk
  have hm : Monotone (generationTime n) := fun a b hab => div_le_div_of_nonneg_right
    (by exact_mod_cast hab) (Nat.cast_nonneg _)
  apply B.generationProduct_error
  intro j hj
  have hs : generationTime n j ∈ Icc 0 T := ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (hm hj.le).trans hk⟩
  have ht : generationTime n (j+1) ∈ Icc (generationTime n j) T :=
    ⟨hm (Nat.le_succ j),(hm (Nat.succ_le_of_lt hj)).trans hk⟩
  have heq : generationTime n (j+1) - generationTime n j = (census n : ℝ)⁻¹ := by
    rw [generationTime_succ]; abel
  have hp := h _ hs _ ht (heq ▸ hδn.le)
  rw [heq] at hp
  apply B.generation_one_error _ _ _ hp
  rw [← dist_eq_norm,dist_comm]
  exact (hgen _ hs).le

noncomputable def generationsAt (n : ℕ) (T : ℝ) : ℕ := ⌊T*(census n : ℝ)⌋₊

theorem generationTime_floor (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    generationTime n (generationsAt n T) ≤ T ∧
    T - generationTime n (generationsAt n T) < (census n : ℝ)⁻¹ := by
  have hn : (0:ℝ)<census n := by exact_mod_cast census_pos n
  have ha := Nat.floor_le (mul_nonneg hT hn.le)
  have hb := Nat.lt_floor_add_one (T*(census n : ℝ))
  constructor
  · exact (div_le_iff₀ hn).mpr ha
  · change T - (⌊T*(census n:ℝ)⌋₊:ℝ)/census n < _
    rw [sub_lt_iff_lt_add,← one_div,← add_div,lt_div_iff₀ hn]
    linarith

theorem generationTime_limit {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun n => generationTime n (generationsAt n T)) atTop (𝓝 T) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [census_infty.inv_tendsto_atTop.eventually_lt_const hε] with n hn
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (generationTime_floor n hT).1)]
  change (census n : ℝ)⁻¹ < ε at hn
  linarith [(generationTime_floor n hT).2]

theorem generationProduct_tendsto (B : Background) {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun n => B.generationProduct n (generationsAt n T)) atTop (𝓝 (B.transition 0 T)) := by
  have hp : Continuous (B.transition 0) :=
    (inhomogeneousTransition_continuous B.generator B.generator_continuous).comp
      (continuous_const.prodMk continuous_id)
  have hendpoint := (hp.tendsto T).comp (generationTime_limit hT)
  apply (Metric.tendsto_nhds (α := Matrix LinkedPairState LinkedPairState ℝ)).mpr
  intro ε hε
  let η := ε/(4*(T+1))
  have hden : 0 < 4*(T+1) := by linarith
  have hη : 0 < η := div_pos hε hden
  filter_upwards [B.generationProduct_uniform_bound T hη,Metric.tendsto_nhds.mp hendpoint (ε/2) (half_pos hε)] with n hn hb
  let u := generationTime n (generationsAt n T)
  have htime : u ≤ T := (generationTime_floor n hT).1
  have ha : dist (B.generationProduct n (generationsAt n T)) (B.transition 0 u) < ε/2 := by
    rw [dist_eq_norm]
    refine (hn _ htime).trans_lt ?_
    calc
      _ ≤ T*(2*η) := mul_le_mul_of_nonneg_right htime (by positivity)
      _ < ε/2 := by
        dsimp [η]
        rw [← mul_div_assoc, ← mul_div_assoc,div_lt_iff₀ hden]
        nlinarith
  exact (dist_triangle _ (B.transition 0 u) _).trans_lt (by
    change dist (B.transition 0 u) (B.transition 0 T) < ε/2 at hb
    linarith)

end Rhone.Statistics.LinkedNeutralBackgroundFlow.Background
