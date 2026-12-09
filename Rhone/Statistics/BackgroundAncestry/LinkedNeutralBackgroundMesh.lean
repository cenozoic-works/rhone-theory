/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.BackgroundAncestry.LinkedNeutralBackgroundFlow

/-! # Convergence of piecewise constant background epochs -/

@[expose] public section

namespace Rhone.Statistics.LinkedNeutralBackgroundFlow.Background

open Set Filter Topology MeasureTheory Rhone.MarkovChain Rhone.MarkovChain.TwoTypeAugmented
  Rhone.Statistics.Identifiability
open scoped Matrix.Norms.Operator

noncomputable def rateAt (B : Background) (u : ℝ) : RateChain LinkedPairState :=
  linkedPairRate _ _ (B.recombination_nonneg u) (B.frequency_pos u) (B.frequency_lt_one u)

def freezeAt (B : Background) (u : ℝ) : Background where
  frequency := fun _ => B.frequency u
  recombination := fun _ => B.recombination u
  frequency_continuous := continuous_const
  recombination_continuous := continuous_const
  frequency_pos := fun _ => B.frequency_pos u
  frequency_lt_one := fun _ => B.frequency_lt_one u
  recombination_nonneg := fun _ => B.recombination_nonneg u

theorem frozen_transition (B : Background) (u s t : ℝ) :
    (B.freezeAt u).transition s t = (B.rateAt u).semigroup (t-s) := by
  let C := B.freezeAt u
  let R := B.rateAt u
  have hgen (v : ℝ) : C.generator v = R.Q := rfl
  have hd (v : ℝ) (i j : LinkedPairState) :
      HasDerivAt (fun z => (C.transition s z * R.semigroup (t-z)) i j) 0 v := by
    have h := finiteMatrixProduct_hasDerivAt (C.transition s) (fun z => R.semigroup (t-z))
      (fun z => C.transition s z * R.Q) (fun z => -(R.Q * R.semigroup (t-z)))
      (fun z i j => hgen z ▸ C.transition_forward s z i j)
      (fun z i j => by
        have dh := (R.hasDerivAt_semigroup' (t-z) i j).comp z ((hasDerivAt_const z t).sub (hasDerivAt_id z))
        simpa [Function.comp_def] using dh) v i j
    simpa [Matrix.mul_assoc] using h
  ext i j
  have h := is_const_of_deriv_eq_zero (fun v => (hd v i j).differentiableAt)
    (fun v => (hd v i j).deriv) t s
  simpa [C.transition_self, R.semigroup_zero] using h

theorem freeze_error (B : Background) {s t ε : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hε : ∀ u ∈ Icc s t, ‖B.generator s - B.generator u‖ ≤ ε) :
    ‖(B.rateAt s).semigroup (t-s) - B.transition s t‖ ≤ (t-s)*ε := by
  rw [← B.frozen_transition]
  have h := (B.freezeAt s).transition_stability B hs hst
  change _ ≤ ∫ u in s..t, ‖B.generator s - B.generator u‖ at h
  have hc : Continuous B.generator := continuous_pi fun i => continuous_pi (B.generator_continuous i)
  refine h.trans ?_
  have hm := intervalIntegral.integral_mono_on hst
    ((continuous_const.sub hc).norm.intervalIntegrable s t)
    (intervalIntegrable_const (μ := volume) (c := ε)) hε
  simpa [smul_eq_mul] using hm

noncomputable def frozenProduct (B : Background) (t : ℕ → ℝ) : ℕ → Matrix LinkedPairState LinkedPairState ℝ
  | 0 => 1
  | n+1 => B.frozenProduct t n * (B.rateAt (t n)).semigroup (t (n+1)-t n)

theorem frozenProduct_error (B : Background) (t : ℕ → ℝ) (ht : Monotone t) (h0 : 0 ≤ t 0)
    {ε : ℝ} (n : ℕ) (hε : ∀ k < n, ∀ u ∈ Icc (t k) (t (k+1)), ‖B.generator (t k) - B.generator u‖ ≤ ε) :
    ‖B.frozenProduct t n - B.transition (t 0) (t n)‖ ≤ (t n-t 0)*ε := by
  induction n with
  | zero => simp [frozenProduct, B.transition_self]
  | succ n ih =>
    let P := B.transition (t 0) (t n)
    let E := B.transition (t n) (t (n+1))
    let S := (B.rateAt (t n)).semigroup (t (n+1)-t n)
    let A := B.frozenProduct t n
    have hp : ‖P‖ ≤ 1 := finiteMatrix_norm_le_one_of_substochastic _
      (B.intervalChain h0 (ht (Nat.zero_le n))).nonneg
      (fun i => ((B.intervalChain h0 (ht (Nat.zero_le n))).row_sum i).le)
    have hstep := ht (Nat.le_succ n)
    have hs : ‖S‖ ≤ 1 := finiteMatrix_norm_le_one_of_substochastic _
      ((B.rateAt (t n)).semigroup_nonneg (sub_nonneg.mpr hstep))
      (fun i => ((B.rateAt (t n)).semigroup_row_sum _ i).le)
    have ha : ‖A-P‖ ≤ _ := ih (fun k hk => hε k (Nat.lt_succ_of_lt hk))
    have he : ‖S-E‖ ≤ _ := B.freeze_error (h0.trans (ht (Nat.zero_le n))) hstep (hε n (Nat.lt_succ_self n))
    rw [frozenProduct, B.transition_compose (t 0) (t n) (t (n+1))]
    change ‖A*S-P*E‖ ≤ _
    calc
      _ = ‖(A-P)*S+P*(S-E)‖ := by rw [sub_mul,mul_sub]; abel_nf
      _ ≤ ‖(A-P)*S‖+‖P*(S-E)‖ := norm_add_le _ _
      _ ≤ ‖A-P‖+‖S-E‖ := by
        apply add_le_add
        · exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hs)
        · exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hp)
      _ ≤ _ := by linarith [ha,he]

theorem frozenProduct_uniform_error (B : Background) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (t : ℕ → ℝ) (n : ℕ), Monotone t → t 0 = 0 → t n = T →
      (∀ k < n, t (k+1)-t k ≤ δ) →
      ‖B.frozenProduct t n - B.transition 0 T‖ ≤ T*ε := by
  have hc : Continuous B.generator := continuous_pi fun i => continuous_pi (B.generator_continuous i)
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 T) hc.continuousOn) ε hε
  refine ⟨δ,hδ,?_⟩
  intro t n ht h0 hn hmesh
  have hg (k : ℕ) (hk : k < n) (u : ℝ) (hu : u ∈ Icc (t k) (t (k+1))) :
      ‖B.generator (t k)-B.generator u‖ ≤ ε := by
    have hlo : 0 ≤ t k := h0 ▸ ht (Nat.zero_le k)
    have hhi : t (k+1) ≤ T := hn ▸ ht (Nat.succ_le_of_lt hk)
    rw [← dist_eq_norm]
    refine h _ ⟨hlo,(ht (Nat.le_succ k)).trans hhi⟩ _ ⟨hlo.trans hu.1,hu.2.trans hhi⟩ ?_
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hu.1)]
    linarith [hmesh k hk,hu.2]
  simpa only [h0,hn,sub_zero] using B.frozenProduct_error t ht (by rw [h0]) n hg

theorem frozenProduct_tendsto (B : Background) {T : ℝ} (hT : 0 ≤ T)
    (t : ℕ → ℕ → ℝ) (length : ℕ → ℕ) (ht : ∀ m, Monotone (t m))
    (h0 : ∀ m, t m 0 = 0) (hend : ∀ m, t m (length m) = T)
    (hmesh : ∀ δ > 0, ∀ᶠ m in atTop, ∀ k < length m, t m (k+1)-t m k ≤ δ) :
    Tendsto (fun m => B.frozenProduct (t m) (length m)) atTop (𝓝 (B.transition 0 T)) := by
  apply (Metric.tendsto_nhds (α := Matrix LinkedPairState LinkedPairState ℝ)).mpr
  intro ε hε
  have hpos : 0 < T+1 := by linarith
  obtain ⟨δ,hδ,h⟩ := B.frozenProduct_uniform_error T (div_pos hε hpos)
  filter_upwards [hmesh δ hδ] with m hm
  rw [dist_eq_norm]
  refine (h (t m) (length m) (ht m) (h0 m) (hend m) hm).trans_lt ?_
  rw [← mul_div_assoc,div_lt_iff₀ hpos]
  nlinarith

end Rhone.Statistics.LinkedNeutralBackgroundFlow.Background
