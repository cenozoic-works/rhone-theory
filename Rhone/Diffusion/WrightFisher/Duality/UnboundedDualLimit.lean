/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Duality.UnboundedDualApproximation

/-! # Limits of killed finite caps on bounded degree payoffs -/

@[expose] public section

namespace Rhone.Diffusion

open Filter Topology Rhone.MarkovChain

section Cap

variable (b a d : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d)

theorem wfTruncatedDualChain_semigroup_absorbed (K : ℕ) (t : ℝ) (j : wfTruncatedDualState K) :
    (wfTruncatedDualChain b a d hb ha hd K).semigroup t none j =
      if j = none then 1 else 0 := by
  let R := wfTruncatedDualChain b a d hb ha hd K
  have hD (u : ℝ) : HasDerivAt (fun v => R.semigroup v none j) 0 u := by
    convert R.hasDerivAt_semigroup' u none j using 1
    simp [Matrix.mul_apply, R, wfTruncatedDualChain, wfTruncatedDualMatrix]
  change R.semigroup t none j = _
  rw [is_const_of_deriv_eq_zero (fun u => (hD u).differentiableAt) (fun u => (hD u).deriv) t 0,
    R.semigroup_zero]
  simp [Matrix.one_apply, eq_comm]

theorem wfCapExpectation_zero_time (K : ℕ) (v : ℕ → ℝ) {n : ℕ} (hn : n ≤ K) :
    wfCapExpectation b a d hb ha hd K v n 0 = v n := by
  rw [wfCapExpectation, dite_eq_left hn, RateChain.semigroup_zero]
  simp [Matrix.one_apply, wfCapPayoff]

theorem wfCapExpectation_congr (K : ℕ) {v w : ℕ → ℝ}
    (h : ∀ n ≤ K, v n = w n) (n : ℕ) (t : ℝ) :
    wfCapExpectation b a d hb ha hd K v n t = wfCapExpectation b a d hb ha hd K w n t := by
  have hp : wfCapPayoff K v = wfCapPayoff K w := by
    funext i
    cases i with
    | none => rfl
    | some i => exact h i.val (by omega)
  simp only [wfCapExpectation, hp]

theorem continuous_wfCapExpectation (K : ℕ) (v : ℕ → ℝ) (n : ℕ) :
    Continuous (wfCapExpectation b a d hb ha hd K v n) := by
  by_cases hn : n ≤ K
  · let i : Fin (K + 1) := ⟨n, by omega⟩
    have he : wfCapExpectation b a d hb ha hd K v n = (fun t =>
        ∑ j, (wfTruncatedDualChain b a d hb ha hd K).semigroup t (some i) j * wfCapPayoff K v j) :=
      funext (wfCapExpectation_of_le b a d hb ha hd K v i)
    rw [he]
    exact continuous_finsetSum _ fun j _ =>
      (continuous_iff_continuousAt.mpr fun u =>
        ((wfTruncatedDualChain b a d hb ha hd K).hasDerivAt_semigroup u (some i) j).continuousAt
      ).mul continuous_const
  · have he : wfCapExpectation b a d hb ha hd K v n = fun _ => 0 := by
      funext t
      simp [wfCapExpectation, hn]
    rw [he]
    exact continuous_const

theorem hasDerivAt_wfCapExpectation (K : ℕ) (v : ℕ → ℝ) {n : ℕ} (hn : n < K) (t : ℝ) :
    let f := wfCapExpectation b a d hb ha hd K v
    HasDerivAt (f n) ((wfMomentRate n + (n : ℝ) * a / 2) * (f (n - 1) t - f n t) +
      b * (n : ℝ) * (f (n + 1) t - f n t) - (n : ℝ) * d / 2 * f n t) t := by
  let f := wfCapExpectation b a d hb ha hd K v
  let R := wfTruncatedDualChain b a d hb ha hd K
  let i : Fin (K + 1) := ⟨n, by omega⟩
  let g (j : wfTruncatedDualState K) :=
    ∑ m, R.semigroup t j m * wfCapPayoff K v m
  have hD : HasDerivAt (f n)
      (∑ j, ((R.Q * R.semigroup t) (some i) j) * wfCapPayoff K v j) t := by
    have hd' := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (R.hasDerivAt_semigroup' t (some i) j).mul_const (wfCapPayoff K v j)
    have he : f n = fun u => ∑ j, R.semigroup u (some i) j * wfCapPayoff K v j :=
      funext (wfCapExpectation_of_le b a d hb ha hd K v i)
    rw [he]
    exact hd'
  have hSum : (∑ j, ((R.Q * R.semigroup t) (some i) j) * wfCapPayoff K v j) =
      ∑ j, R.Q (some i) j * g j := by
    simp only [Matrix.mul_apply, g, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hSum] at hD
  change HasDerivAt (f n) _ t
  convert hD using 1
  change _ = ∑ j, wfTruncatedDualMatrix b a d K (some i) j * g j
  rw [wfTruncatedDualMatrix_apply]
  have gnone : g none = 0 := by
    simp [g, R, wfTruncatedDualChain_semigroup_absorbed, wfCapPayoff]
  have gsome (j : Fin (K + 1)) : g (some j) = f j.val t :=
    (wfCapExpectation_of_le b a d hb ha hd K v j t).symm
  have hI : i.val < K := hn
  simp only [wfTruncatedDualDown, wfTruncatedDualUp, dite_eq_left hI, gsome, gnone, i, f]
  ring

theorem abs_sub_wfCapExpectation_le (K L : ℕ) (hKL : K < L)
    (v : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (hv : ∀ n, |v n| ≤ B)
    (n : Fin (K + 1)) {t : ℝ} (ht : 0 ≤ t) :
    |wfCapExpectation b a d hb ha hd L v n.val t -
      wfCapExpectation b a d hb ha hd K v n.val t| ≤
      B * b * (K : ℝ) * t * Real.exp ((b + 1 / 4) ^ 2 * t) *
        (2 : ℝ) ^ n.val / (2 : ℝ) ^ K := by
  have h := wfMomentSystem_cap_approximation b a d hb ha hd
    (fun j u => wfCapExpectation b a d hb ha hd L v j u)
    (continuous_wfCapExpectation b a d hb ha hd L v) B
    (fun j _ hu => abs_wfCapExpectation_le b a d hb ha hd L v hB hv j hu)
    K (fun j hj u _ =>
      (hasDerivAt_wfCapExpectation b a d hb ha hd L v (hj.trans_lt hKL) u).hasDerivWithinAt)
    n ht
  rw [wfCapExpectation_congr b a d hb ha hd K
    (fun j hj => wfCapExpectation_zero_time b a d hb ha hd L v (hj.trans hKL.le))] at h
  exact h

end Cap

noncomputable def wfUnboundedExpectation (b a d : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (v : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  limUnder atTop (fun K => wfCapExpectation b a d hb ha hd K v n t)

theorem tendsto_wfCapExpectation (b a d : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (v : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (hv : ∀ n, |v n| ≤ B)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun K => wfCapExpectation b a d hb ha hd K v n t) atTop
      (𝓝 (wfUnboundedExpectation b a d hb ha hd v n t)) := by
  apply CauchySeq.tendsto_limUnder
  let C : ℝ := B * b * t * Real.exp ((b + 1 / 4) ^ 2 * t) * (2 : ℝ) ^ n
  have hlim : Tendsto (fun K : ℕ => C * ((K : ℝ) * (1 / 2 : ℝ) ^ K)) atTop (𝓝 0) := by
    simpa using (tendsto_self_mul_const_pow_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_ge_atTop n).and (hlim.eventually_lt_const hε))
  refine ⟨N, ?_⟩
  have hDist (i j : ℕ) (hNi : N ≤ i) (hij : i < j) :
      dist (wfCapExpectation b a d hb ha hd i v n t)
        (wfCapExpectation b a d hb ha hd j v n t) < ε := by
    rw [Real.dist_eq, abs_sub_comm]
    have hi := (hN i hNi).1
    refine (abs_sub_wfCapExpectation_le b a d hb ha hd i j hij
      v hB hv ⟨n, by omega⟩ ht).trans_lt ?_
    convert (hN i hNi).2 using 1
    dsimp only [C]
    simp only [div_eq_mul_inv, ← inv_pow]
    ring
  intro i hi j hj
  rcases lt_trichotomy i j with h | rfl | h
  · exact hDist i j hi h
  · simpa using hε
  · rw [dist_comm]
    exact hDist j i hj h

end Rhone.Diffusion
