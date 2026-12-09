/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Statistics.Identifiability.GenicSfs.SfsLocalOverlap

/-! # Local finite-epoch clock moment correction on general intensity grids -/

@[expose] public section
namespace Rhone.Statistics.Identifiability

open Coalescent Filter Finset Matrix
open scoped Topology

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
noncomputable def epochMomentResponse {m K : ℕ} (r : Fin m → ℝ) (x : ℕ → ℝ)
    (active : Fin m ↪ Fin (K + 1)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => epochWeight K x (r i) (active j).val / r i

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem eventually_exists_neutral_clock_moments_around_grid {m K : ℕ}
    (r : Fin m → ℝ) (hr : ∀ i, 0 < r i) (x a : ℕ → ℝ)
    (hx0 : x 0 = 0) (hx : ∀ e, e < K → x e < x (e + 1))
    (ha : ∀ e, e ≤ K → 0 < a e) (active : Fin m ↪ Fin (K + 1))
    (hdet : IsUnit (epochMomentResponse r x active).det) :
    ∀ᶠ y : Fin m → ℝ in 𝓝 (fun i =>
      clockLaplace (piecewiseSize K (gridChangePoint x a) a) (r i)),
      ∃ b : ℕ → ℝ, IsEpochSchedule K (gridChangePoint x b) b ∧
        (∀ e, (∀ j : Fin m, (active j).val ≠ e) → b e = a e) ∧
        ∀ i, clockLaplace (piecewiseSize K (gridChangePoint x b) b) (r i) = y i := by
  classical
  let z (i : Fin m) := clockLaplace (piecewiseSize K (gridChangePoint x a) a) (r i)
  let W := epochMomentResponse r x active
  let d (y : Fin m → ℝ) := W⁻¹ *ᵥ (y - z)
  let Δ (y : Fin m → ℝ) (e : ℕ) := ∑ j : Fin m, if (active j).val = e then d y j else 0
  have hd0 : d z = 0 := by simp [d]
  have hΔ0 (e : ℕ) : Δ z e = 0 := by simp [Δ, hd0]
  have hdcont (j : Fin m) : Continuous fun y : Fin m → ℝ => d y j := by
    change Continuous (fun y : Fin m → ℝ => ∑ i, W⁻¹ j i * (y i - z i))
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((continuous_apply i).sub continuous_const)
  have hΔcont (e : ℕ) : Continuous fun y : Fin m → ℝ => Δ y e := by
    apply continuous_finsetSum
    intro j _
    by_cases h : (active j).val = e
    · simpa [h] using hdcont j
    · simpa [h] using (continuous_const (y := (0 : ℝ)) :
        Continuous (fun _ : Fin m → ℝ => (0 : ℝ)))
  have hpos : ∀ᶠ y : Fin m → ℝ in 𝓝 z, ∀ e : Fin (K + 1), 0 < a e + Δ y e := by
    apply Filter.eventually_all.mpr
    intro e
    have ho : IsOpen {y : Fin m → ℝ | 0 < a e + Δ y e} :=
      isOpen_lt continuous_const (continuous_const.add (hΔcont e))
    apply ho.mem_nhds
    change 0 < a e + Δ z e
    simpa [hΔ0] using ha e (Nat.le_of_lt_succ e.isLt)
  change ∀ᶠ y : Fin m → ℝ in 𝓝 z, _
  filter_upwards [hpos] with y hy
  let b (e : ℕ) := a e + Δ y e
  have hb (e : ℕ) (he : e ≤ K) : 0 < b e := hy ⟨e, Nat.lt_succ_of_le he⟩
  have hs (u : ℕ → ℝ) (hu : ∀ e, e ≤ K → 0 < u e) :
      IsEpochSchedule K (gridChangePoint x u) u := isEpochSchedule_gridChangePoint hx hu
  refine ⟨b, hs b hb, ?_, ?_⟩
  · intro e he
    simp [b, Δ, he]
  · intro i
    have hClock (u : ℕ → ℝ) (hu : ∀ e, e ≤ K → 0 < u e) :
        clockLaplace (piecewiseSize K (gridChangePoint x u) u) (r i) =
          ∑ e ∈ range (K + 1), u e * (epochWeight K x (r i) e / r i) := by
      rw [clockLaplace_piecewiseSize (hs u hu) (hr i), mul_sum]
      apply sum_congr rfl
      intro e he
      have he' : e ≤ K := Nat.le_of_lt_succ (mem_range.mp he)
      rw [epochWeight_congr (fun _ hj => epochIntensity_gridChangePoint hx0 hu hj) (r i) he']
      ring
    have hWd : W *ᵥ d y = y - z := by
      rw [show d y = W⁻¹ *ᵥ (y - z) from rfl, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have hpert : ∑ e ∈ range (K + 1), Δ y e * (epochWeight K x (r i) e / r i) =
        (W *ᵥ d y) i := by
      unfold Δ
      simp_rw [sum_mul, ite_mul, zero_mul]
      rw [sum_comm]
      change (∑ j : Fin m, ∑ e ∈ range (K + 1), if (active j).val = e then
            d y j * (epochWeight K x (r i) e / r i) else 0) =
        ∑ j : Fin m, W i j * d y j
      apply sum_congr rfl
      intro j _
      rw [sum_ite_eq, ite_eq_left (mem_range.mpr (active j).isLt)]
      change _ = (epochWeight K x (r i) (active j).val / r i) * d y j
      ring
    rw [hClock b hb]
    simp only [b, add_mul, sum_add_distrib]
    rw [← hClock a ha, hpert, hWd]
    change z i + (y i - z i) = y i
    ring

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem eventually_exists_positive_moment_correction_of_tendsto {J : Type*}
    {l : Filter J} {m : ℕ} {W : J → Matrix (Fin m) (Fin m) ℝ}
    {W₀ : Matrix (Fin m) (Fin m) ℝ} (hW : Tendsto W l (𝓝 W₀)) (hdet : W₀.det ≠ 0)
    {y : J → Fin m → ℝ} {target : Fin m → ℝ} (hy : Tendsto y l (𝓝 target))
    (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) :
    ∀ᶠ j in l, ∃ b : Fin m → ℝ, (∀ i, 0 < a i + b i) ∧ y j + W j *ᵥ b = target := by
  let d (j : J) := (W j)⁻¹ *ᵥ (target - y j)
  have hInv : ContinuousAt (Inv.inv : Matrix (Fin m) (Fin m) ℝ → _) W₀ :=
    continuousAt_matrix_inv W₀ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet)
  have hMat : Tendsto (fun j => (W j)⁻¹) l (𝓝 W₀⁻¹) := hInv.tendsto.comp hW
  have hRhs : Tendsto (fun j => target - y j) l (𝓝 (0 : Fin m → ℝ)) := by
    have ht : Tendsto (fun _ : J => target) l (𝓝 target) := tendsto_const_nhds
    simpa only [sub_self] using ht.sub hy
  have hComb : Continuous (fun p : Matrix (Fin m) (Fin m) ℝ × (Fin m → ℝ) => p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have hd : Tendsto d l (𝓝 0) := by
    have h := hComb.continuousAt.tendsto.comp (hMat.prodMk_nhds hRhs)
    simpa only [d, Function.comp_def, Matrix.mulVec_zero] using h
  have hpos : ∀ᶠ j in l, ∀ i : Fin m, 0 < a i + d j i := by
    apply Filter.eventually_all.mpr
    intro i
    have hi := (continuous_apply i).continuousAt.tendsto.comp hd
    have hn := tendsto_const_nhds.add hi (f := fun _ : J => a i)
    have h : 0 < a i + (0 : Fin m → ℝ) i := by simpa using ha i
    exact hn.eventually (lt_mem_nhds h)
  have hD := continuous_id.matrix_det.continuousAt.tendsto.comp hW
  have hinv : ∀ᶠ j in l, IsUnit (W j).det :=
    (hD.eventually (isOpen_ne.mem_nhds hdet)).mono fun _ h => isUnit_iff_ne_zero.mpr h
  filter_upwards [hpos, hinv] with j hp hj
  refine ⟨d j, hp, ?_⟩
  rw [show d j = (W j)⁻¹ *ᵥ (target - y j) from rfl, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hj, Matrix.one_mulVec]
  abel

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
noncomputable def epochBlockMomentResponse {m : ℕ} (r : Fin m → ℝ) (K : ℕ)
    (x a : ℕ → ℝ) (label : ℕ → Option (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => ∑ e ∈ range (K + 1),
    if label e = some j then a e * (epochWeight K x (r i) e / r i) else 0

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem exists_exact_epoch_clock_of_block_response_limit {m : ℕ}
    (r : Fin m → ℝ) (hr : ∀ i, 0 < r i) {target : Fin m → ℝ}
    (K : ℕ → ℕ) (x a : ℕ → ℕ → ℝ) (label : ℕ → ℕ → Option (Fin m))
    (hx0 : ∀ n, x n 0 = 0) (hx : ∀ n e, e < K n → x n e < x n (e + 1))
    (ha : ∀ n e, e ≤ K n → 0 < a n e)
    (hY : Tendsto (fun n i => clockLaplace
      (piecewiseSize (K n) (gridChangePoint (x n) (a n)) (a n)) (r i)) atTop (𝓝 target))
    {W₀ : Matrix (Fin m) (Fin m) ℝ} (hdet : W₀.det ≠ 0)
    (hW : Tendsto (fun n => epochBlockMomentResponse r (K n) (x n) (a n) (label n))
      atTop (𝓝 W₀)) :
    ∃ (N : ℕ) (c b : ℕ → ℝ), IsEpochSchedule N c b ∧
      ∀ i, clockLaplace (piecewiseSize N c b) (r i) = target i := by
  classical
  obtain ⟨n, d, hd, hsolve⟩ :=
    (eventually_exists_positive_moment_correction_of_tendsto hW hdet hY (fun _ => 1)
      (fun _ => zero_lt_one)).exists
  let b (e : ℕ) := a n e * (1 + ∑ j : Fin m, if label n e = some j then d j else 0)
  have hb (e : ℕ) (he : e ≤ K n) : 0 < b e := by
    apply mul_pos (ha n e he)
    cases label n e with
    | none => simp
    | some j =>
      simp only [Option.some.injEq]
      rw [sum_ite_eq, ite_eq_left (mem_univ j)]
      exact hd j
  have hschedule (u : ℕ → ℝ) (hu : ∀ e, e ≤ K n → 0 < u e) :
      IsEpochSchedule (K n) (gridChangePoint (x n) u) u :=
    isEpochSchedule_gridChangePoint (hx n) hu
  refine ⟨K n, gridChangePoint (x n) b, b, hschedule b hb, fun i => ?_⟩
  have hClock (u : ℕ → ℝ) (hu : ∀ e, e ≤ K n → 0 < u e) :
      clockLaplace (piecewiseSize (K n) (gridChangePoint (x n) u) u) (r i) =
        ∑ e ∈ range (K n + 1), u e * (epochWeight (K n) (x n) (r i) e / r i) := by
    rw [clockLaplace_piecewiseSize (hschedule u hu) (hr i), mul_sum]
    apply sum_congr rfl
    intro e he
    have he' : e ≤ K n := Nat.le_of_lt_succ (mem_range.mp he)
    rw [epochWeight_congr (fun _ hj => epochIntensity_gridChangePoint (hx0 n) hu hj) (r i) he']
    ring
  have hp (e : ℕ) :
      b e * (epochWeight (K n) (x n) (r i) e / r i) =
        a n e * (epochWeight (K n) (x n) (r i) e / r i) +
        ∑ j : Fin m, if label n e = some j then
          (a n e * (epochWeight (K n) (x n) (r i) e / r i)) * d j else 0 := by
    rw [show b e = a n e * (1 + ∑ j : Fin m, if label n e = some j then d j else 0) from rfl]
    rw [mul_add, mul_one, add_mul, mul_sum, sum_mul]
    congr 1
    apply sum_congr rfl
    intro j _
    split_ifs <;> ring
  have hs := congrFun hsolve i
  change clockLaplace (piecewiseSize (K n) (gridChangePoint (x n) (a n)) (a n)) (r i) +
    ((epochBlockMomentResponse r (K n) (x n) (a n) (label n)) *ᵥ d) i = target i at hs
  rw [hClock (a n) (ha n)] at hs
  rw [hClock b hb]
  simp_rw [hp, sum_add_distrib]
  rw [sum_comm]
  convert hs using 2
  unfold Matrix.mulVec dotProduct epochBlockMomentResponse
  apply sum_congr rfl
  intro j _
  change _ = (∑ e ∈ range (K n + 1), if label n e = some j then
    a n e * (epochWeight (K n) (x n) (r i) e / r i) else 0) * d j
  rw [sum_mul]
  apply sum_congr rfl
  intro e _
  split_ifs <;> simp

end Rhone.Statistics.Identifiability
