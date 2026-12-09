/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Statistics.Identifiability.GenicSfs.SfsLocalOverlap

/-! # Nonsingular correction windows in every proper neutral clock -/

@[expose] public section
namespace Rhone.Statistics.Identifiability

open Coalescent Filter Matrix Set MeasureTheory
open scoped Interval Topology

/-- Source: griffiths_tavare1994, sec. 2. -/
noncomputable def clockWindowEndpoint (ν : ℝ → ℝ) {m : ℕ} (j : Fin m) (d : ℝ) : ℝ :=
  cumIntensityInv ν ((j : ℝ) + d)

private theorem end_nonneg {ν : ℝ → ℝ} (hν : IsSizeFunction ν) {m : ℕ} (j : Fin m) (d : ℝ) :
    0 ≤ clockWindowEndpoint ν j d := (hν.cumIntensityInv_mem _).1

private theorem end_lt {ν : ℝ → ℝ} (hν : IsSizeFunction ν) {m : ℕ} (j : Fin m)
    {d : ℝ} (hd : 0 < d) : clockWindowEndpoint ν j 0 < clockWindowEndpoint ν j d := by
  apply (hν.lt_cumIntensityInv_iff (end_nonneg hν j 0) _).mpr
  rw [clockWindowEndpoint, hν.cumIntensity_cumIntensityInv (by positivity)]
  linarith

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
noncomputable def clockWindowMomentMatrix {m : ℕ} (ν : ℝ → ℝ) (r : Fin m → ℝ) (d : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j =>
    ∫ t in clockWindowEndpoint ν j 0..clockWindowEndpoint ν j d,
      Real.exp (-(r i * cumIntensity ν t))

private noncomputable def normalizedClockWindowMatrix {m : ℕ} (ν : ℝ → ℝ) (r : Fin m → ℝ)
    (d : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j =>
    clockWindowMomentMatrix ν r d i j / (clockWindowEndpoint ν j d - clockWindowEndpoint ν j 0)

private theorem normalized_bounds {ν : ℝ → ℝ} (hν : IsSizeFunction ν) {m : ℕ}
    (r : Fin m → ℝ) (hr : ∀ i, 0 < r i) (i j : Fin m) {d : ℝ} (hd : 0 < d) :
    Real.exp (-(r i * ((j : ℝ) + d))) ≤ normalizedClockWindowMatrix ν r d i j ∧
      normalizedClockWindowMatrix ν r d i j ≤ Real.exp (-(r i * j)) := by
  let l := clockWindowEndpoint ν j 0
  let u := clockWindowEndpoint ν j d
  let f (t : ℝ) := Real.exp (-(r i * cumIntensity ν t))
  have hlt : l < u := end_lt hν j hd
  have hl : 0 ≤ l := end_nonneg hν j 0
  have hu : 0 ≤ u := end_nonneg hν j d
  have hLo : cumIntensity ν l = (j : ℝ) := by
    unfold l clockWindowEndpoint
    rw [add_zero, hν.cumIntensity_cumIntensityInv (by positivity)]
  have hHi : cumIntensity ν u = (j : ℝ) + d :=
    hν.cumIntensity_cumIntensityInv (by positivity)
  have hm (t : ℝ) (ht : t ∈ Icc l u) :
      (j : ℝ) ≤ cumIntensity ν t ∧ cumIntensity ν t ≤ (j : ℝ) + d := by
    have ht₀ := hl.trans ht.1
    exact ⟨hLo ▸ hν.strictMonoOn.monotoneOn hl ht₀ ht.1,
      hHi ▸ hν.strictMonoOn.monotoneOn ht₀ hu ht.2⟩
  have hf : IntervalIntegrable f volume l u :=
    intervalIntegrable_exp_neg_cumIntensity hν (r i) hl hu
  change Real.exp (-(r i * ((j : ℝ) + d))) ≤ (∫ t in l..u, f t) / (u - l) ∧
    (∫ t in l..u, f t) / (u - l) ≤ Real.exp (-(r i * j))
  constructor
  · apply (le_div_iff₀ (sub_pos.mpr hlt)).mpr
    have he := intervalIntegral.integral_mono_on hlt.le intervalIntegrable_const hf
      (fun t ht => Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_left (hm t ht).2 (hr i).le)))
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using he
  · apply (div_le_iff₀ (sub_pos.mpr hlt)).mpr
    have he := intervalIntegral.integral_mono_on hlt.le hf intervalIntegrable_const
      (fun t ht => Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_left (hm t ht).1 (hr i).le)))
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using he

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem eventually_isUnit_det_clockWindowMomentMatrix {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    {m : ℕ} (r : Fin m → ℝ) (hr : ∀ i, 0 < r i) (hinj : Function.Injective r) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, IsUnit (clockWindowMomentMatrix ν r d).det := by
  classical
  let z (i : Fin m) := Real.exp (-r i)
  let V := Matrix.vandermonde z
  have hZ : Function.Injective z := fun i j h => hinj (neg_injective (Real.exp_injective h))
  have hdet : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hZ
  have hV (i j : Fin m) : V i j = Real.exp (-(r i * j)) := by
    change Real.exp (-r i) ^ (j : ℕ) = _
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have ht : Tendsto (normalizedClockWindowMatrix ν r) (𝓝[>] 0) (𝓝 V) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    rw [hV i j]
    have ht_low : Tendsto (fun d : ℝ => Real.exp (-(r i * ((j : ℝ) + d))))
        (𝓝[>] 0) (𝓝 (Real.exp (-(r i * j)))) := by
      have hc : Continuous (fun d : ℝ => Real.exp (-(r i * ((j : ℝ) + d)))) := by fun_prop
      have hh : ContinuousWithinAt (fun d : ℝ => Real.exp (-(r i * ((j : ℝ) + d))))
          (Ioi 0) 0 := (hc.continuousAt (x := 0)).continuousWithinAt
      simpa only [ContinuousWithinAt, add_zero] using hh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_low tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with d hd
      exact (normalized_bounds hν r hr i j hd).1
    · filter_upwards [self_mem_nhdsWithin] with d hd
      exact (normalized_bounds hν r hr i j hd).2
  have hDt := continuous_id.matrix_det.continuousAt.tendsto.comp ht
  filter_upwards [hDt.eventually (isOpen_ne.mem_nhds hdet), self_mem_nhdsWithin] with d hd hdpos
  let L (j : Fin m) := clockWindowEndpoint ν j d - clockWindowEndpoint ν j 0
  have hL (j : Fin m) : L j ≠ 0 := (sub_pos.mpr (end_lt hν j hdpos)).ne'
  have he : clockWindowMomentMatrix ν r d =
      normalizedClockWindowMatrix ν r d * Matrix.diagonal L := by
    ext i j
    rw [Matrix.mul_diagonal, show normalizedClockWindowMatrix ν r d i j =
      clockWindowMomentMatrix ν r d i j / L j from rfl, div_mul_cancel₀ _ (hL j)]
  rw [he, det_mul, det_diagonal, isUnit_iff_ne_zero]
  exact mul_ne_zero hd (Finset.prod_ne_zero_iff.mpr (fun j _ => hL j))

end Rhone.Statistics.Identifiability
