/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.PathSpace.HalfLineNeutralWeakLimit
public import Rhone.Diffusion.WrightFisher.DiffusionLawExistsUnique

/-!
# Half-line Skorokhod J1 limits for one-copy partial-replacement overlap chains

Identifies the explicit one-copy partial-replacement kernel on `M` gene copies with the neutral
Moran chain `moranChain M 1`, establishes half-line Skorokhod `J1` convergence to the neutral
Wright–Fisher diffusion for both haploid (`M = N`, clock `N^2 / 2`) and diploid (`M = 2N`, clock
`2N^2`) populations, and records exact generator separations for the literal `M/2` and unadjusted
`N^2 / 2` diploid clocks.

Source: berestycki2009, Theorem 2.6, Eq. (32), p. 49 (arXiv:0909.3985v1).
-/

@[expose] public section
noncomputable section

namespace Rhone.Diffusion

open Filter MeasureTheory Topology Set MarkovChain
open scoped NNReal BoundedContinuousFunction

noncomputable local instance wfOverlapMetric : MetricSpace (HalfLineCadlag ℝ) :=
  averagedHalfLineMetric ℝ
noncomputable local instance wfOverlapTop : TopologicalSpace (HalfLineCadlag ℝ) :=
  (averagedHalfLineMetric ℝ).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
noncomputable local instance wfOverlapMeas : MeasurableSpace (HalfLineCadlag ℝ) :=
  @borel _ (averagedHalfLineTopology ℝ)
local instance wfOverlapBorel : BorelSpace (HalfLineCadlag ℝ) :=
  ⟨congrArg (@borel (HalfLineCadlag ℝ)) (averagedHalfLineMetric_topology ℝ).symm⟩

/-- Explicit one-copy partial-replacement kernel on `M` gene copies: retain `M - 1` distinct old
copies (uniform victim among all `M`) and produce one newborn from an independently uniform old
parent among all `M` copies (including the replaced copy). -/
def oneReplacementKernel (M : ℕ) (i j : Fin (M + 1)) : ℝ :=
  let p1 : ℝ := ((i : ℕ) : ℝ) / M
  let p0 : ℝ := ((M : ℝ) - (i : ℕ)) / M
  (if (j : ℕ) = (i : ℕ) then p1 * p1 + p0 * p0 else 0)
    + (if (j : ℕ) = (i : ℕ) + 1 then p1 * p0 else 0)
    + (if (i : ℕ) = (j : ℕ) + 1 then p0 * p1 else 0)

/-- The one-copy partial-replacement kernel coincides entrywise with the neutral Moran kernel. -/
theorem oneReplacementKernel_eq_moran (M : ℕ) (hM : 0 < M) (i j : Fin (M + 1)) :
    oneReplacementKernel M i j = (moranChain M 1 one_pos).P i j := by
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hup : (((i : ℕ) : ℝ) / M) * (((M : ℝ) - (i : ℕ)) / M) = moranUp M 1 i := by
    rw [moranUp_one]
    field_simp
  have hdn : (((M : ℝ) - (i : ℕ)) / M) * (((i : ℕ) : ℝ) / M) = moranDown M 1 i := by
    rw [moranDown_one]
    field_simp
  have hstay : (((i : ℕ) : ℝ) / M) * (((i : ℕ) : ℝ) / M) +
      (((M : ℝ) - (i : ℕ)) / M) * (((M : ℝ) - (i : ℕ)) / M) =
      1 - moranUp M 1 i - moranDown M 1 i := by
    rw [moranUp_one, moranDown_one]
    field_simp
    ring
  change oneReplacementKernel M i j = moranRow M 1 i j
  unfold oneReplacementKernel moranRow
  dsimp only
  rw [hstay, hup, hdn]

/-- Haploid overlapping-generations (`M = N` gene copies, clock `N^2 / 2` replacements per unit
time): weak convergence in the Borel half-line Skorokhod `J1` topology to the unique neutral
Wright–Fisher diffusion.

Source: berestycki2009, Theorem 2.6, Eq. (32), p. 49 (arXiv:0909.3985v1). -/
theorem wf_haploid_overlapping_halfLineJ1_limit
    (i : ∀ N : ℕ, Fin (N + 1)) {x : ℝ}
    (hx : Tendsto (fun N : ℕ => ((i N : ℕ) : ℝ) / N) atTop (𝓝 x)) :
    ∃ P : ProbabilityMeasure C(ℝ≥0, ℝ),
      IsWrightFisherDiffusionLaw x P ∧
      Tendsto (fun N => moranChain_halfLineJ1_pathLaw N (i N)) atTop
        (𝓝 (continuousLaw_halfLineJ1 P)) := by
  have hy01 : ∀ N : ℕ, ((i N : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · exact freq_mem_Icc hN (i N)
  have hx01 : x ∈ Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto hx (Eventually.of_forall hy01)
  obtain ⟨μ, hμ⟩ := wrightFisherDiffusionLaw_exists hx01
  let P : ProbabilityMeasure C(ℝ≥0, ℝ) := ⟨μ, hμ.isProbabilityMeasure⟩
  exact ⟨P, hμ, moranChain_halfLineJ1_pathLaw_tendsto_wrightFisherDiffusion i hx hμ⟩

/-- Diploid overlapping-generations (`N` diploid individuals, `M = 2N` gene copies, clock
`(2N)^2 / 2 = 2N^2` replacements per unit time): weak convergence in the Borel half-line
Skorokhod `J1` topology to the unique neutral Wright–Fisher diffusion.

Source: berestycki2009, Theorem 2.6, Eq. (32), p. 49 (arXiv:0909.3985v1). -/
theorem wf_diploid_overlapping_halfLineJ1_limit
    (c : ∀ m : ℕ, Fin (2 * m + 1)) {x : ℝ}
    (hx : Tendsto (fun m : ℕ => ((c m : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) atTop (𝓝 x)) :
    ∃ P : ProbabilityMeasure C(ℝ≥0, ℝ),
      IsWrightFisherDiffusionLaw x P ∧
      Tendsto (fun m => moranChain_halfLineJ1_pathLaw (2 * m) (c m)) atTop
        (𝓝 (continuousLaw_halfLineJ1 P)) := by
  let i : ∀ N : ℕ, Fin (N + 1) := fun N =>
    ⟨((c (N / 2) : Fin (2 * (N / 2) + 1)) : ℕ), by
      have := (c (N / 2)).isLt
      omega⟩
  have hxi : Tendsto (fun N : ℕ => ((i N : ℕ) : ℝ) / N) atTop (𝓝 x) := by
    have h1 : Tendsto (fun N : ℕ => ((c (N / 2) : ℕ) : ℝ) / ((2 * (N / 2) : ℕ) : ℝ)) atTop
        (𝓝 x) := hx.comp (Nat.tendsto_div_const_atTop (by norm_num))
    have h2 : Tendsto (fun N : ℕ => ((2 * (N / 2) : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      have hlow : Tendsto (fun N : ℕ => 1 - 1 / (N : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with N hN
        have hNr : (0 : ℝ) < N := by exact_mod_cast hN
        have : (N : ℝ) ≤ ((2 * (N / 2) : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega)
        rw [show (1 : ℝ) - 1 / N = ((N : ℝ) - 1) / N by field_simp]
        exact div_le_div_of_nonneg_right (by linarith) hNr.le
      · filter_upwards [eventually_ge_atTop 1] with N hN
        have hNr : (0 : ℝ) < N := by exact_mod_cast hN
        have : ((2 * (N / 2) : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega)
        exact (div_le_one hNr).2 this
    have h3 := h1.mul h2
    rw [mul_one] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN2 : (0 : ℝ) < ((2 * (N / 2) : ℕ) : ℝ) := by exact_mod_cast (by omega)
    change _ = (((c (N / 2) : Fin (2 * (N / 2) + 1)) : ℕ) : ℝ) / (N : ℝ)
    field_simp
  obtain ⟨P, hP, hconv⟩ := wf_haploid_overlapping_halfLineJ1_limit i hxi
  refine ⟨P, hP, ?_⟩
  have hmul : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun m => by simp only [id]; omega) tendsto_id
  refine (hconv.comp hmul).congr fun m => ?_
  have hcast : ∀ a b : ℕ, a = b →
      ((c a : Fin (2 * a + 1)) : ℕ) = ((c b : Fin (2 * b + 1)) : ℕ) := by
    rintro a b rfl
    rfl
  have hi : i (2 * m) = c m :=
    Fin.ext (hcast _ _ (Nat.mul_div_cancel_left m (by norm_num)))
  simp only [Function.comp]
  rw [hi]

/-- Exact one-step increment of the squared allele frequency under one-copy replacement. -/
theorem moran_expect_sq_freq_sub (M : ℕ) (hM : 0 < M) (i : Fin (M + 1)) :
    (moranChain M 1 one_pos).expect (fun j => (((j : ℕ) : ℝ) / M) ^ 2) i -
        (((i : ℕ) : ℝ) / M) ^ 2 =
      2 * (((i : ℕ) : ℝ) / M) * (1 - ((i : ℕ) : ℝ) / M) / (M : ℝ) ^ 2 := by
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hexp : (moranChain M 1 one_pos).expect (fun j => (((j : ℕ) : ℝ) / M) ^ 2) i =
      (((i : ℕ) : ℝ) / M) ^ 2 +
        moranUp M 1 i * (((((i : ℕ) + 1 : ℕ) : ℝ) / M) ^ 2 - (((i : ℕ) : ℝ) / M) ^ 2) +
        moranDown M 1 i * (((((i : ℕ) - 1 : ℕ) : ℝ) / M) ^ 2 - (((i : ℕ) : ℝ) / M) ^ 2) :=
    moran_expect (N := M) (r := 1) (fun j : ℕ => ((j : ℝ) / M) ^ 2) i
  rw [hexp, moranUp_one, moranDown_one]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
  · simp [h0]
  · have hsub : ((((i : ℕ) - 1 : ℕ) : ℝ)) = ((i : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ (i : ℕ) from hpos)]
      simp
    simp only [Nat.cast_add, Nat.cast_one, hsub]
    field_simp
    ring

/-- Refutation witness for the literal discrete `M/2`-step clock: at
`x = 1/2` on `f(x) = x^2`, the rescaled generator is `1 / (4 * (2 * m))`, tending to `0 ≠ 1/4`. -/
theorem moran_literal_clock_sq_half_tendsto_zero :
    Tendsto (fun m : ℕ =>
      (((2 * (m + 1) : ℕ) : ℝ) / 2) *
        ((moranChain (2 * (m + 1)) 1 one_pos).expect
            (fun j => (((j : ℕ) : ℝ) / ((2 * (m + 1) : ℕ) : ℝ)) ^ 2)
            ⟨m + 1, by omega⟩ -
          ((((m + 1 : ℕ) : ℝ) / ((2 * (m + 1) : ℕ) : ℝ)) ^ 2)))
      atTop (𝓝 0) := by
  have hfun : (fun m : ℕ =>
      (((2 * (m + 1) : ℕ) : ℝ) / 2) *
        ((moranChain (2 * (m + 1)) 1 one_pos).expect
            (fun j => (((j : ℕ) : ℝ) / ((2 * (m + 1) : ℕ) : ℝ)) ^ 2)
            ⟨m + 1, by omega⟩ -
          ((((m + 1 : ℕ) : ℝ) / ((2 * (m + 1) : ℕ) : ℝ)) ^ 2))) =
      fun m : ℕ => (1 / 8 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    funext m
    have hpos : 0 < 2 * (m + 1) := by omega
    rw [moran_expect_sq_freq_sub (2 * (m + 1)) hpos ⟨m + 1, by omega⟩]
    have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [hfun]
  exact (tendsto_const_div_atTop_nhds_zero_nat (1 / 8 : ℝ)).comp (tendsto_add_atTop_nat 1)

/-- Refutation witness for the unadjusted diploid clock `N^2 / 2` on `2N` gene copies: at
`x = 1/2` on `f(x) = x^2`, the rescaled generator equals `1/16 ≠ 1/4` for every `N ≥ 1`. -/
theorem moran_diploid_unadjusted_clock_sq_half (N : ℕ) (hN : 0 < N) :
    ((N : ℝ) ^ 2 / 2) *
      ((moranChain (2 * N) 1 one_pos).expect
          (fun j => (((j : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ)) ^ 2) ⟨N, by omega⟩ -
        (((N : ℝ) / ((2 * N : ℕ) : ℝ)) ^ 2)) = 1 / 16 := by
  have hpos : 0 < 2 * N := by omega
  rw [moran_expect_sq_freq_sub (2 * N) hpos ⟨N, by omega⟩]
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  push_cast
  field_simp
  ring

end Rhone.Diffusion
