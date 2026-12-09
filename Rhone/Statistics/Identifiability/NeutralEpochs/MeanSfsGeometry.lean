/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Statistics.Identifiability.NeutralEpochs.FiniteMomentGeometry
public import Rhone.Statistics.Identifiability.NeutralEpochs.ClockEpochApproximation

/-! # An observable neutral expected-SFS criterion for every finite sample -/

@[expose] public section

namespace Rhone.Statistics.Identifiability

open Coalescent MeasureTheory Set
open scoped NNReal

private theorem kingmanClockMoments_zero (m : ℕ) (ν : ℝ → ℝ) :
    kingmanClockMoments (m + 1) ν 0 = clockLaplace ν 1 := by
  norm_num [kingmanClockMoments, coalRate]

private theorem kingmanClockMoments_succ {m : ℕ} (ν : ℝ → ℝ) (i : Fin m) :
    kingmanClockMoments (m + 1) ν i.succ = clockLaplace ν (coalRate (i.val + 3)) := by
  rfl

private theorem clockLaplace_one_pos_of_finite_baseline {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Ioi 0)) :
    0 < clockLaplace ν 1 := by
  have h := neutral_clock_strict_polynomial_support hν hI (fun _ : Fin 0 => 0) (fun _ => 0) 1
    (by simp) (by exact ⟨1 / 2, by norm_num, by simp⟩)
  simpa using h

/-- Source: wakeley2009, sec. 3.2; myers_fefferman_patterson2008, secs. 3–5. -/
theorem exists_positive_epochs_kingman_mean_sfs_iff {m : ℕ}
    (θ : ℝ≥0) (hθ : (θ : ℝ) ≠ 0) (s : Fin (m + 1) → ℝ) :
    let b := (kingmanClockToSfsEquiv (m + 1) θ hθ).symm s
    (∃ (K : ℕ) (c a : ℕ → ℝ), IsEpochSchedule K c a ∧
      kingmanMeanSfs (m + 1) (piecewiseSize K c a) θ = s) ↔
      0 < b 0 ∧ (fun i => b i.succ / b 0) ∈
        interior (convexHull ℝ (neutralMonomialCurve kingmanMomentPower '' Icc 0 1)) := by
  let L := kingmanClockToSfsEquiv (m + 1) θ hθ
  let b := L.symm s
  let y (i : Fin m) := b i.succ / b 0
  change (∃ (K : ℕ) (c a : ℕ → ℝ), IsEpochSchedule K c a ∧
    kingmanMeanSfs (m + 1) (piecewiseSize K c a) θ = s) ↔
      0 < b 0 ∧ y ∈ interior (convexHull ℝ (neutralMonomialCurve kingmanMomentPower '' Icc 0 1))
  constructor
  · rintro ⟨K, c, a, hs, hm⟩
    let ν := piecewiseSize K c a
    have hν : IsSizeFunction ν := isSizeFunction_piecewiseSize hs
    have hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Ioi 0) := by
      simpa only [one_mul] using
        (integral_exp_neg_cumIntensity_piecewiseSize hs (one_pos : (0 : ℝ) < 1)).1
    have hb : b = kingmanClockMoments (m + 1) ν := by
      change (kingmanClockToSfsEquiv (m + 1) θ hθ).symm s = kingmanClockMoments (m + 1) ν
      rw [← hm, kingmanClockToSfsEquiv_symm_mean hν hI]
    have hb₀ : clockLaplace ν 1 = b 0 := by rw [hb, kingmanClockMoments_zero]
    have hb₀' : 0 < b 0 := hb₀ ▸ clockLaplace_one_pos_of_finite_baseline hν hI
    apply (exists_positive_epochs_kingman_moments_iff (b 0) y).mp
    refine ⟨K, c, a, hs, hb₀, fun i => ?_⟩
    have hbᵢ : clockLaplace ν (coalRate (i.val + 3)) = b i.succ := by
      rw [hb, kingmanClockMoments_succ]
    change clockLaplace ν (coalRate (i.val + 3)) = b 0 * (b i.succ / b 0)
    rw [hbᵢ]
    field_simp [hb₀'.ne']
  · rintro ⟨hb₀, hy⟩
    obtain ⟨K, c, a, hs, hm₀, hm⟩ :=
      (exists_positive_epochs_kingman_moments_iff (b 0) y).mpr ⟨hb₀, hy⟩
    refine ⟨K, c, a, hs, ?_⟩
    let ν := piecewiseSize K c a
    have hν : IsSizeFunction ν := isSizeFunction_piecewiseSize hs
    have hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Ioi 0) := by
      simpa only [one_mul] using
        (integral_exp_neg_cumIntensity_piecewiseSize hs (one_pos : (0 : ℝ) < 1)).1
    apply L.symm.injective
    change (kingmanClockToSfsEquiv (m + 1) θ hθ).symm (kingmanMeanSfs (m + 1) ν θ) = b
    rw [kingmanClockToSfsEquiv_symm_mean hν hI]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [kingmanClockMoments_zero]
      exact hm₀
    · rw [kingmanClockMoments_succ]
      change clockLaplace (piecewiseSize K c a) (coalRate (j.val + 3)) = b j.succ
      rw [hm j]
      unfold y
      field_simp [hb₀.ne']

/-- Source: wakeley2009, sec. 3.2. -/
theorem exists_neutral_clock_kingman_mean_sfs_iff {m : ℕ}
    (θ : ℝ≥0) (hθ : (θ : ℝ) ≠ 0) (s : Fin (m + 1) → ℝ) :
    let b := (kingmanClockToSfsEquiv (m + 1) θ hθ).symm s
    (∃ ν : ℝ → ℝ, IsSizeFunction ν ∧
      IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Ioi 0) ∧
      kingmanMeanSfs (m + 1) ν θ = s) ↔
      0 < b 0 ∧ (fun i => b i.succ / b 0) ∈
        interior (convexHull ℝ (neutralMonomialCurve kingmanMomentPower '' Icc 0 1)) := by
  have he := exists_positive_epochs_kingman_mean_sfs_iff θ hθ s
  dsimp only at he ⊢
  rw [← he]
  constructor
  · rintro ⟨ν, hν, hI, hm⟩
    obtain ⟨K, c, a, hs, h⟩ :=
      exists_positive_epochs_exact_neutral_sfs (n := m + 2) (by omega) hν hI
    refine ⟨K, c, a, hs, ?_⟩
    rw [← hm]
    funext i
    have hi := i.isLt
    exact h θ (by omega) (by omega)
  · rintro ⟨K, c, a, hs, h⟩
    refine ⟨piecewiseSize K c a, isSizeFunction_piecewiseSize hs, ?_, h⟩
    simpa only [one_mul] using
      (integral_exp_neg_cumIntensity_piecewiseSize hs (one_pos : (0 : ℝ) < 1)).1

/-- Source: wakeley2009, sec. 3.2. -/
theorem exists_neutral_clock_unfolded_sfs_iff {m : ℕ}
    (θ : ℝ≥0) (hθ : (θ : ℝ) ≠ 0) (s : Fin (m + 1) → ℝ) :
    let b := (kingmanClockToSfsEquiv (m + 1) θ hθ).symm (fun i => s i.rev)
    (∃ ν : ℝ → ℝ, IsSizeFunction ν ∧
      IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Ioi 0) ∧
      ∀ i : Fin (m + 1),
        (∫ x, markedKingmanSfs (m + 2) (i.val + 1) x ∂variableSizeMarkedLaw (m + 2) ν θ) =
          s i) ↔
      0 < b 0 ∧ (fun i => b i.succ / b 0) ∈
        interior (convexHull ℝ (neutralMonomialCurve kingmanMomentPower '' Icc 0 1)) := by
  have he := exists_neutral_clock_kingman_mean_sfs_iff θ hθ (fun i => s i.rev)
  dsimp only at he ⊢
  rw [← he]
  have hfrequency (i : Fin (m + 1)) : m + 1 - i.val = i.rev.val + 1 := by
    have hi := i.isLt
    rw [Fin.val_rev]
    omega
  constructor
  · rintro ⟨ν, hν, hI, hs⟩
    refine ⟨ν, hν, hI, ?_⟩
    funext i
    simpa only [kingmanMeanSfs, hfrequency] using hs i.rev
  · rintro ⟨ν, hν, hI, hs⟩
    refine ⟨ν, hν, hI, fun i => ?_⟩
    have hi := congrFun hs i.rev
    simpa only [kingmanMeanSfs, hfrequency, Fin.rev_rev] using hi

end Rhone.Statistics.Identifiability
