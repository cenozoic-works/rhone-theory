/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.Structured.IslandEffectiveSize

/-! # Effective sizes of the symmetric island pair in local-deme coalescent time -/

@[expose] public section

namespace Rhone.Statistics.IslandSourceNormalizedEffectiveSize

open Filter Finset MeasureTheory
open Rhone.MarkovChain.Identifiability Rhone.Statistics.Identifiability IslandEffectiveSize
open scoped Matrix Topology

noncomputable def rejoiningRate (k : ℕ) (M : ℝ) : ℝ := M / ((k : ℝ) + 1)

private theorem total_separation (k : ℕ) (M : ℝ) :
    ((k : ℝ) + 1) * rejoiningRate k M = M := by
  unfold rejoiningRate
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Source: durrett2008, sec. 4.6, eq. (4.10)–(4.11), pp. 150–151. -/
theorem source_pair_generator (k : ℕ) (M : ℝ) :
    let g := rejoiningRate k M
    pairGenerator k 1 (g / 2) = ![![-(1 + M), M], ![g, -g]] := by
  dsimp
  have h : 2 * totalMigration k (rejoiningRate k M / 2) = M := by
    unfold totalMigration
    linear_combination total_separation k M
  rw [pairGenerator, h, show -(1 : ℝ) - M = -(1 + M) by ring,
    show 2 * (rejoiningRate k M / 2) = rejoiningRate k M by ring,
    show -2 * (rejoiningRate k M / 2) = -rejoiningRate k M by ring]

theorem source_pair_tail (k : ℕ) {M t : ℝ} (hM : 0 < M) (ht : 0 ≤ t) (i : Fin 2) :
    let g := rejoiningRate k M
    survival k g i t = (SpatialPairDesign.pairLaw k 1 (g / 2) i (Set.Ioi t)).toReal := by
  have hg : 0 < rejoiningRate k M := by unfold rejoiningRate; positivity
  exact survival_pair_tail hg ht i

noncomputable def slowDecay (k : ℕ) (M : ℝ) : ℝ :=
  let g := rejoiningRate k M
  ((1 + M + g) - Real.sqrt ((1 + M + g) ^ 2 - 4 * g)) / 2

private theorem slowDecay_eq (k : ℕ) (M : ℝ) :
    slowDecay k M = slowRate k (rejoiningRate k M) := by
  unfold slowDecay slowRate discriminant sumRates
  have h : 1 + ((k : ℝ) + 2) * rejoiningRate k M = 1 + M + rejoiningRate k M := by
    linarith [total_separation k M]
  rw [h]

theorem source_island_slow_eigenvector (k : ℕ) {M : ℝ} (hM : 0 < M) :
    let g := rejoiningRate k M
    ∃ v : Fin 2 → ℝ, (∀ i, 0 < v i) ∧
      (![![-(1 + M), M], ![g, -g]] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v =
        (-slowDecay k M) • v := by
  have hg : 0 < rejoiningRate k M := by unfold rejoiningRate; positivity
  dsimp
  refine ⟨slowVector k (rejoiningRate k M), ?_, ?_⟩
  · intro i
    exact (slowVector_bounds k hg i).1.trans_le (slowVector_bounds k hg i).2.1
  · rw [← source_pair_generator, slowDecay_eq]
    exact slowVector_eigen k hg

/-- Source: durrett2008, sec. 4.6, eq. (4.10)–(4.11), pp. 150–151. -/
theorem source_island_spectral_effective_size (k : ℕ) {M : ℝ} (hM : 0 < M) (i : Fin 2) :
    let g := rejoiningRate k M
    let κ := slowDecay k M
    0 < κ ∧
    Tendsto (fun t => -Real.log (survival k g i t) / t) atTop (𝓝 κ) ∧
    Tendsto (fun t => (-Real.log (survival k g i t) / t)⁻¹) atTop (𝓝 κ⁻¹) := by
  dsimp
  rw [slowDecay_eq]
  have hg : 0 < rejoiningRate k M := by unfold rejoiningRate; positivity
  exact ⟨slowRate_positive k hg, survival_log_rate k hg i,
    (survival_log_rate k hg i).inv₀ (slowRate_positive k hg).ne'⟩

private theorem average_labeled_pairs (k : ℕ) (same diff : ℝ) :
    (∑ a : Fin (k+2), ∑ b : Fin (k+2), if a = b then same else diff) / ((k : ℝ) + 2)^2 =
      same / ((k : ℝ) + 2) + (1 - 1 / ((k : ℝ) + 2)) * diff := by
  have hsum (a : Fin (k+2)) :
      (∑ b : Fin (k+2), if a = b then same else diff) =
        (same - diff) + ((k : ℝ) + 2) * diff := by
    calc
      _ = ∑ b : Fin (k+2), ((if a = b then same - diff else 0) + diff) :=
        Finset.sum_congr rfl fun b _ => by split <;> simp_all
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_ite_eq, nsmul_eq_mul]
  simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_ofNat]
  have h : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

theorem uniform_labeled_same_deme_mass (k : ℕ) :
    (∑ a : Fin (k+2), ∑ b : Fin (k+2), (if a = b then (1 : ℝ) else 0)) /
      ((k : ℝ) + 2)^2 = 1 / ((k : ℝ) + 2) := by
  simpa using average_labeled_pairs k 1 0

noncomputable def labeledPairSurvival (k : ℕ) (M t : ℝ) : ℝ :=
  (∑ a : Fin (k+2), ∑ b : Fin (k+2),
    if a = b then survival k (rejoiningRate k M) 0 t
    else survival k (rejoiningRate k M) 1 t) / ((k : ℝ) + 2)^2

/-- Source: durrett2008, sec. 4.6, Thm. 4.12, eq. (4.10)–(4.11), pp. 150–151. -/
theorem source_island_inbreeding_effective_size (k : ℕ) (M : ℝ) :
    labeledPairSurvival k M 0 = 1 ∧
    HasDerivAt (labeledPairSurvival k M) (-1 / ((k : ℝ) + 2)) 0 ∧
    (-(deriv (labeledPairSurvival k M) 0) / labeledPairSurvival k M 0)⁻¹ = (k : ℝ) + 2 := by
  have hl : labeledPairSurvival k M = uniformlySampledSurvival k (rejoiningRate k M) := by
    funext t
    exact average_labeled_pairs k _ _
  rw [hl]
  exact ⟨uniformly_sampled_initial k _, uniformly_sampled_derivative k _, initial_effective_ratio k _⟩

end Rhone.Statistics.IslandSourceNormalizedEffectiveSize
