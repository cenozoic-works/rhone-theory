/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.QuietVisibleRate
public import Rhone.Coalescent.TwoTypeAncestry.ZeroHeredityWindows
public import Rhone.MarkovChain.PathConvergence.GridTransitionSpacing

/-! # Compact-horizon spacing of visible jumps at zero limiting heredity -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Filter MeasureTheory Matrix Rhone.MarkovChain TwoTypeLineageState
open scoped Topology

variable {α : Type*} [Fintype α] [DecidableEq α]

variable (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
  (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
  (u : ∀ N, Fin (N + 1) → ℝ) (hu₀ : ∀ N i, 0 ≤ u N i)
  (hu : ∀ N, u N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = u N)

local notation "A" => twoTypeAugmentedChain (α := α) w ρ ε hw hρ hε u hu₀ hu
local notation "c" => fun N : ℕ => (N : ℝ) * ε N

private theorem visibleSpacingFailure_subset {N : ℕ} {T step δ : ℝ} :
    FinChain.gridTransitionSpacingFailure
      (fun x y : TwoTypeLineageState N α => x.partition ≠ y.partition) T step δ ∩
        {ω | (ω 0).count = 0} ⊆
    twoTypeBadSingletonWindows N ⌊T / step⌋₊ ∪
      FinChain.gridTransitionSpacingFailure
        (FinChain.quietVisibleChange count 0 partition) T step δ :=
  by
  intro ω hω
  obtain ⟨hw, hstart⟩ := hω
  by_cases hflag : ω ∈ twoTypeBadSingletonWindows N ⌊T / step⌋₊
  · exact Or.inl hflag
  · have hgood : ∀ j < ⌊T / step⌋₊,
        (fun s => ω (j + s)) ∉ FinChain.badSingletonExcursion count 0 (clampCount N 1) partition :=
      fun _ hj h => hflag (Set.mem_iUnion.2 ⟨⟨_, hj⟩, h⟩)
    have hmark (i : ℕ) (hi : i < ⌊T / step⌋₊) (h : (ω i).partition ≠ (ω (i + 1)).partition) :
        ω ∈ FinChain.transitionEvent (FinChain.quietVisibleChange count 0 partition) i :=
      FinChain.quietVisibleChange_of_no_badSingletonExcursion count 0 (clampCount N 1)
        partition ω ⌊T / step⌋₊ hstart hgood hi.le h
    refine Or.inr ?_
    rcases hw with ⟨i, hi, hclose, h⟩ | ⟨i, hi, hclose, h⟩ | ⟨i, j, hij, hj, hclose, h, h'⟩
    · exact Or.inl ⟨i, hi, hclose, hmark i hi h⟩
    · exact Or.inr (Or.inl ⟨i, hi, hclose, hmark i hi h⟩)
    · exact Or.inr (Or.inr ⟨i, j, hij, hj, hclose, hmark i (hij.trans hj) h, hmark j hj h'⟩)

theorem eventually_twoType_visibleGridSpacing_zeroHeredity {φ η T : ℝ} (hφ : 0 < φ) (hT : 0 < T)
    (husum : ∀ N, ∑ i, u N i = 1)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 0))
    (hc : Tendsto c atTop (𝓝 0)) (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (hη : Tendsto (fun N : ℕ => 1 / ((N : ℝ) * c N)) atTop (𝓝 η))
    (x : ∀ N, TwoTypeLineageState N α) (hx : ∀ N, (x N).count = 0)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ δ > 0, δ ≤ T ∧ ∀ᶠ N in atTop,
      ((A N).pathLaw (x N)).real
        (FinChain.gridTransitionSpacingFailure
          (fun x y : TwoTypeLineageState N α => x.partition ≠ y.partition) T (c N) δ) < ζ := by
  obtain ⟨B, hB, hrare⟩ := eventually_twoType_quietVisibleChange_le_clock (α := α)
    w ρ ε hw hρ hε u hu₀ hu hc hεpos hη
  let M := 2 * B + T * B ^ 2
  let δ := min T (ζ / (4 * M))
  have hM : 0 < M := by dsimp [M]; positivity
  have hδ : 0 < δ := lt_min hT (div_pos hζ (by positivity))
  have hδ' : δ ≤ T := min_le_left _ _
  have hMδ : M * δ ≤ ζ / 4 := by
    calc
      _ ≤ M * (ζ / (4 * M)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le
      _ = _ := by field_simp
  have hflags := tendsto_twoType_badSingletonWindows_zero w ρ ε hw hρ hε u hu₀ hu
    hφ hT.le husum hwlim hρlim hc hεpos x
  have hquiet : ∀ᶠ N in atTop, 0 < c N := by
    filter_upwards [hεpos, eventually_ge_atTop 1] with N he hN
    exact mul_pos (by exact_mod_cast (show 0 < N by omega)) he
  have hsmallLim : Tendsto (fun N => B * c N) atTop (𝓝 0) := by simpa using hc.const_mul B
  have hsmall := hsmallLim.eventually_lt_const (show 0 < ζ / 4 by positivity)
  refine ⟨δ, hδ, hδ', ?_⟩
  filter_upwards [hquiet, hrare, hflags.eventually_lt_const (show 0 < ζ / 4 by positivity), hsmall]
    with N hcN hrareN hflagsN hsmallN
  let E := FinChain.gridTransitionSpacingFailure
    (fun x y : TwoTypeLineageState N α => x.partition ≠ y.partition) T (c N) δ
  let F := FinChain.gridTransitionSpacingFailure
    (FinChain.quietVisibleChange (S := TwoTypeLineageState N α) count 0 partition) T (c N) δ
  let U := twoTypeBadSingletonWindows (α := α) N ⌊T / c N⌋₊
  let P := (A N).pathLaw (x N)
  have heq : P.real E = P.real (E ∩ {ω | (ω 0).count = 0}) := by
    apply measureReal_congr
    filter_upwards [(A N).ae_eval_zero (x N)] with ω hω
    simp [hω, hx]
  have hsub : E ∩ {ω | (ω 0).count = 0} ⊆ U ∪ F := visibleSpacingFailure_subset
  have hbound : P.real F ≤ M * δ + B * c N :=
    (A N).pathLaw_real_gridTransitionSpacingFailure_clock_le (x N)
      (FinChain.quietVisibleChange count 0 partition) B hB.le hT.le hcN hδ.le hrareN
  have h : P.real E ≤ P.real U + P.real F :=
    heq.le.trans ((measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _))
  change P.real U < ζ / 4 at hflagsN
  change B * c N < ζ / 4 at hsmallN
  change P.real E < ζ
  linarith

end Rhone.Coalescent
