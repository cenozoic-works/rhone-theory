/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.TwoTypeAncestry.CountStationary
public import Rhone.MarkovChain.JumpProcesses.StationaryQuietTails
public import Rhone.MarkovChain.LumpingTrajectory

/-! # Excursion duration in the reversed two-type count chain -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter MeasureTheory ProbabilityTheory Finset Matrix
open scoped Topology ENNReal

section Lumping

variable {S T : Type*} [Fintype S] [Fintype T] [DecidableEq T]
  [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace T] [DiscreteMeasurableSpace T]
  {C : FinChain S} {D : FinChain T} {f : S → T}

theorem FinChain.Lumps.lintegral_quietExcursionDuration (hL : C.Lumps f D)
    (Q : Set T) (x : S) :
    (∫⁻ ω, DiscreteProcess.quietExcursionDuration (f ⁻¹' Q) ω ∂(C.pathLaw x)) =
      ∫⁻ ω, DiscreteProcess.quietExcursionDuration Q ω ∂(D.pathLaw (f x)) := by
  have hmeas : Measurable (fun (ω : ℕ → S) (n : ℕ) => f (ω n)) :=
    measurable_pi_iff.2 fun n => (Measurable.of_discrete (f := f)).comp (measurable_pi_apply n)
  rw [← hL.map_pathLaw x, lintegral_map
    (DiscreteProcess.measurable_quietExcursionDuration (MeasurableSet.of_discrete (s := Q))) hmeas]
  rfl

end Lumping

section Counts

variable (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
  (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
  (π : ∀ N, Fin (N + 1) → ℝ) (hπ₀ : ∀ N x, 0 ≤ π N x)
  (hπ : ∀ N, π N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = π N)

local notation "C" N => twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)

theorem tendsto_twoTypeCountChain_reverse_quietDuration {r : ℝ} (hr : 0 ≤ r)
    (hπsum : ∀ N, ∑ x, π N x = 1)
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hεlim : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ∫⁻ ω, DiscreteProcess.quietExcursionDuration {(0 : Fin (N + 1))} ω
      ∂(((C N).stationaryReverse (π N) (hπ₀ N) (hπ N)).pathLaw 0)) atTop (𝓝 0) := by
  have hout := tendsto_twoTypeCountChain_stationary_nonquiet w ρ ε hw hρ hε π hπ₀ hπ
    hr hπsum hρlim hεlim
  have hπlim : Tendsto (fun N => π N 0) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hout
  have hratio : Tendsto (fun N => (1 - π N 0) / π N 0) atTop (𝓝 (0 / 1)) :=
    (hout.div hπlim one_ne_zero).congr fun _ => rfl
  have hbound : Tendsto (fun N => ENNReal.ofReal ((1 - π N 0) / π N 0)) atTop (𝓝 0) := by
    simpa only [zero_div, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hratio
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Filter.Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hπlim.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with N hpos
  exact ((C N).stationaryReverse (π N) (hπ₀ N) (hπ N)).stationary_quietDuration_le
    (hπ₀ N) (hπsum N) ((C N).stationaryReverse_stationary (hπ₀ N) (hπ N)) 0 hpos

theorem tendsto_twoType_augmentation_quietDuration {r : ℝ} (hr : 0 ≤ r)
    (hπsum : ∀ N, ∑ x, π N x = 1)
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hεlim : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    {S : ℕ → Type*} [∀ N, Fintype (S N)] [∀ N, MeasurableSpace (S N)]
    [∀ N, DiscreteMeasurableSpace (S N)]
    (D : ∀ N, FinChain (S N)) (f : ∀ N, S N → Fin (N + 1))
    (hL : ∀ N, (D N).Lumps (f N) ((C N).stationaryReverse (π N) (hπ₀ N) (hπ N)))
    (x : ∀ N, S N) (hx : ∀ N, f N (x N) = 0) :
    Tendsto (fun N : ℕ => ∫⁻ ω, DiscreteProcess.quietExcursionDuration
      ((f N) ⁻¹' {(0 : Fin (N + 1))}) ω ∂((D N).pathLaw (x N))) atTop (𝓝 0) := by
  refine (tendsto_twoTypeCountChain_reverse_quietDuration w ρ ε hw hρ hε π hπ₀ hπ
    hr hπsum hρlim hεlim).congr fun N => ?_
  rw [(hL N).lintegral_quietExcursionDuration {(0 : Fin (N + 1))} (x N), hx N]

end Counts

end Rhone.MarkovChain
