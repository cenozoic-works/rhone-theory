/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.GeometricHoldingLimit
public import Mathlib.Algebra.Ring.GeomSum

/-! # Scaling a first marked exit in a finite observation window -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Finset Topology

theorem tendsto_geometric_opportunity_mass {ι : Type*} {l : Filter ι}
    {c s p : ι → ℝ} {rate markRate T : ℝ}
    (hc : ∀ᶠ i in l, 0 < c i) (hc0 : Tendsto c l (𝓝 0))
    (hrate : 0 < rate) (hT : 0 ≤ T)
    (hq : Tendsto (fun i => (1 - s i) / c i) l (𝓝 rate))
    (hp : Tendsto (fun i => p i / c i) l (𝓝 markRate)) :
    Tendsto (fun i => ∑ j ∈ range ⌊T / c i⌋₊, s i ^ j * p i) l
      (𝓝 ((1 - Real.exp (-(rate * T))) * (markRate / rate))) := by
  have hsurv := tendsto_geometric_holding_survival hc hc0 hq hT
  have hs : Tendsto (fun i => s i ^ ⌊T / c i⌋₊) l (𝓝 (Real.exp (-(rate * T)))) := by
    refine hsurv.congr' ?_
    filter_upwards [hc] with i hi
    rw [mul_div_cancel₀ _ hi.ne', sub_sub_cancel]
  have hratio : Tendsto (fun i => p i / (1 - s i)) l (𝓝 (markRate / rate)) := by
    refine (hp.div hq hrate.ne').congr' ?_
    filter_upwards [hc] with i hi
    exact div_div_div_cancel_right₀ hi.ne' _ _
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hs).mul hratio
  refine h.congr' ?_
  filter_upwards [hq.eventually_const_lt hrate] with i hi
  have hne : 1 - s i ≠ 0 := by
    intro hz
    rw [hz, zero_div] at hi
    exact (lt_irrefl 0) hi
  rw [← geom_sum_mul_neg, mul_assoc, mul_div_cancel₀ _ hne, sum_mul]

end Rhone.MarkovChain
