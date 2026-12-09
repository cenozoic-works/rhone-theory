/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.PathConvergence.DiscretePathLimits
public import Rhone.MarkovChain.RateChain

/-! # Embedded jump kernels of discrete chains -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Topology MeasureTheory

namespace FinChain

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
def discreteGenerator (C : FinChain S) : RateChain S where
  Q x y := C.P x y - if x = y then 1 else 0
  off_diag_nonneg x y h := by simpa [h] using C.nonneg x y
  row_sum x := by simp [Finset.sum_sub_distrib, C.row_sum x, Finset.sum_ite_eq]

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem discreteGenerator_rate (C : FinChain S) (x : S) :
    C.discreteGenerator.rate x = 1 - C.P x x := by simp [discreteGenerator, RateChain.rate]

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem discreteGenerator_jumpChain_P (C : FinChain S) (x y : S) :
    C.discreteGenerator.jumpChain.P x y =
      if 1 - C.P x x = 0 then (if x = y then 1 else 0)
      else (if x = y then 0 else C.P x y / (1 - C.P x x)) := by
  rw [RateChain.jumpChain_P, RateChain.jumpMatrix, discreteGenerator_rate]
  by_cases h : x = y <;> simp [discreteGenerator, h]

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem discreteGenerator_exit_pathLaw_real [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (C : FinChain S) (x y : S) (k : ℕ) (hxy : x ≠ y) (he : 0 < 1 - C.P x x) :
    (C.pathLaw x).real {ω | (∀ i ≤ k, ω i = x) ∧ ω (k + 1) = y} =
      C.P x x ^ k * (1 - C.P x x) * C.discreteGenerator.jumpChain.P x y := by
  rw [C.pathLaw_real_stay_prefix_then, discreteGenerator_jumpChain_P]
  simp only [ite_eq_right he.ne', ite_eq_right hxy]
  field_simp

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem tendsto_discreteGenerator_jumpChain_P {ι : Type*} {l : Filter ι}
    {C : ι → FinChain S} {c : ι → ℝ} {R : RateChain S} {x : S}
    (hc : ∀ᶠ m in l, 0 < c m) (hx : 0 < R.rate x)
    (hExit : Tendsto (fun m => (1 - (C m).P x x) / c m) l (𝓝 (R.rate x)))
    (hOff : ∀ y ≠ x, Tendsto (fun m => (C m).P x y / c m) l (𝓝 (R.Q x y))) (y : S) :
    Tendsto (fun m => (C m).discreteGenerator.jumpChain.P x y) l (𝓝 (R.jumpChain.P x y)) := by
  have hpos := hExit.eventually_const_lt hx
  by_cases hxy : x = y
  · subst y
    have heq : (fun m => (C m).discreteGenerator.jumpChain.P x x) =ᶠ[l] fun _ => 0 := by
      filter_upwards [hc, hpos] with m hm he
      have hne := ((div_pos_iff_of_pos_right hm).mp he).ne'
      simp [discreteGenerator_jumpChain_P, hne]
    rw [RateChain.jumpChain_P, RateChain.jumpMatrix, ite_eq_right hx.ne', ite_eq_left rfl]
    exact tendsto_const_nhds.congr' heq.symm
  · rw [R.jumpChain_P_of_ne hx.ne' hxy]
    apply ((hOff y (Ne.symm hxy)).div hExit hx.ne').congr'
    filter_upwards [hc, hpos] with m hm he
    have hne := ((div_pos_iff_of_pos_right hm).mp he).ne'
    simp [discreteGenerator_jumpChain_P, hxy, hne, div_div_div_cancel_right₀ hm.ne']

end FinChain

end Rhone.MarkovChain
