/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MoranBlockDuality
public import Rhone.Coalescent.WrightFisherMomentDuality

/-! # A fourth-power counterexample to finite Moran block-counting duality -/

@[expose] public section

namespace Rhone.Coalescent

open MarkovChain

theorem moran_fourth_power_duality_counterexample :
    let P := moranChain 4 1 (by norm_num)
    let Q := moranBlockChain 4
    (∑ j, P.P 1 j * powerDual 4 j 4) = 29 / 2048 ∧
      (∑ m, Q.P 4 m * powerDual 4 1 m) = 13 / 1024 := by
  dsimp only
  constructor
  · change (∑ j : Fin 5, moran 4 1 1 j * powerDual 4 j 4) = _
    norm_num [Fin.sum_univ_succ, moran_apply, moranRow, moranUp, moranDown, powerDual]
  · norm_num [Fin.sum_univ_succ, moranBlockChain_apply, powerDual]

theorem moran_not_power_moment_duality :
    ¬ (moranChain 4 1 (by norm_num)).MomentDuality (moranBlockChain 4) (powerDual 4) := by
  intro h
  have hstep := congrFun (congrFun h.step 1) 4
  simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm (powerDual 4 1 _)] at hstep
  rw [moran_fourth_power_duality_counterexample.1,
    moran_fourth_power_duality_counterexample.2] at hstep
  norm_num at hstep

theorem moran_not_power_duality_for_all_increasing_clocks :
    let P := moranChain 4 1 (by norm_num)
    let Q := moranBlockChain 4
    ¬ (∀ R : ℕ → ℕ, StrictMono R → R 0 = 0 →
      ∀ (t : ℕ) (i n : Fin 5),
        P.expectN (R t) (fun j => powerDual 4 j n) i =
          Q.expectN (R t) (fun m => powerDual 4 i m) n) := by
  intro P Q h
  exact moran_not_power_moment_duality ⟨fun t i n => h id strictMono_id rfl t i n⟩

end Rhone.Coalescent
