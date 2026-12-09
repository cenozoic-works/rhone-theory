/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.FiniteArrivalEvaluation
public import Rhone.Probability.Skorokhod.HorizonRestriction
public import Rhone.Probability.Skorokhod.Evaluation

/-! # Endpoint jumps under compact J1 restriction -/

@[expose] public section

namespace Rhone.MarkovChain
open Filter Topology
open External.RandomTrees.Skorokhod

private noncomputable def oneJump {T : ℝ} (hT : 0 < T) (u : ℝ) : D T ℝ :=
  finiteArrivalPath hT (fun _ : Fin 1 => (u : WithTop ℝ)) ![0, 1]

private theorem oneJump_apply {T u : ℝ} (hT : 0 < T) (hu : 0 < u)
    (t : Set.Icc (0 : ℝ) T) : oneJump hT u t = if u ≤ (t : ℝ) then 1 else 0 := by
  let p : Fin 2 := if u ≤ (t : ℝ) then 1 else 0
  unfold oneJump
  have he := finiteArrivalPath_apply_of_latest hT (![0, 1] : Fin 2 → ℝ)
    (a := fun _ : Fin 1 => (u : WithTop ℝ)) (fun _ _ _ => le_rfl)
    (fun _ => WithTop.coe_lt_coe.mpr hu)
    (fun i j hij _ => (not_lt_of_ge (le_of_eq (Subsingleton.elim i j).symm) hij).elim) t p
    (fun i => by
      fin_cases i
      by_cases h : u ≤ (t : ℝ) <;> simp [p, h])
  rw [he]
  by_cases h : u ≤ (t : ℝ) <;> simp [p, h]

theorem exists_discontinuous_skorokhodHorizonRestrict :
    ∃ f : D 2 ℝ, ¬ ContinuousAt (skorokhodHorizonRestrict (by norm_num : (1 : ℝ) ≤ 2)) f := by
  let u (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) + 2)
  have hpos (n : ℕ) : 0 < u n := by unfold u; positivity
  have hu (n : ℕ) : 1 < u n := by
    unfold u
    exact lt_add_of_pos_right (1 : ℝ) (by positivity)
  have hulim : Tendsto u atTop (𝓝 1) := by
    have h0 := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)
    simpa [u, Nat.cast_add] using h0.const_add (1 : ℝ)
  let f := oneJump (T := 2) (by norm_num) 1
  let fs := fun n : ℕ => oneJump (T := 2) (by norm_num) (u n)
  refine ⟨f, ?_⟩
  intro hc
  have hfs : Tendsto fs atTop (𝓝 f) := by
    unfold f fs oneJump
    apply tendsto_finiteArrivalPath
    · exact fun _ _ _ => le_rfl
    · intro i; norm_num
    · exact fun i j hij _ => (not_lt_of_ge (le_of_eq (Subsingleton.elim i j).symm) hij).elim
    · intro i; norm_num
    · intro i; exact (WithTop.continuous_coe.tendsto _).comp hulim
    · exact tendsto_const_nhds
    · intro i _; exact tendsto_const_nhds
  let r := skorokhodHorizonRestrict (S := ℝ) (by norm_num : (1 : ℝ) ≤ 2)
  let t : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num, le_rfl⟩
  have hev : Continuous (fun p : D 1 ℝ => p t) := continuous_skorokhod_eval_top (by norm_num)
  have ht : Tendsto (fun n => r (fs n) t) atTop (𝓝 (r f t)) :=
    (hev.tendsto _).comp (hc.tendsto.comp hfs)
  have hzero (n : ℕ) : r (fs n) t = 0 := by
    unfold r fs
    rw [skorokhodHorizonRestrict_apply, oneJump_apply (by norm_num) (hpos n)]
    exact ite_eq_right (not_le.mpr (hu n))
  have hone : r f t = 1 := by
    unfold r f
    rw [skorokhodHorizonRestrict_apply, oneJump_apply (by norm_num) (by norm_num : (0 : ℝ) < 1)]
    norm_num [liftSkorokhodTime, t]
  simp_rw [hzero, hone] at ht
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds ht)

end Rhone.MarkovChain
