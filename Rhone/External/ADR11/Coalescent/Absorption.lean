/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/Coalescent/Absorption.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.port_coalescent_absorption_absorb_deathPow_zero <-
    ADR11.absorb_deathPow_zero, Rhone.ADR11.port_coalescent_absorption_absorb_deathProb_zero <-
    ADR11.absorb_deathProb_zero, Rhone.ADR11.port_coalescent_absorption_absorb_tavareCoeff_one <-
    ADR11.absorb_tavareCoeff_one, Rhone.ADR11.port_coalescent_absorption_absorb_tendsto_exp <-
    ADR11.absorb_tendsto_exp, Rhone.ADR11.tendsto_deathProb <- ADR11.tendsto_deathProb,
    Rhone.ADR11.port_coalescent_absorption_absorb_tendsto <- ADR11.absorb_tendsto,
    Rhone.ADR11.tendsto_kingmanTransition <- ADR11.tendsto_kingmanTransition,
    Rhone.ADR11.kingmanAbsorption_apply <- ADR11.kingmanAbsorption_apply,
    Rhone.ADR11.kingmanAbsorption_nonneg <- ADR11.kingmanAbsorption_nonneg,
    Rhone.ADR11.kingmanAbsorption_sum <- ADR11.kingmanAbsorption_sum,
    Rhone.ADR11.kingmanAbsorption_first_step <- ADR11.kingmanAbsorption_first_step,
    Rhone.ADR11.kingmanTransition_mul_kingmanAbsorption <-
    ADR11.kingmanTransition_mul_kingmanAbsorption
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled;
    private theorem helpers exposed with source-module prefixes
-/
module

public import Rhone.External.ADR11.External.Tavare.Formula

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset Real Filter Topology

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- Source: vu_le2026_adr11, “ADR11/Coalescent/Absorption.lean:32 ADR11.absorb_deathPow_zero”. -/
theorem port_coalescent_absorption_absorb_deathPow_zero (m k : ℕ) (hk : 1 ≤ k) : deathPow m k 0 =
    0 := by
  induction m generalizing k with
  | zero => simp only [deathPow]; rw [ite_eq_right (by omega)]
  | succ m ih =>
    simp only [deathPow]
    rcases Nat.lt_or_ge k 2 with h | h
    · obtain rfl : k = 1 := by omega
      simp
    · rw [ih (k - 1) (by omega), ih k hk, sub_self, mul_zero]

/-- Source: vu_le2026_adr11, “ADR11/Coalescent/Absorption.lean:42 ADR11.absorb_deathProb_zero”. -/
theorem port_coalescent_absorption_absorb_deathProb_zero (k : ℕ) (hk : 1 ≤ k) (t : ℝ) : deathProb
    k 0 t = 0 := by
  simp [deathProb, port_coalescent_absorption_absorb_deathPow_zero _ _ hk]

/-- Source: vu_le2026_adr11, “ADR11/Coalescent/Absorption.lean:45 ADR11.absorb_tavareCoeff_one”. -/
theorem port_coalescent_absorption_absorb_tavareCoeff_one (k : ℕ) (hk : 1 ≤ k) : tavareCoeff k 1 1
    = 1 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  norm_num [tavareCoeff, div_self hk']

/-- Source: vu_le2026_adr11, “ADR11/Coalescent/Absorption.lean:50 ADR11.absorb_tendsto_exp”. -/
theorem port_coalescent_absorption_absorb_tendsto_exp (m : ℕ) (hm : 1 ≤ m) :
    Tendsto (fun t : ℝ => exp (-(((m.choose 2 : ℕ) : ℝ) * t))) atTop
      (𝓝 (if m = 1 then 1 else 0)) := by
  split_ifs with h
  · subst h
    simp
  · have hpos : (0 : ℝ) < ((m.choose 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    exact tendsto_exp_comp_nhds_zero.mpr
      (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hpos tendsto_id))

/-- Source: vu_le2026_adr11, “ADR11/Coalescent/Absorption.lean:61 ADR11.tendsto_deathProb”. -/
theorem tendsto_deathProb (k j : ℕ) (hk : 1 ≤ k) :
    Tendsto (deathProb k j) atTop (𝓝 (if j = 1 then 1 else 0)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h : deathProb k 0 = fun _ => 0 := funext fun t =>
    port_coalescent_absorption_absorb_deathProb_zero k hk t
    rw [h, ite_eq_right (by norm_num)]
    exact tendsto_const_nhds
  rcases lt_or_ge k j with hkj | hjk
  · have h : deathProb k j = fun _ => 0 := funext fun t => deathProb_eq_zero_of_lt hkj t
    rw [h, ite_eq_right (by omega)]
    exact tendsto_const_nhds
  have h := funext fun t => deathProb_eq_tavare k j hj hjk t
  rw [h]
  have hlim : (if j = 1 then (1 : ℝ) else 0) =
      ∑ m ∈ Icc j k, (if m = 1 then (1 : ℝ) else 0) * tavareCoeff k j m := by
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' (Icc j k) 1 (fun m => tavareCoeff k j m)]
    split_ifs with h1 h2 h2
    · subst h1; exact (port_coalescent_absorption_absorb_tavareCoeff_one k hk).symm
    · exact absurd (Finset.mem_Icc.2 ⟨by omega, by omega⟩) h2
    · exact absurd (Finset.mem_Icc.1 h2).1 (by omega)
    · rfl
  rw [hlim]
  refine tendsto_finsetSum _ fun m hm => ?_
  have hm1 : 1 ≤ m := by
    have := (Finset.mem_Icc.1 hm).1
    omega
  exact (port_coalescent_absorption_absorb_tendsto_exp m hm1).mul_const _

/-- Source: vu_le2026_adr11, “ADR11/Coalescent/Absorption.lean:87 ADR11.absorb_tendsto”. -/
theorem port_coalescent_absorption_absorb_tendsto {F : Finset (Finset L)} (hF : IsForest F)
    (G : Finset (Finset L)) :
    Tendsto (fun t => kingmanTransition t F G) atTop
      (𝓝 (if #(roots F) = 0 then (if G = F then 1 else 0)
        else if #(roots G) = 1 then (jumpMatrix ^ (#(roots F) - 1)) F G else 0)) := by
  rcases Nat.eq_zero_or_pos (#(roots F)) with h0 | hpos
  · rw [ite_eq_left h0]
    have h : (fun t => kingmanTransition t F G) = fun _ => if G = F then 1 else 0 :=
      funext fun t => kingmanTransition_of_card_roots_le_one hF (by omega) t G
    rw [h]
    exact tendsto_const_nhds
  · rw [ite_eq_right (by omega)]
    have h : (fun t => kingmanTransition t F G) = fun t =>
        deathProb (#(roots F)) (#(roots G)) t * (jumpMatrix ^ (#(roots F) - #(roots G))) F G :=
      funext fun t => kingmanTransition_apply hF t G
    rw [h]
    have hl := (tendsto_deathProb (#(roots F)) (#(roots G)) hpos).mul_const
      ((jumpMatrix ^ (#(roots F) - #(roots G))) F G)
    split_ifs at hl ⊢ with hG
    · rw [hG] at hl ⊢
      simpa using hl
    · simpa using hl

/-- Source: vu_le2026_adr11, “ADR11/Coalescent/Absorption.lean:110 ADR11.tendsto_kingmanTransition”.
-/
theorem tendsto_kingmanTransition {F : Finset (Finset L)} (hF : IsForest F)
    (G : Finset (Finset L)) :
    Tendsto (fun t => kingmanTransition t F G) atTop (𝓝 (kingmanAbsorption F G)) := by
  have h := port_coalescent_absorption_absorb_tendsto hF G
  have e : kingmanAbsorption F G = _ := h.limUnder_eq
  rw [e]
  exact h

/-- Source: vu_le2026_adr11, “ADR11/Coalescent/Absorption.lean:118 ADR11.kingmanAbsorption_apply”.
-/
theorem kingmanAbsorption_apply {F : Finset (Finset L)} (hF : IsForest F)
    (G : Finset (Finset L)) :
    kingmanAbsorption F G =
      if #(roots F) = 0 then (if G = F then 1 else 0)
      else if #(roots G) = 1 then (jumpMatrix ^ (#(roots F) - 1)) F G else 0 :=
  (port_coalescent_absorption_absorb_tendsto hF G).limUnder_eq

/-- Source: vu_le2026_adr11, “ADR11/Coalescent/Absorption.lean:125 ADR11.kingmanAbsorption_nonneg”.
-/
theorem kingmanAbsorption_nonneg {F : Finset (Finset L)} (hF : IsForest F)
    (G : Finset (Finset L)) : 0 ≤ kingmanAbsorption F G := by
  rw [kingmanAbsorption_apply hF]
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact jumpMatrix_pow_nonneg _ _ _
  · exact le_rfl

/-- Source: vu_le2026_adr11, “ADR11/Coalescent/Absorption.lean:134 ADR11.kingmanAbsorption_sum”. -/
theorem kingmanAbsorption_sum {F : Finset (Finset L)} (hF : IsForest F) :
    ∑ G, kingmanAbsorption F G = 1 := by
  have h1 : Tendsto (fun t => ∑ G, kingmanTransition t F G) atTop
      (𝓝 (∑ G, kingmanAbsorption F G)) :=
    tendsto_finsetSum _ fun G _ => tendsto_kingmanTransition hF G
  have h2 : (fun t => ∑ G, kingmanTransition t F G) = fun _ => 1 :=
    funext fun t => kingmanTransition_sum hF t
  rw [h2] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

/--
Source: vu_le2026_adr11, “ADR11/Coalescent/Absorption.lean:145 ADR11.kingmanAbsorption_first_step”.
-/
theorem kingmanAbsorption_first_step {F : Finset (Finset L)} (hF : IsForest F)
    (hk : 2 ≤ #(roots F)) (G : Finset (Finset L)) :
    kingmanAbsorption F G =
      (((#(roots F)).choose 2 : ℕ) : ℝ)⁻¹ * ∑ F' ∈ merges F, kingmanAbsorption F' G := by
  rw [kingmanAbsorption_apply hF, ite_eq_right (by omega)]
  have hm : ∀ F' ∈ merges F, kingmanAbsorption F' G =
      if #(roots G) = 1 then (jumpMatrix ^ (#(roots F) - 2)) F' G else 0 := by
    intro F' hF'
    obtain ⟨hF'f, hcard, -⟩ := hF.of_mem_merges hF'
    rw [kingmanAbsorption_apply hF'f, ite_eq_right (by omega),
      show #(roots F') - 1 = #(roots F) - 2 by omega]
  rw [Finset.sum_congr rfl hm]
  split_ifs with hG
  · rw [show #(roots F) - 1 = (#(roots F) - 2) + 1 by omega, jumpMatrix_pow_succ_apply hk]
  · simp

/-- Source: vu_le2026_adr11, “ADR11/Coalescent/Absorption.lean:161
ADR11.kingmanTransition_mul_kingmanAbsorption”. -/
theorem kingmanTransition_mul_kingmanAbsorption {F : Finset (Finset L)} (hF : IsForest F)
    (t : ℝ) (G : Finset (Finset L)) :
    ∑ F', kingmanTransition t F F' * kingmanAbsorption F' G = kingmanAbsorption F G := by
  have hlim : Tendsto (fun s => kingmanTransition (t + s) F G) atTop
      (𝓝 (kingmanAbsorption F G)) :=
    (tendsto_kingmanTransition hF G).comp (tendsto_atTop_add_const_left atTop t tendsto_id)
  have heq : (fun s => kingmanTransition (t + s) F G) =
      fun s => ∑ F', kingmanTransition t F F' * kingmanTransition s F' G := by
    funext s
    rw [kingmanTransition_add, Matrix.mul_apply]
  rw [heq] at hlim
  have hlim2 : Tendsto (fun s => ∑ F', kingmanTransition t F F' * kingmanTransition s F' G)
      atTop (𝓝 (∑ F', kingmanTransition t F F' * kingmanAbsorption F' G)) := by
    refine tendsto_finsetSum _ fun F' _ => ?_
    by_cases h : kingmanTransition t F F' = 0
    · simp only [h, zero_mul]
      exact tendsto_const_nhds
    · have hF' : IsForest F' := by
        rw [kingmanTransition_apply hF] at h
        exact (jumpMatrix_pow_support hF (right_ne_zero_of_mul h)).1
      exact (tendsto_kingmanTransition hF' G).const_mul _
  exact tendsto_nhds_unique hlim2 hlim

end Rhone.ADR11
