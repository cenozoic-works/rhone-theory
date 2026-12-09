/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.Shape
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Factorial.BigOperators

/-! # Cannings factorial moment limit normalization -/

@[expose] public section

namespace Rhone.Coalescent.MohleSagitov

open Finset Filter Topology

theorem cast_descFactorial_div_pow_eq_prod {N k : ℕ} (hk : k ≤ N) (hN : 0 < N) :
    (N.descFactorial k : ℝ) / (N : ℝ) ^ k =
      ∏ i ∈ range k, (1 - (i : ℝ) / (N : ℝ)) := by
  have hne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hp : (N : ℝ) ^ k = ∏ _i ∈ range k, (N : ℝ) := by simp
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, hp, ← prod_div_distrib]
  apply prod_congr rfl
  intro i hi
  rw [Nat.cast_sub (by have hi' := mem_range.mp hi; omega)]
  field_simp

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4. -/
theorem tendsto_cast_descFactorial_div_pow (k : ℕ) :
    Tendsto (fun N : ℕ => (N.descFactorial k : ℝ) / (N : ℝ) ^ k) atTop (𝓝 1) := by
  have hp : Tendsto (fun N : ℕ => ∏ i ∈ range k, (1 - (i : ℝ) / (N : ℝ)))
      atTop (𝓝 (∏ _i ∈ range k, (1 : ℝ))) := by
    apply tendsto_finsetProd
    intro i _
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (i : ℝ)).const_sub 1
  simp only [prod_const_one] at hp
  apply hp.congr'
  filter_upwards [eventually_ge_atTop k, eventually_gt_atTop 0] with N hk hN
  exact (cast_descFactorial_div_pow_eq_prod hk hN).symm

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4. -/
theorem tendsto_factorialMoment_prefactor {r b : ℕ} (hrb : r ≤ b) :
    Tendsto (fun N : ℕ =>
      ((N.descFactorial r : ℝ) * (N : ℝ) ^ (b - r)) / (N.descFactorial b : ℝ))
      atTop (𝓝 1) := by
  have ht := (tendsto_cast_descFactorial_div_pow r).div
    (tendsto_cast_descFactorial_div_pow b) one_ne_zero
  simp only [div_self one_ne_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop b, eventually_gt_atTop 0] with N hb hN
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hd : (N.descFactorial b : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hb).ne'
  have hp : (N : ℝ) ^ b = (N : ℝ) ^ r * (N : ℝ) ^ (b - r) := by
    rw [← pow_add, Nat.add_sub_of_le hrb]
  dsimp only [Pi.div_apply]
  rw [hp]
  field_simp

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2, eq. (16), p. 4. -/
theorem tendsto_transition_div_of_normalizedFactorialMoment
    {r b : ℕ} (hrb : r ≤ b) (P E c : ℕ → ℝ) (L : ℝ)
    (hP : ∀ᶠ N in atTop,
      P N = (N.descFactorial r : ℝ) * E N / (N.descFactorial b : ℝ))
    (hE : Tendsto (fun N => E N / (c N * (N : ℝ) ^ (b - r))) atTop (𝓝 L)) :
    Tendsto (fun N => P N / c N) atTop (𝓝 L) := by
  have ht := (tendsto_factorialMoment_prefactor hrb).mul hE
  simp only [one_mul] at ht
  apply ht.congr'
  filter_upwards [hP, eventually_ge_atTop b, eventually_gt_atTop 0] with N hPN hb hN
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hd : (N.descFactorial b : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hb).ne'
  rw [hPN]
  by_cases hc : c N = 0
  · simp [hc]
  · field_simp

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2, eq. (16), p. 4. -/
theorem tendsto_transition_div_of_normalizedFactorialMoment_of_forall
    {r b : ℕ} (hrb : r ≤ b) (P E c : ℕ → ℝ) (L : ℝ)
    (hP : ∀ N, P N = (N.descFactorial r : ℝ) * E N / (N.descFactorial b : ℝ))
    (hE : Tendsto (fun N => E N / (c N * (N : ℝ) ^ (b - r))) atTop (𝓝 L)) :
    Tendsto (fun N => P N / c N) atTop (𝓝 L) := by
  exact tendsto_transition_div_of_normalizedFactorialMoment hrb P E c L
    (Eventually.of_forall hP) hE

end Rhone.Coalescent.MohleSagitov

namespace Rhone.MarkovChain.CanningsModel

open Finset Filter Topology Rhone.Coalescent.MohleSagitov

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2, eq. (16), p. 4. -/
theorem tendsto_ancestralMatrix_div_of_normalizedFactorialMoment
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    {α : Type*} [Fintype α] [DecidableEq α]
    {π σ : Finpartition (univ : Finset α)} (hπσ : π ≤ σ)
    (E c : ℕ → ℝ) (L : ℝ)
    (hreal : ∀ᶠ N in atTop, ∃ j : {C // C ∈ σ.parts} ↪ Fin N,
      E N = (M N).labelledFactorialMoment
        (parentMultiplicity (fun B => j (refinementBlockMap hπσ B))))
    (hE : Tendsto
      (fun N => E N / (c N * (N : ℝ) ^ (π.parts.card - σ.parts.card))) atTop (𝓝 L)) :
    Tendsto (fun N => (M N).ancestralMatrix α π σ / c N) atTop (𝓝 L) := by
  apply tendsto_transition_div_of_normalizedFactorialMoment
    (Finpartition.card_mono hπσ) (fun N => (M N).ancestralMatrix α π σ) E c L _ hE
  filter_upwards [hreal] with N hN
  obtain ⟨j, hj⟩ := hN
  rw [hj]
  exact (M N).ancestralMatrix_eq_normalizedFactorialMoment_of_refines hπσ j

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2, eq. (16), p. 4. -/
theorem tendsto_ancestralGenerator_offDiagonal_of_normalizedFactorialMoment
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    {α : Type*} [Fintype α] [DecidableEq α]
    {π σ : Finpartition (univ : Finset α)} (hπσ : π ≤ σ) (hne : π ≠ σ)
    (E c : ℕ → ℝ) (L : ℝ)
    (hreal : ∀ᶠ N in atTop, ∃ j : {C // C ∈ σ.parts} ↪ Fin N,
      E N = (M N).labelledFactorialMoment
        (parentMultiplicity (fun B => j (refinementBlockMap hπσ B))))
    (hE : Tendsto
      (fun N => E N / (c N * (N : ℝ) ^ (π.parts.card - σ.parts.card))) atTop (𝓝 L)) :
    Tendsto (fun N => ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N)
      atTop (𝓝 L) := by
  simpa only [ite_eq_right hne, sub_zero] using
    tendsto_ancestralMatrix_div_of_normalizedFactorialMoment M hπσ E c L hreal hE

/-- Source: mohle_sagitov1999_preprint, eq. (4), p. 2, eq. (16), p. 4. -/
theorem tendsto_ancestralGenerator_offDiagonal_nonneg_of_normalizedFactorialMoment
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (M : ∀ N, CanningsModel N (Ω N))
    {α : Type*} [Fintype α] [DecidableEq α]
    {π σ : Finpartition (univ : Finset α)} (hπσ : π ≤ σ) (hne : π ≠ σ)
    (E c : ℕ → ℝ) (L : ℝ) (hc : ∀ᶠ N in atTop, 0 < c N)
    (hreal : ∀ᶠ N in atTop, ∃ j : {C // C ∈ σ.parts} ↪ Fin N,
      E N = (M N).labelledFactorialMoment
        (parentMultiplicity (fun B => j (refinementBlockMap hπσ B))))
    (hE : Tendsto
      (fun N => E N / (c N * (N : ℝ) ^ (π.parts.card - σ.parts.card))) atTop (𝓝 L)) :
    Tendsto (fun N => ((M N).ancestralMatrix α π σ - if π = σ then 1 else 0) / c N)
      atTop (𝓝 L) ∧ 0 ≤ L := by
  refine ⟨tendsto_ancestralGenerator_offDiagonal_of_normalizedFactorialMoment
    M hπσ hne E c L hreal hE, ?_⟩
  apply ge_of_tendsto (tendsto_ancestralMatrix_div_of_normalizedFactorialMoment
    M hπσ E c L hreal hE)
  filter_upwards [hc] with N hN
  exact div_nonneg ((M N).ancestralMatrix_nonneg π σ) hN.le

end Rhone.MarkovChain.CanningsModel
