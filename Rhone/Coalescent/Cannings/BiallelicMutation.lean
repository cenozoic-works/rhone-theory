/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Duality.CanningsFiniteMutationDuality
public import Rhone.MarkovChain.BiallelicReset

/-! # Biallelic mutation and parent-independent redraw in finite Cannings -/

@[expose] public section
noncomputable section

namespace Rhone.Coalescent.CanningsBiallelic

open Finset Matrix Rhone.MarkovChain
open Rhone.MarkovChain.BiallelicReset
open Rhone.Dynamics.MutationModels

variable {N : ℕ} {Ω : Type*} [Fintype Ω]

theorem transition_nonneg {u v : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ 1)
    (hv : 0 ≤ v) (hv₁ : v ≤ 1) :
    ∀ i j, 0 ≤ transition u v i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [transition] <;> linarith

theorem transition_row_sum (u v : ℝ) : ∀ i, ∑ j, transition u v i j = 1 := by
  intro i
  fin_cases i <;> simp [transition, Fin.sum_univ_two]

theorem canningsFiniteMutationChain_congr (M : CanningsModel N Ω)
    {U V : Matrix (Fin 2) (Fin 2) ℝ} (h : U = V)
    (hU : ∀ a b, 0 ≤ U a b) (sU : ∀ a, ∑ b, U a b = 1)
    (hV : ∀ a b, 0 ≤ V a b) (sV : ∀ a, ∑ b, V a b = 1) :
    canningsFiniteMutationChain M U hU sU = canningsFiniteMutationChain M V hV sV := by
  subst V
  rfl

theorem canningsFiniteMutationChain_constant_pair (M : CanningsModel N Ω)
    (U : Matrix (Fin 2) (Fin 2) ℝ) (hU : ∀ a b, 0 ≤ U a b) (sU : ∀ a, ∑ b, U a b = 1)
    (i j : Fin 2) :
    (canningsFiniteMutationChain M U hU sU).P (fun _ => i) (fun _ => j) = U i j ^ N := by
  rw [canningsFiniteMutationChain_P]
  have hcard : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [prod_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hcard, one_mul, ← sum_mul, M.sum_w]

theorem mutationMatrix_eq_of_chain (hN : 0 < N) (M : CanningsModel N Ω)
    {U V : Matrix (Fin 2) (Fin 2) ℝ} (hU : ∀ a b, 0 ≤ U a b) (sU : ∀ a, ∑ b, U a b = 1)
    (hV : ∀ a b, 0 ≤ V a b) (sV : ∀ a, ∑ b, V a b = 1)
    (h : canningsFiniteMutationChain M U hU sU = canningsFiniteMutationChain M V hV sV) : U = V := by
  ext i j
  have he := congrArg (fun C : FinChain (Fin N → Fin 2) => C.P (fun _ => i) (fun _ => j)) h
  rw [canningsFiniteMutationChain_constant_pair, canningsFiniteMutationChain_constant_pair] at he
  exact (pow_left_inj₀ (hU i j) (hV i j) hN.ne').mp he

def flipChain (M : CanningsModel N Ω) (u v : ℝ)
    (hu : 0 ≤ u) (hu₁ : u ≤ 1) (hv : 0 ≤ v) (hv₁ : v ≤ 1) : FinChain (Fin N → Fin 2) :=
  canningsFiniteMutationChain M (transition u v) (transition_nonneg hu hu₁ hv hv₁) (transition_row_sum u v)

def redrawChain (M : CanningsModel N Ω) (r : Set.Icc (0 : ℝ) 1)
    (π : Fin 2 → ℝ) (hπ : ∀ j, 0 ≤ π j) (sπ : ∑ j, π j = 1) : FinChain (Fin N → Fin 2) :=
  canningsFiniteMutationChain M (pimTransition r π)
    (pim_markov r π hπ sπ r.2.1 r.2.2).1 (pim_markov r π hπ sπ r.2.1 r.2.2).2

theorem flipChain_eq_redrawChain (M : CanningsModel N Ω) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u + v ≤ 1) :
    flipChain M u v hu (by linarith) hv (by linarith) =
      redrawChain M (⟨u + v, add_nonneg hu hv, h⟩ : Set.Icc (0 : ℝ) 1)
        (equilibrium u v) (equilibrium_probability u v hu hv).1
          (equilibrium_probability u v hu hv).2 := by
  unfold flipChain redrawChain
  exact canningsFiniteMutationChain_congr M (transition_eq_reset u v hu hv) _ _ _ _

theorem flipChain_has_redraw_iff (hN : 0 < N) (M : CanningsModel N Ω) (u v : ℝ)
    (hu : 0 ≤ u) (hu₁ : u ≤ 1) (hv : 0 ≤ v) (hv₁ : v ≤ 1) :
    (∃ (r : Set.Icc (0 : ℝ) 1) (π : Fin 2 → ℝ) (hπ : ∀ j, 0 ≤ π j) (sπ : ∑ j, π j = 1),
      flipChain M u v hu hu₁ hv hv₁ = redrawChain M r π hπ sπ) ↔ u + v ≤ 1 := by
  constructor
  · rintro ⟨r, π, hπ, sπ, h⟩
    apply (transition_has_redraw_iff u v hu hv).1
    refine ⟨r, π, hπ, sπ, ?_⟩
    exact mutationMatrix_eq_of_chain hN M _ _ _ _ h
  · intro h
    exact ⟨_, _, _, _, flipChain_eq_redrawChain M u v hu hv h⟩

theorem flipChain_pathLaw_eq_redrawChain [MeasurableSpace (Fin N → Fin 2)]
    [DiscreteMeasurableSpace (Fin N → Fin 2)] (M : CanningsModel N Ω) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u + v ≤ 1) (g : Fin N → Fin 2) :
    (flipChain M u v hu (by linarith) hv (by linarith)).pathLaw g =
      (redrawChain M (⟨u + v, add_nonneg hu hv, h⟩ : Set.Icc (0 : ℝ) 1)
        (equilibrium u v) (equilibrium_probability u v hu hv).1
          (equilibrium_probability u v hu hv).2).pathLaw g := by
  rw [flipChain_eq_redrawChain M u v hu hv h]

theorem flipRate_and_chain_parentIndependent (M : CanningsModel N Ω) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Rhone.MarkovChain.Biallelic.IsPIM (2 * (u + v)) (equilibrium u v)
      (Rhone.MarkovChain.Biallelic.rate2 u v) ∧
      ∀ h : u + v ≤ 1, flipChain M u v hu (by linarith) hv (by linarith) =
        redrawChain M (⟨u + v, add_nonneg hu hv, h⟩ : Set.Icc (0 : ℝ) 1)
          (equilibrium u v) (equilibrium_probability u v hu hv).1
            (equilibrium_probability u v hu hv).2 :=
  ⟨rate_is_reset u v hu hv, fun h => flipChain_eq_redrawChain M u v hu hv h⟩

end Rhone.Coalescent.CanningsBiallelic
