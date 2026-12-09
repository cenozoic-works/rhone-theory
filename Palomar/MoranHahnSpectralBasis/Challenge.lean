/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib

/-! # Hahn polynomial spectral eigenbasis for symmetric and parent-independent Moran chains -/

set_option maxSynthPendingDepth 3

@[expose] public section

elab "clear_aux_proof_cache" : command =>
  Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

elab "set_main_module " m:ident : command =>
  Lean.modifyEnv fun env => env.setMainModule m.getId

set_main_module Rhone.MarkovChain.MoranMutationStationary

namespace Rhone.MarkovChain
open scoped BigOperators

noncomputable def moranMutationUp (N : ℕ) (u : ℝ) (i : ℕ) : ℝ :=
  ((1 - u) * (i : ℝ) + u * ((N : ℝ) - i)) * ((N : ℝ) - i) / (N : ℝ) ^ 2

noncomputable def moranMutationDown (N : ℕ) (u : ℝ) (i : ℕ) : ℝ :=
  ((1 - u) * ((N : ℝ) - i) + u * (i : ℝ)) * (i : ℝ) / (N : ℝ) ^ 2

noncomputable def moranMutationRow (N : ℕ) (u : ℝ) (i j : Fin (N + 1)) : ℝ :=
  (if j = i then 1 - moranMutationUp N u i - moranMutationDown N u i else 0) +
  (if j.val = i.val + 1 then moranMutationUp N u i else 0) +
  (if i.val = j.val + 1 then moranMutationDown N u i else 0)

noncomputable def moranMutationWeight (N : ℕ) (u : ℝ) (i : ℕ) : ℝ :=
  ∏ k ∈ Finset.range i, moranMutationUp N u k / moranMutationDown N u (k + 1)

noncomputable def moranMutationLaw (N : ℕ) (u : ℝ) (i : Fin (N + 1)) : ℝ :=
  moranMutationWeight N u i / (∑ j : Fin (N + 1), moranMutationWeight N u j)

end Rhone.MarkovChain

clear_aux_proof_cache

set_main_module Rhone.MarkovChain.Moran.Hahn

namespace Rhone.MarkovChain

open Polynomial Finset
open scoped BigOperators

noncomputable def moranHahnEigenvalue (eta : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * ((k : ℝ)-1+2*eta)

noncomputable def moranHahnUpCoeff (N eta : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ)+1)*(N-k)*(eta+k)

noncomputable def moranHahnCoeff (N eta : ℝ) (n k : ℕ) : ℝ :=
  ∏ j ∈ range k, (moranHahnEigenvalue eta j - moranHahnEigenvalue eta n) /
    moranHahnUpCoeff N eta j

noncomputable def moranHahnPartial (N eta : ℝ) (n k : ℕ) : ℝ[X] :=
  ∑ j ∈ range (k+1), C (moranHahnCoeff N eta n j) * descPochhammer ℝ j

noncomputable def moranHahn (N eta : ℝ) (n : ℕ) : ℝ[X] :=
  moranHahnPartial N eta n n

noncomputable def moranHahnKernelEigenvalue (N : ℕ) (u : ℝ) (n : Fin (N+1)) : ℝ :=
  1 - ((1-2*u)/(N : ℝ)^2) *
    moranHahnEigenvalue (u*(N : ℝ)/(1-2*u)) n.val

noncomputable def moranHahnVector (N : ℕ) (u : ℝ) (n : Fin (N+1)) (i : Fin (N+1)) : ℝ :=
  (moranHahn N (u*(N : ℝ)/(1-2*u)) n.val).eval i.val

end Rhone.MarkovChain

clear_aux_proof_cache

set_main_module Rhone.MarkovChain.Moran.ParentIndependentHahn

namespace Rhone.MarkovChain

open Polynomial Finset
open scoped BigOperators

noncomputable def moranHahnPIMEigenvalue (α β : ℝ) (n : ℕ) : ℝ :=
  moranHahnEigenvalue ((α + β) / 2) n

noncomputable def moranHahnPIMCoeff (N α β : ℝ) (n k : ℕ) : ℝ :=
  ∏ j ∈ range k, (moranHahnPIMEigenvalue α β j - moranHahnPIMEigenvalue α β n) /
    moranHahnUpCoeff N α j

noncomputable def moranHahnPIMPartial (N α β : ℝ) (n k : ℕ) : ℝ[X] :=
  ∑ j ∈ range (k + 1), C (moranHahnPIMCoeff N α β n j) * descPochhammer ℝ j

noncomputable def moranHahnPIM (N α β : ℝ) (n : ℕ) : ℝ[X] :=
  moranHahnPIMPartial N α β n n

noncomputable def moranPIMUp (N : ℕ) (m a : ℝ) (i : ℕ) : ℝ :=
  ((1 - m) * i + m * a * N) * ((N : ℝ) - i) / (N : ℝ) ^ 2

noncomputable def moranPIMDown (N : ℕ) (m a : ℝ) (i : ℕ) : ℝ :=
  ((1 - m) * ((N : ℝ) - i) + m * (1 - a) * N) * i / (N : ℝ) ^ 2

noncomputable def moranPIMRow (N : ℕ) (m a : ℝ) (i j : Fin (N + 1)) : ℝ :=
  (if j = i then 1 - moranPIMUp N m a i - moranPIMDown N m a i else 0) +
  (if j.val = i.val + 1 then moranPIMUp N m a i else 0) +
  (if i.val = j.val + 1 then moranPIMDown N m a i else 0)

noncomputable def moranPIMParameter (N : ℕ) (m a : ℝ) : ℝ := (N : ℝ) * m * a / (1 - m)

noncomputable def moranPIMKernelEigenvalue (N : ℕ) (m a : ℝ) (n : Fin (N + 1)) : ℝ :=
  1 - ((1 - m) / (N : ℝ) ^ 2) *
    moranHahnPIMEigenvalue (moranPIMParameter N m a) (moranPIMParameter N m (1 - a)) n.val

noncomputable def moranPIMHahnVector (N : ℕ) (m a : ℝ) (n i : Fin (N + 1)) : ℝ :=
  (moranHahnPIM N (moranPIMParameter N m a) (moranPIMParameter N m (1 - a)) n.val).eval i.val

end Rhone.MarkovChain

clear_aux_proof_cache

set_main_module Palomar.MoranHahnSpectralBasis.Challenge

namespace Rhone.MarkovChain

open Polynomial Finset
open scoped BigOperators

section MoranHahnTheorems

theorem moranMutationRow_has_hahn_basis (N : ℕ) (u : ℝ)
    (hN : 0 < N) (hu : 0 < u) (hu2 : u < 1/2) :
    ∃ B : Module.Basis (Fin (N+1)) ℝ (Fin (N+1) → ℝ),
      ∀ n, B n = moranHahnVector N u n ∧
        Module.End.HasEigenvector (Matrix.mulVecLin (moranMutationRow N u))
          (moranHahnKernelEigenvalue N u n) (B n) := by
  sorry

theorem moranHahnVector_orthogonal (N : ℕ) (u : ℝ) (hN : 0 < N)
    (hu : 0 < u) (hu2 : u < 1/2) {n m : Fin (N+1)} (hnm : n ≠ m) :
    (∑ i : Fin (N+1), moranMutationLaw N u i *
      (moranHahnVector N u n i * moranHahnVector N u m i)) = 0 := by
  sorry

end MoranHahnTheorems

section MoranParentIndependentHahnTheorems

theorem moranHahnPIMCoeff_eq_product (N α β : ℝ) (n k : ℕ) :
    moranHahnPIMCoeff N α β n k =
      ∏ j ∈ range k,
        (((j : ℝ) - n) * ((n : ℝ) + α + β - 1 + j)) /
          (((j : ℝ) + 1) * (N - j) * (α + j)) := by
  sorry

theorem moranHahnPIM_natDegree (N α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (n : ℕ) (hn : (n : ℝ) ≤ N) :
    (moranHahnPIM N α β n).natDegree = n := by
  sorry

theorem moranHahnPIM_eq_symmetric (N η : ℝ) (n : ℕ) :
    moranHahnPIM N η η n = moranHahn N η n := by
  sorry

theorem moranPIMRow_eq_symmetric (N : ℕ) (m : ℝ) (i j : Fin (N + 1)) :
    moranPIMRow N m (1 / 2) i j = moranMutationRow N (m / 2) i j := by
  sorry

theorem moranPIMRow_markov {N : ℕ} {m a : ℝ} (hN : 0 < N) (hm₀ : 0 ≤ m)
    (hm₁ : m ≤ 1) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    (∀ i j, 0 ≤ moranPIMRow N m a i j) ∧ (∀ i, ∑ j, moranPIMRow N m a i j = 1) := by
  sorry

theorem moranPIMKernelEigenvalue_eq_urn (N : ℕ) (m a : ℝ) (hN : 0 < N) (hm : m < 1)
    (n : Fin (N + 1)) :
    let total := moranPIMParameter N m a + moranPIMParameter N m (1 - a)
    moranPIMKernelEigenvalue N m a n =
      1 - (n.val : ℝ) * (total + n.val - 1) / ((N : ℝ) * (N + total)) := by
  sorry

theorem moranPIMRow_hahn_eigen (N : ℕ) (m a : ℝ) (hN : 0 < N)
    (hm₀ : 0 < m) (hm₁ : m < 1) (ha₀ : 0 < a) (n i : Fin (N + 1)) :
    (∑ j, moranPIMRow N m a i j * moranPIMHahnVector N m a n j) =
      moranPIMKernelEigenvalue N m a n * moranPIMHahnVector N m a n i := by
  sorry

theorem moranPIMKernelEigenvalue_injective (N : ℕ) (m a : ℝ) (hN : 0 < N)
    (hm₀ : 0 < m) (hm₁ : m < 1) (ha₀ : 0 < a) (ha₁ : a < 1) :
    Function.Injective (moranPIMKernelEigenvalue N m a) := by
  sorry

theorem moranPIMRow_has_hahn_basis (N : ℕ) (m a : ℝ) (hN : 0 < N)
    (hm₀ : 0 < m) (hm₁ : m < 1) (ha₀ : 0 < a) (ha₁ : a < 1) :
    ∃ B : Module.Basis (Fin (N + 1)) ℝ (Fin (N + 1) → ℝ),
      ∀ n, B n = moranPIMHahnVector N m a n ∧
        Module.End.HasEigenvector (Matrix.mulVecLin (moranPIMRow N m a))
          (moranPIMKernelEigenvalue N m a n) (B n) := by
  sorry

theorem moranPIMRow_hasEigenvalue_iff (N : ℕ) (m a μ : ℝ) (hN : 0 < N)
    (hm₀ : 0 < m) (hm₁ : m < 1) (ha₀ : 0 < a) (ha₁ : a < 1) :
    Module.End.HasEigenvalue (Matrix.mulVecLin (moranPIMRow N m a)) μ ↔
      ∃ n, moranPIMKernelEigenvalue N m a n = μ := by
  sorry

end MoranParentIndependentHahnTheorems

end Rhone.MarkovChain
