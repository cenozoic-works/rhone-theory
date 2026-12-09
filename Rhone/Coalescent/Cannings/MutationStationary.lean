/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Duality.CanningsFiniteMutationDuality
public import Rhone.MarkovChain.StationaryLaw
public import Rhone.MarkovChain.PerronFrobenius.PositiveMatrixEigenlaw
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The finite stationary frequency law of Cannings with recurrent mutation -/

@[expose] public section
noncomputable section

namespace Rhone.Coalescent

open Finset Matrix MeasureTheory Rhone.MarkovChain
open scoped ENNReal

variable {N : ℕ} {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]

theorem canningsFiniteMutationChain_P_ge_pow (M : CanningsModel N Ω) (U : Matrix A A ℝ)
    (hU : ∀ a b, 0 ≤ U a b) (h₁ : ∀ a, ∑ b, U a b = 1)
    (η : ℝ) (hη : 0 ≤ η) (hfloor : ∀ a b, η ≤ U a b) (g z : Fin N → A) :
    η ^ N ≤ (canningsFiniteMutationChain M U hU h₁).P g z := by
  rw [canningsFiniteMutationChain_P]
  have hc : 0 < (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin N)))
  have hperm (e : Ω) :
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * η ^ N ≤
        ∑ π : Equiv.Perm (Fin N), ∏ j, U (g (canningsShuffledParent M e π j)) (z j) := by
    rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
    apply sum_le_sum
    intro π _
    calc η ^ N = ∏ j : Fin N, η := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ => hη) (fun _ _ => hfloor _ _)
  calc η ^ N = ∑ ω, M.w ω * η ^ N := by rw [← sum_mul, M.sum_w, one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro e _
      apply mul_le_mul_of_nonneg_left _ (M.w_nonneg e)
      have h := mul_le_mul_of_nonneg_left (hperm e) (inv_nonneg.mpr hc.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h

theorem canningsFiniteMutationChain_P_pos [Nonempty A] (M : CanningsModel N Ω) (U : Matrix A A ℝ)
    (hU : ∀ a b, 0 < U a b) (h₁ : ∀ a, ∑ b, U a b = 1) (g z : Fin N → A) :
    0 < (canningsFiniteMutationChain M U (fun a b => (hU a b).le) h₁).P g z := by
  classical
  obtain ⟨e, _, he⟩ := exists_min_image univ (fun e : A × A => U e.1 e.2) univ_nonempty
  have hh := hU e.1 e.2
  exact (pow_pos hh _).trans_le
    (canningsFiniteMutationChain_P_ge_pow M U (fun a b => (hU a b).le) h₁ _ hh.le
      (fun a b => he (a,b) (mem_univ _)) g z)

theorem existsUnique_canningsFiniteMutation_stationary [Nonempty A]
    (M : CanningsModel N Ω) (U : Matrix A A ℝ) (hU : ∀ a b, 0 < U a b)
    (h₁ : ∀ a, ∑ b, U a b = 1) :
    let C := canningsFiniteMutationChain M U (fun a b => (hU a b).le) h₁
    ∃! π : (Fin N → A) → ℝ, (∀ g, 0 < π g) ∧ (∑ g, π g = 1) ∧ π ᵥ* C.P = π := by
  intro C
  have hP : ∀ g z, 0 < C.P g z := canningsFiniteMutationChain_P_pos M U hU h₁
  obtain ⟨π, hπ, hs, he⟩ := C.exists_stationary_probability
  have helper (p : (Fin N → A) → ℝ) (hn : ∀ g, 0 ≤ p g) (hsum : ∑ g, p g = 1)
      (heig : p ᵥ* C.P = p) : IsPositiveMatrixEigenlaw C.P 1 p := by
    apply isPositiveMatrixEigenlaw_of_nonneg hP hn hsum
    intro j
    simpa only [vecMul, dotProduct, one_mul] using congrFun heig j
  have hsπ := helper π hπ hs he
  refine ⟨π, ⟨hsπ.2.1, hs, he⟩, ?_⟩
  intro p hp
  exact (isPositiveMatrixEigenlaw_unique hP (helper p (fun g => (hp.1 g).le) hp.2.1 hp.2.2) hsπ).2

theorem canningsFiniteMutation_stationary_mass_ge (M : CanningsModel N Ω)
    (U : Matrix A A ℝ) (hU : ∀ a b, 0 ≤ U a b) (h₁ : ∀ a, ∑ b, U a b = 1)
    (η : ℝ) (hη : 0 ≤ η) (hfloor : ∀ a b, η ≤ U a b)
    (π : (Fin N → A) → ℝ) (hπ : ∀ g, 0 ≤ π g) (hs : ∑ g, π g = 1)
    (hstat : π ᵥ* (canningsFiniteMutationChain M U hU h₁).P = π) (z : Fin N → A) :
    η ^ N ≤ π z := by
  calc η ^ N = ∑ g, π g * η ^ N := by rw [← sum_mul, hs, one_mul]
    _ ≤ ∑ g, π g * (canningsFiniteMutationChain M U hU h₁).P g z :=
      sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
        (canningsFiniteMutationChain_P_ge_pow M U hU h₁ η hη hfloor g z) (hπ g)
    _ = π z := congrFun hstat z

def canningsBinaryFrequency (g : Fin N → Bool) : ℝ :=
  ((univ.filter fun j => g j = true).card : ℝ) / N

def canningsFiniteFrequencyLaw (π : (Fin N → Bool) → ℝ) : Measure ℝ :=
  Measure.sum (fun g => ENNReal.ofReal (π g) • Measure.dirac (canningsBinaryFrequency g))

theorem canningsFiniteFrequencyLaw_is_pushforward [MeasurableSpace (Fin N → Bool)]
    [DiscreteMeasurableSpace (Fin N → Bool)] (π : (Fin N → Bool) → ℝ) :
    (Measure.sum (fun g => ENNReal.ofReal (π g) • Measure.dirac g)).map canningsBinaryFrequency =
      canningsFiniteFrequencyLaw π := by
  have hF : Measurable (canningsBinaryFrequency (N := N)) := Measurable.of_discrete
  rw [Measure.map_sum hF.aemeasurable, canningsFiniteFrequencyLaw]
  simp only [Measure.map_smul _ hF.aemeasurable, Measure.map_dirac' hF]

theorem canningsFiniteFrequencyLaw_univ (π : (Fin N → Bool) → ℝ)
    (hπ : ∀ g, 0 ≤ π g) (h₁ : ∑ g, π g = 1) : canningsFiniteFrequencyLaw π Set.univ = 1 := by
  unfold canningsFiniteFrequencyLaw
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun g _ => hπ g), h₁, ENNReal.ofReal_one]

theorem canningsFiniteFrequencyLaw_atom (π : (Fin N → Bool) → ℝ) (g : Fin N → Bool)
    (hg : 0 < π g) : 0 < canningsFiniteFrequencyLaw π {canningsBinaryFrequency g} := by
  have hm := Measure.le_sum (fun h => ENNReal.ofReal (π h) • Measure.dirac (canningsBinaryFrequency h)) g
  have hle := hm {canningsBinaryFrequency g}
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton _),
    mul_one] at hle
  exact (ENNReal.ofReal_pos.mpr hg).trans_le hle

theorem canningsFiniteFrequencyLaw_endpoints (hN : 0 < N) (π : (Fin N → Bool) → ℝ)
    (hπ : ∀ g, 0 < π g) :
    0 < canningsFiniteFrequencyLaw π {0} ∧ 0 < canningsFiniteFrequencyLaw π {1} := by
  have h0 := canningsFiniteFrequencyLaw_atom π (fun _ => false) (hπ _)
  have h1 := canningsFiniteFrequencyLaw_atom π (fun _ => true) (hπ _)
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simpa [canningsBinaryFrequency, hn] using And.intro h0 h1

theorem canningsFiniteFrequencyLaw_not_absolutelyContinuous (hN : 0 < N)
    (π : (Fin N → Bool) → ℝ) (hπ : ∀ g, 0 < π g) :
    ¬ canningsFiniteFrequencyLaw π ≪ volume := by
  intro h
  have hnull : volume ({0} : Set ℝ) = 0 := measure_singleton _
  exact (canningsFiniteFrequencyLaw_endpoints hN π hπ).1.ne' (h hnull)

theorem existsUnique_canningsBinaryMutation_stationary_atoms (hN : 0 < N)
    (M : CanningsModel N Ω) (U : Matrix Bool Bool ℝ) (hU : ∀ a b, 0 < U a b)
    (h₁ : ∀ a, ∑ b, U a b = 1) :
    let C := canningsFiniteMutationChain M U (fun a b => (hU a b).le) h₁
    ∃! π : (Fin N → Bool) → ℝ, (∀ g, 0 < π g) ∧ (∑ g, π g = 1) ∧ π ᵥ* C.P = π ∧
      0 < canningsFiniteFrequencyLaw π {0} ∧ 0 < canningsFiniteFrequencyLaw π {1} ∧
      ¬ canningsFiniteFrequencyLaw π ≪ volume := by
  intro C
  obtain ⟨π, hπ, hu⟩ := existsUnique_canningsFiniteMutation_stationary M U hU h₁
  have he := canningsFiniteFrequencyLaw_endpoints hN π hπ.1
  exact ⟨π, ⟨hπ.1, hπ.2.1, hπ.2.2, he.1, he.2,
      canningsFiniteFrequencyLaw_not_absolutelyContinuous hN π hπ.1⟩,
    fun q hq => hu q ⟨hq.1, hq.2.1, hq.2.2.1⟩⟩

end Rhone.Coalescent
