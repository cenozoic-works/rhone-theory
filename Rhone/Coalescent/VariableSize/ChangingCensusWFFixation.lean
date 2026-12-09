/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.VariableSize.ChangingCensusCanningsFixation

/-! # Neutral Wright–Fisher fixation with a finite changing-census environment -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.ChangingCensusWFFixation

open Finset MeasureTheory
open ChangingCensusCanningsFixation (State frequency fixed lost boundary)

theorem binomial_row_sum (m : ℕ) (p : ℝ) :
    (∑ j : Fin (m + 1), binomRow m p j) = 1 := by
  rw [Fin.sum_univ_eq_sum_range]
  exact sum_binomRow m p

theorem binomial_row_mean_frequency {m : ℕ} (hm : 0 < m) (p : ℝ) :
    (∑ j : Fin (m + 1), binomRow m p j * IslandFixation.frequency j) = p := by
  unfold IslandFixation.frequency
  simp_rw [← mul_div_assoc]
  rw [← sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => binomRow m p j * (j : ℝ)), sum_binomRow_mul]
  exact mul_div_cancel_left₀ p (by positivity : (m : ℝ) ≠ 0)

section Environment

variable {Phase : Type*} [Fintype Phase] [DecidableEq Phase] {M : Phase → ℕ}
  (E : FinChain Phase)

/-- Choose the next environment, then sample its census at the current parental frequency. -/
def transition (x y : State M) : ℝ :=
  if x ∈ boundary M then if y = x then 1 else 0
  else E.P x.1 y.1 * binomRow (M y.1) (frequency x) y.2

theorem sum_transition_off (f : State M → ℝ) {x : State M} (hx : x ∉ boundary M) :
    (∑ y, transition E x y * f y) =
      ∑ b, E.P x.1 b *
        (∑ j : Fin (M b + 1), binomRow (M b) (frequency x) j * f ⟨b, j⟩) := by
  simp only [transition, ite_eq_right hx, Fintype.sum_sigma]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => mul_assoc _ _ _

def chain (hM : ∀ a, 0 < M a) : FinChain (State M) where
  P := transition E
  nonneg x y := by
    have hp := IslandFixation.frequency_mem (hM x.1) x.2
    unfold transition
    split_ifs <;> first
      | positivity
      | exact mul_nonneg (E.nonneg _ _) (binomRow_nonneg hp.1 hp.2 _)
  row_sum x := by
    by_cases hx : x ∈ boundary M
    · simp [transition, hx, eq_comm]
    · have h := sum_transition_off E (fun _ => 1) hx
      simpa only [mul_one, binomial_row_sum, E.row_sum] using h

theorem boundary_absorbing (hM : ∀ a, 0 < M a) :
    (chain E hM).IsAbsorbingSet (boundary M) := by
  intro x hx
  change transition E x x = 1
  simp [transition, hx]

theorem fixed_absorbing (hM : ∀ a, 0 < M a) :
    (chain E hM).IsAbsorbingSet (fixed M) :=
  fun _ hx => boundary_absorbing E hM _ (mem_union_left _ hx)

theorem lost_absorbing (hM : ∀ a, 0 < M a) :
    (chain E hM).IsAbsorbingSet (lost M) :=
  fun _ hx => boundary_absorbing E hM _ (mem_union_right _ hx)

omit [DecidableEq Phase] in
private theorem endpoints_disjoint (hM : ∀ a, 0 < M a) : Disjoint (fixed M) (lost M) := by
  rw [disjoint_left]
  intro x hx hy
  have hf := (mem_filter.mp hx).2
  have hl := (mem_filter.mp hy).2
  have e : 0 = M x.1 := by simpa using congrArg Fin.val (hl.symm.trans hf)
  exact (hM x.1).ne' e.symm

theorem frequency_harmonic (hM : ∀ a, 0 < M a) :
    (chain E hM).IsHarmonic frequency := by
  funext x
  by_cases hx : x ∈ boundary M
  · simpa only [FinChain.expectN_one] using (boundary_absorbing E hM x hx).expectN_apply 1 frequency
  · rw [FinChain.expect_apply]
    change (∑ y, transition E x y * frequency y) = frequency x
    rw [sum_transition_off E frequency hx]
    simp only [frequency, binomial_row_mean_frequency (hM _), ← sum_mul, E.row_sum, one_mul]

theorem frequency_martingale (hM : ∀ a, 0 < M a) (x : State M) :
    Martingale (fun t (ω : ℕ → State M) => frequency (ω t))
      (Filtration.piLE (X := fun _ : ℕ => State M)) ((chain E hM).pathLaw x) :=
  (frequency_harmonic E hM).martingale x

theorem positive_step_endpoints (hM : ∀ a, 0 < M a) {x : State M}
    (hx : x ∉ boundary M) {b : Phase} (hb : 0 < E.P x.1 b) :
    0 < (chain E hM).P x ⟨b, Fin.last (M b)⟩ ∧
      0 < (chain E hM).P x ⟨b, 0⟩ := by
  have hz : x.2 ≠ 0 := fun he => hx (mem_union_right _ (by simp [lost, he]))
  have hp0 : 0 < x.2.val := Nat.pos_of_ne_zero fun he => hz (Fin.ext (by simpa using he))
  have hpos : 0 < frequency x := div_pos (by exact_mod_cast hp0) (by exact_mod_cast hM x.1)
  have hlt : frequency x < 1 := by
    refine lt_of_le_of_ne (IslandFixation.frequency_mem (hM x.1) x.2).2 ?_
    intro he
    have hf := (IslandFixation.frequency_eq_one (hM x.1) x.2).1 he
    exact hx (mem_union_left _ (by simp [fixed, hf]))
  change 0 < transition E x ⟨b, Fin.last (M b)⟩ ∧ 0 < transition E x ⟨b, 0⟩
  simp only [transition, ite_eq_right hx, Fin.val_last, Fin.val_zero, binomRow,
    Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.sub_self, Nat.sub_zero, pow_zero, mul_one]
  exact ⟨mul_pos hb (pow_pos hpos _), mul_pos hb (pow_pos (sub_pos.mpr hlt) _)⟩

theorem one_step_endpoints (hM : ∀ a, 0 < M a) {x : State M} (hx : x ∉ boundary M) :
    (∃ y ∈ fixed M, 0 < (chain E hM).P x y) ∧
      (∃ y ∈ lost M, 0 < (chain E hM).P x y) := by
  have hb : ∃ b, 0 < E.P x.1 b := by
    by_contra! h
    have hh : ∑ b, E.P x.1 b ≤ 0 := sum_nonpos fun b _ => h b
    rw [E.row_sum] at hh
    norm_num at hh
  obtain ⟨b, hb⟩ := hb
  obtain ⟨hF, hL⟩ := positive_step_endpoints E hM hx hb
  exact ⟨⟨⟨b, Fin.last (M b)⟩, by simp [fixed], hF⟩, ⟨⟨b, 0⟩, by simp [lost], hL⟩⟩

theorem reaches_boundary (hM : ∀ a, 0 < M a) : (chain E hM).Reaches (boundary M) := by
  intro x
  by_cases hx : x ∈ boundary M
  · exact ⟨0, x, hx, by simp [FinChain.stepN_zero]⟩
  · obtain ⟨y, hy, hxy⟩ := (one_step_endpoints E hM hx).1
    exact ⟨1, y, mem_union_left _ hy, by simpa [FinChain.stepN_one] using hxy⟩

/-- Source: durrett2008, sec. 7.4, Thms. 7.3–7.5, pp. 262–263. -/
theorem fixation_spec (hM : ∀ a, 0 < M a) :
    FixationProbSpec (chain E hM) (fixed M) (lost M) :=
  finchain_fixation_prob (fixed_absorbing E hM) (lost_absorbing E hM) (endpoints_disjoint hM)
    (reaches_boundary E hM)

theorem ae_boundary_entrance (hM : ∀ a, 0 < M a) (x : State M) :
    ∀ᵐ ω ∂(chain E hM).pathLaw x, ∃ t, ω t ∈ boundary M :=
  FinChain.ae_exists_mem (boundary_absorbing E hM) (reaches_boundary E hM) x

/-- Source: durrett2008, sec. 7.4, Thms. 7.3–7.5, pp. 262–263. -/
theorem fixation_probability (hM : ∀ a, 0 < M a) (x : State M) :
    ((chain E hM).pathLaw x).real {ω | ∃ t, ω t ∈ fixed M} = frequency x := by
  refine FinChain.pathLaw_enter_eq_of_harmonicOff
    (fixed_absorbing E hM).isClosedSet (lost_absorbing E hM).isClosedSet (endpoints_disjoint hM)
    (reaches_boundary E hM) (fun y _ => congrFun (frequency_harmonic E hM) y) ?_ ?_ x
  · intro y hy
    exact (IslandFixation.frequency_eq_one (hM y.1) y.2).2 (mem_filter.mp hy).2
  · intro y hy
    have hl : y.2 = 0 := (mem_filter.mp hy).2
    simp [frequency, IslandFixation.frequency, hl]

def deterministicEnvironment (advance : Phase → Phase) : FinChain Phase where
  P a b := if b = advance a then 1 else 0
  nonneg a b := by split_ifs <;> norm_num
  row_sum a := by simp

end Environment

def periodicEnvironment (k : ℕ) : FinChain (Fin (k + 1)) :=
  deterministicEnvironment fun a => ⟨(a.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

def diploidCopies {Phase : Type*} (N : Phase → ℕ) (a : Phase) : ℕ := 2 * N a

theorem diploidCopies_pos {Phase : Type*} {N : Phase → ℕ} (hN : ∀ a, 0 < N a) :
    ∀ a, 0 < diploidCopies N a := fun a => Nat.mul_pos (by decide) (hN a)

/-- Source: durrett2008, sec. 7.4, Thms. 7.3–7.5, pp. 262–263. -/
theorem fixation_prob_wf_haploid_varying_n {k : ℕ} (N : Fin (k + 1) → ℕ)
    (hN : ∀ a, 0 < N a) :
    FixationProbSpec (chain (periodicEnvironment k) hN) (fixed N) (lost N) ∧
      ∀ x : State N, ((chain (periodicEnvironment k) hN).pathLaw x).real
        {ω | ∃ t, ω t ∈ fixed N} = (x.2 : ℝ) / (N x.1 : ℝ) :=
  ⟨fixation_spec _ hN, fixation_probability _ hN⟩

/-- Source: durrett2008, sec. 7.4, Thms. 7.3–7.5, pp. 262–263. -/
theorem fixation_prob_wf_diploid_varying_n {k : ℕ} (N : Fin (k + 1) → ℕ)
    (hN : ∀ a, 0 < N a) :
    let M := diploidCopies N
    let C := chain (periodicEnvironment k) (diploidCopies_pos hN)
    FixationProbSpec C (fixed M) (lost M) ∧
      ∀ x : State M, (C.pathLaw x).real {ω | ∃ t, ω t ∈ fixed M} =
        (x.2 : ℝ) / ((2 * N x.1 : ℕ) : ℝ) :=
  ⟨fixation_spec _ (diploidCopies_pos hN), fixation_probability _ (diploidCopies_pos hN)⟩

end Rhone.MarkovChain.ChangingCensusWFFixation
