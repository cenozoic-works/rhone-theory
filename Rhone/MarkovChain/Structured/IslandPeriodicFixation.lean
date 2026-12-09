/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Structured.IslandFixation

/-! # The phase chain of a periodic Wright–Fisher island census -/

@[expose] public section

namespace Rhone.MarkovChain.IslandPeriodicFixation

open Finset MeasureTheory IslandFixation StructuredHeterozygosity
open scoped ENNReal Matrix

variable {k : ℕ}

abbrev PhaseState (n : Fin k → ℕ) := Σ i, State (n i)

instance (n : Fin k → ℕ) : DiscreteMeasurableSpace (PhaseState n) where
  forall_measurableSet s := by
    change @MeasurableSet (PhaseState n)
      (⨅ i, (inferInstance : MeasurableSpace (State (n i))).map (Sigma.mk i)) s
    exact MeasurableSpace.measurableSet_iInf.2 (fun i =>
      show MeasurableSet (Sigma.mk i ⁻¹' s) from MeasurableSet.of_discrete)

noncomputable def transition (n : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) (m : ℝ)
    (x y : PhaseState n) : ℝ :=
  if y.1 = σ x.1 then
    row (n y.1) (afterMigration m (frequency x.2.1) (frequency x.2.2))
      (afterMigration m (frequency x.2.2) (frequency x.2.1)) y.2.1 y.2.2
  else 0

theorem sum_transition (n : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) (m : ℝ)
    (f : PhaseState n → ℝ) (x : PhaseState n) :
    (∑ y, transition n σ m x y * f y) =
      ∑ y : State (n (σ x.1)),
        row (n (σ x.1)) (afterMigration m (frequency x.2.1) (frequency x.2.2))
          (afterMigration m (frequency x.2.2) (frequency x.2.1)) y.1 y.2 * f ⟨σ x.1, y⟩ := by
  rw [Fintype.sum_sigma]
  have hinner (i : Fin k) :
      (∑ y : State (n i), transition n σ m x ⟨i,y⟩ * f ⟨i,y⟩) =
        if i = σ x.1 then ∑ y : State (n i),
          row (n i) (afterMigration m (frequency x.2.1) (frequency x.2.2))
            (afterMigration m (frequency x.2.2) (frequency x.2.1)) y.1 y.2 * f ⟨i,y⟩
        else 0 := by
    by_cases h : i = σ x.1 <;> simp [transition, h]
  simp_rw [hinner]
  simp

noncomputable def periodicChain (n : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (σ : Equiv.Perm (Fin k)) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    FinChain (PhaseState n) where
  P := transition n σ m
  nonneg x y := by
    unfold transition
    split_ifs
    · have hp := migration_mem hm0 hm1 (frequency_mem (hn _) x.2.1) (frequency_mem (hn _) x.2.2)
      have hq := migration_mem hm0 hm1 (frequency_mem (hn _) x.2.2) (frequency_mem (hn _) x.2.1)
      exact row_nonnegative hp.1 hp.2 hq.1 hq.2 _ _
    · exact le_rfl
  row_sum x := by
    have h := sum_transition n σ m (fun _ => 1) x
    simp only [mul_one] at h
    rw [h, Fintype.sum_prod_type]
    let p := afterMigration m (frequency x.2.1) (frequency x.2.2)
    let q := afterMigration m (frequency x.2.2) (frequency x.2.1)
    let D := n (σ x.1)
    change (∑ i : Fin (D + 1), ∑ j : Fin (D + 1), row D p q i j) = 1
    simp only [Fin.sum_univ_eq_sum_range]
    rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (D + 1), row D p q i j)]
    exact row_normalized D p q

def fixedStates (n : Fin k → ℕ) : Finset (PhaseState n) :=
  univ.filter fun x => x.2 = fixation (n x.1)

def lostStates (n : Fin k → ℕ) : Finset (PhaseState n) :=
  univ.filter fun x => x.2 = loss (n x.1)

theorem phase_fixed_mem {n : Fin k → ℕ} {x : PhaseState n} :
    x ∈ fixedStates n ↔ x.2 = fixation (n x.1) := by
  simp [fixedStates]

theorem phase_lost_mem {n : Fin k → ℕ} {x : PhaseState n} :
    x ∈ lostStates n ↔ x.2 = loss (n x.1) := by
  simp [lostStates]

theorem phases_disjoint (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) :
    Disjoint (fixedStates n) (lostStates n) := by
  rw [Finset.disjoint_left]
  intro x hf hl
  have h := (phase_fixed_mem.mp hf).symm.trans (phase_lost_mem.mp hl)
  have hv := congrArg (fun y : State (n x.1) => y.1.val) h
  exact (hn x.1).ne' (by simpa [fixation, loss] using hv)

private theorem binom_zero_of_count_ne {n j : ℕ} (hj : j ≠ 0) :
    binomRow n 0 j = 0 := by
  simp [binomRow, zero_pow hj]

private theorem binom_one_of_count_lt {n j : ℕ} (hj : j < n) :
    binomRow n 1 j = 0 := by
  simp [binomRow, zero_pow (Nat.sub_ne_zero_of_lt hj)]

theorem phase_fixation_closed (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) (σ : Equiv.Perm (Fin k))
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    (periodicChain n hn σ m hm0 hm1).IsClosedSet (fixedStates n) := by
  intro x hx y hy
  change transition n σ m x y = 0
  have hX := phase_fixed_mem.mp hx
  have hf := (frequency_eq_one (hn x.1) (Fin.last (n x.1))).2 rfl
  have hM : afterMigration m 1 1 = 1 := by unfold afterMigration; ring
  unfold transition
  split_ifs with h
  · simp only [hX, fixation, hf, hM, row]
    have hy' : y.2.1 ≠ Fin.last (n y.1) ∨ y.2.2 ≠ Fin.last (n y.1) := by
      by_contra! h
      exact hy (phase_fixed_mem.mpr (Prod.ext h.1 h.2))
    have ht (i : Fin (n y.1 + 1)) (hi : i ≠ Fin.last (n y.1)) : i.val < n y.1 :=
      lt_of_le_of_ne i.is_le (fun h => hi (Fin.ext h))
    rcases hy' with h₁ | h₂
    · rw [binom_one_of_count_lt (ht _ h₁), zero_mul]
    · rw [binom_one_of_count_lt (ht _ h₂), mul_zero]
  · rfl

theorem phase_loss_closed (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) (σ : Equiv.Perm (Fin k))
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    (periodicChain n hn σ m hm0 hm1).IsClosedSet (lostStates n) := by
  intro x hx y hy
  change transition n σ m x y = 0
  have hX := phase_lost_mem.mp hx
  unfold transition
  split_ifs with h
  · simp only [hX, loss, frequency, Fin.val_zero, Nat.cast_zero, zero_div,
      afterMigration, mul_zero, add_zero, row]
    have hy' : y.2.1 ≠ 0 ∨ y.2.2 ≠ 0 := by
      by_contra! h
      exact hy (phase_lost_mem.mpr (Prod.ext h.1 h.2))
    have ht (i : Fin (n y.1 + 1)) (hi : i ≠ 0) : i.val ≠ 0 :=
      fun h => hi (Fin.ext h)
    rcases hy' with h₁ | h₂
    · rw [binom_zero_of_count_ne (ht _ h₁), zero_mul]
    · rw [binom_zero_of_count_ne (ht _ h₂), mul_zero]
  · rfl

theorem phase_boundary_reached (n : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (σ : Equiv.Perm (Fin k)) (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1) :
    (periodicChain n hn σ m hm0.le hm1.le).Reaches (fixedStates n ∪ lostStates n) := by
  intro x
  by_cases hx : x ∈ fixedStates n
  · refine ⟨0, x, mem_union_left _ hx, ?_⟩
    simp [FinChain.stepN_zero]
  let p := frequency x.2.1
  let q := frequency x.2.2
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := frequency_mem (hn _) _
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := frequency_mem (hn _) _
  have h : p < 1 ∨ q < 1 := by
    by_contra! he
    apply hx
    exact phase_fixed_mem.mpr (Prod.ext
      ((frequency_eq_one (hn _) _).1 (le_antisymm hp.2 he.1))
      ((frequency_eq_one (hn _) _).1 (le_antisymm hq.2 he.2)))
  let y : PhaseState n := ⟨σ x.1, loss _⟩
  refine ⟨1, y, mem_union_right _ (phase_lost_mem.mpr rfl), ?_⟩
  rw [FinChain.stepN_one]
  change 0 < transition n σ m x y
  simp only [transition, y, ite_true, loss, row, binomRow, Fin.val_zero,
    Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero]
  exact mul_pos (pow_pos (sub_pos.mpr (migrate_lt_one hm0 hm1 hp.2 hq.2 h)) _)
    (pow_pos (sub_pos.mpr (migrate_lt_one hm0 hm1 hq.2 hp.2 h.symm)) _)

noncomputable def phasePooled {n : Fin k → ℕ} (x : PhaseState n) : ℝ := pooledFrequency x.2

theorem phasePooled_harmonic (n : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (σ : Equiv.Perm (Fin k)) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    (periodicChain n hn σ m hm0 hm1).IsHarmonic phasePooled := by
  funext x
  rw [FinChain.expect_apply]
  change (∑ y, transition n σ m x y * phasePooled y) = phasePooled x
  rw [sum_transition]
  simp only [phasePooled, row_expected_pooled (hn (σ x.1))]
  unfold pooledFrequency pooled afterMigration
  ring

theorem phasePooled_fixed {n : Fin k → ℕ} (hn : ∀ i, 0 < n i) {x : PhaseState n}
    (hx : x ∈ fixedStates n) :
    phasePooled x = 1 := by
  have h := (frequency_eq_one (hn x.1) (Fin.last (n x.1))).2 rfl
  simp only [phasePooled, phase_fixed_mem.mp hx, fixation, pooledFrequency, pooled, h]
  norm_num

theorem phasePooled_lost {n : Fin k → ℕ} {x : PhaseState n} (hx : x ∈ lostStates n) :
    phasePooled x = 0 := by
  simp [phasePooled, phase_lost_mem.mp hx, loss, pooledFrequency, pooled, frequency]

theorem periodic_fixation_eq_pooled (n : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (σ : Equiv.Perm (Fin k)) (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1) (x : PhaseState n) :
    ((periodicChain n hn σ m hm0.le hm1.le).pathLaw x).real {ω | ∃ t, ω t ∈ fixedStates n} =
      phasePooled x := by
  have hf := phase_fixation_closed n hn σ m hm0.le hm1.le
  have hl := phase_loss_closed n hn σ m hm0.le hm1.le
  have hH := phasePooled_harmonic n hn σ m hm0.le hm1.le
  exact FinChain.pathLaw_enter_eq_of_harmonicOff hf hl (phases_disjoint n hn)
    (phase_boundary_reached n hn σ m hm0 hm1) (fun y _ => congrFun hH y)
    (fun _ => phasePooled_fixed hn) (fun _ => phasePooled_lost) x

theorem periodic_fixation_unique (n : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (σ : Equiv.Perm (Fin k)) (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1) :
    let C := periodicChain n hn σ m hm0.le hm1.le
    ∃! h : PhaseState n → ℝ,
      (∀ x ∈ fixedStates n, h x = 1) ∧ (∀ x ∈ lostStates n, h x = 0) ∧
        (∀ x ∉ fixedStates n ∪ lostStates n, C.expect h x = h x) := by
  have hf := phase_fixation_closed n hn σ m hm0.le hm1.le
  have hl := phase_loss_closed n hn σ m hm0.le hm1.le
  have hR := phase_boundary_reached n hn σ m hm0 hm1
  have hH := phasePooled_harmonic n hn σ m hm0.le hm1.le
  refine ⟨phasePooled, ⟨fun _ => phasePooled_fixed hn, fun _ => phasePooled_lost,
    fun x _ => congrFun hH x⟩, ?_⟩
  rintro h ⟨hF, hL, hstep⟩
  apply (hf.union hl).eq_of_harmonicOff hR hstep (fun x _ => congrFun hH x)
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · rw [hF _ hx, phasePooled_fixed hn hx]
  · rw [hL _ hx, phasePooled_lost hx]

theorem periodic_mean_absorption_eq_path (n : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (σ : Equiv.Perm (Fin k)) (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1) (x : PhaseState n) :
    let C := periodicChain n hn σ m hm0.le hm1.le
    let B := fixedStates n ∪ lostStates n
    (∫ ω, (hitTime B ω : ℝ≥0∞).toReal ∂C.pathLaw x) = C.absorbTime B x := by
  let C := periodicChain n hn σ m hm0.le hm1.le
  let B := fixedStates n ∪ lostStates n
  have hB : C.IsClosedSet B :=
    (phase_fixation_closed n hn σ m hm0.le hm1.le).union (phase_loss_closed n hn σ m hm0.le hm1.le)
  have hR := phase_boundary_reached n hn σ m hm0 hm1
  have hp : Measurable (pathCost B (fun _ => 1)) := by
    unfold pathCost
    refine Measurable.tsum fun j => ?_
    exact (Measurable.of_discrete (f := fun y => if y ∈ B then (0 : ℝ≥0∞) else ENNReal.ofReal 1)).comp
      (measurable_pi_apply j)
  have hae : (fun ω : ℕ → PhaseState n => pathCost B (fun _ => 1) ω) =ᵐ[C.pathLaw x]
      fun ω => (hitTime B ω : ℝ≥0∞) := by
    filter_upwards [hB.ae_stays_mem x] with ω hω
    exact pathCost_one_eq_hitTime hω
  have hm : AEMeasurable (fun ω => (hitTime B ω : ℝ≥0∞)) (C.pathLaw x) :=
    hp.aemeasurable.congr hae
  have hfin : ∀ᵐ ω ∂C.pathLaw x, (hitTime B ω : ℝ≥0∞) < ⊤ := by
    filter_upwards [hB.ae_hitTime_ne_top hR x] with ω hω
    exact lt_top_iff_ne_top.2 (by simpa using hω)
  change (∫ ω, (hitTime B ω : ℝ≥0∞).toReal ∂C.pathLaw x) = C.absorbTime B x
  rw [integral_toReal hm hfin, hB.lintegral_hitTime hR x, ENNReal.toReal_ofReal (absorbTime_nonneg C _ x)]

theorem periodic_mean_absorption_unique (n : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (σ : Equiv.Perm (Fin k)) (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1) :
    let C := periodicChain n hn σ m hm0.le hm1.le
    let B := fixedStates n ∪ lostStates n
    ∃! t : PhaseState n → ℝ, (∀ x ∈ B, t x = 0) ∧
      (∀ x ∉ B, t x = 1 + ∑ y, C.P x y * t y) ∧
      ∀ x, t x = ∫ ω, (hitTime B ω : ℝ≥0∞).toReal ∂C.pathLaw x := by
  let C := periodicChain n hn σ m hm0.le hm1.le
  let B := fixedStates n ∪ lostStates n
  have hB : C.IsClosedSet B :=
    (phase_fixation_closed n hn σ m hm0.le hm1.le).union (phase_loss_closed n hn σ m hm0.le hm1.le)
  have hR := phase_boundary_reached n hn σ m hm0 hm1
  refine ⟨C.absorbTime B, ⟨fun _ hx => hB.absorbTime_of_mem hx,
    fun _ hx => hB.absorbTime_step hR hx,
    fun x => (periodic_mean_absorption_eq_path n hn σ m hm0 hm1 x).symm⟩, ?_⟩
  exact fun _ ht => hB.eq_absorbTime_of_step hR ht.1 ht.2.1

def exampleSizes : Fin 2 → ℕ := ![1, 2]

def examplePhase : Equiv.Perm (Fin 2) := Equiv.swap 0 1

theorem exampleSizes_positive (i : Fin 2) : 0 < exampleSizes i := by
  fin_cases i <;> decide

def exampleStart : PhaseState exampleSizes := ⟨0, (0, 1)⟩

def exampleNext : PhaseState exampleSizes := ⟨1, (2, 0)⟩

theorem varying_census_transition_eq :
    transition exampleSizes examplePhase (1 / 4) exampleStart exampleNext = 1 / 256 := by
  have hp : exampleNext.1 = examplePhase exampleStart.1 := by decide
  have h0 : (exampleStart.2.1 : ℕ) = 0 := rfl
  have h1 : (exampleStart.2.2 : ℕ) = 1 := rfl
  have h2 : (exampleNext.2.1 : ℕ) = 2 := rfl
  have h3 : (exampleNext.2.2 : ℕ) = 0 := rfl
  have hS : exampleSizes exampleStart.1 = 1 := rfl
  have hD : exampleSizes exampleNext.1 = 2 := rfl
  rw [transition, ite_eq_left hp]
  norm_num [h0, h1, h2, h3, hS, hD, frequency, row, afterMigration, binomRow, Nat.choose]

theorem varying_census_fixation_eq :
    let C := periodicChain exampleSizes exampleSizes_positive examplePhase (1 / 4) (by norm_num) (by norm_num)
    (C.pathLaw exampleStart).real {ω | ∃ t, ω t ∈ fixedStates exampleSizes} = 1 / 2 := by
  dsimp only
  rw [periodic_fixation_eq_pooled exampleSizes exampleSizes_positive examplePhase (1 / 4)
    (by norm_num) (by norm_num)]
  have h0 : (exampleStart.2.1 : ℕ) = 0 := rfl
  have h1 : (exampleStart.2.2 : ℕ) = 1 := rfl
  have hS : exampleSizes exampleStart.1 = 1 := rfl
  norm_num [phasePooled, pooledFrequency, pooled, frequency, h0, h1, hS]

end Rhone.MarkovChain.IslandPeriodicFixation
