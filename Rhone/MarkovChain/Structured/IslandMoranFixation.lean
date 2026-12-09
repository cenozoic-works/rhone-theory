/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Structured.IslandFixation
public import Rhone.MarkovChain.Structured.StructuredMoranGrid

/-! # Neutral fixation in a two-deme overlapping Moran population -/

@[expose] public section

namespace Rhone.MarkovChain.IslandMoranFixation

open Finset MeasureTheory StructuredHeterozygosity
open Rhone.Probability.StructuredMoranGrid
open scoped ENNReal

abbrev State (n : ℕ) := Grid (Fin 2) n

def other (i : Fin 2) : Fin 2 := 1 - i

noncomputable def parentFrequency {n : ℕ} (m : ℝ) (x : State n) (i : Fin 2) : ℝ :=
  afterMigration m (freq (x i)) (freq (x (other i)))

noncomputable def upMass {n : ℕ} (m : ℝ) (x : State n) (i : Fin 2) : ℝ :=
  (1 - freq (x i)) * parentFrequency m x i / 2

noncomputable def downMass {n : ℕ} (m : ℝ) (x : State n) (i : Fin 2) : ℝ :=
  freq (x i) * (1 - parentFrequency m x i) / 2

noncomputable def sameMass {n : ℕ} (m : ℝ) (x : State n) (i : Fin 2) : ℝ :=
  (freq (x i) * parentFrequency m x i +
    (1 - freq (x i)) * (1 - parentFrequency m x i)) / 2

noncomputable def eventRow {n : ℕ} (m : ℝ) (x y : State n) : ℝ :=
  ∑ i : Fin 2, ((if rise x i = y then upMass m x i else 0) +
    (if fall x i = y then downMass m x i else 0) + (if x = y then sameMass m x i else 0))

private theorem parent_mem {n : ℕ} (hn : 0 < n) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (x : State n) (i : Fin 2) : parentFrequency m x i ∈ Set.Icc (0 : ℝ) 1 :=
  IslandFixation.migration_mem hm0 hm1 (freq_mem hn _) (freq_mem hn _)

private theorem event_mass_nonnegative {n : ℕ} (hn : 0 < n) {m : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (x : State n) (i : Fin 2) :
    0 ≤ upMass m x i ∧ 0 ≤ downMass m x i ∧ 0 ≤ sameMass m x i := by
  have hf := freq_mem hn (x i)
  have hq := parent_mem hn hm0 hm1 x i
  exact ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hf.2) hq.1) (by norm_num),
    div_nonneg (mul_nonneg hf.1 (sub_nonneg.mpr hq.2)) (by norm_num),
    div_nonneg (add_nonneg (mul_nonneg hf.1 hq.1)
      (mul_nonneg (sub_nonneg.mpr hf.2) (sub_nonneg.mpr hq.2))) (by norm_num)⟩

theorem event_mass_sum {n : ℕ} (m : ℝ) (x : State n) (i : Fin 2) :
    upMass m x i + downMass m x i + sameMass m x i = 1 / 2 := by
  unfold upMass downMass sameMass
  ring

noncomputable def chain {n : ℕ} (hn : 0 < n) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    FinChain (State n) where
  P := eventRow m
  nonneg x y := by
    unfold eventRow
    apply Finset.sum_nonneg
    intro i _
    obtain ⟨hp, hq, hs⟩ := event_mass_nonnegative hn hm0 hm1 x i
    exact add_nonneg (add_nonneg (ite_nonneg hp le_rfl) (ite_nonneg hq le_rfl))
      (ite_nonneg hs le_rfl)
  row_sum x := by
    unfold eventRow
    rw [sum_comm]
    simp [sum_add_distrib, sum_ite_eq, event_mass_sum]

def lost {n : ℕ} : State n := fun _ => 0

def fixed {n : ℕ} : State n := fun _ => Fin.last n

def boundary (n : ℕ) : Finset (State n) := {lost, fixed}

theorem boundary_absorbing {n : ℕ} (hn : 0 < n) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    (chain hn m hm0 hm1).IsAbsorbingSet (boundary n) := by
  intro x hx
  obtain rfl | hs := mem_insert.mp hx
  · change eventRow m (lost (n := n)) lost = 1
    have hf : ∀ i : Fin 2, freq ((lost (n := n)) i) = 0 := by intro i; simp [lost, freq]
    simp [eventRow, upMass, downMass, sameMass, parentFrequency, afterMigration, hf]
  · rw [mem_singleton] at hs
    subst x
    change eventRow m (fixed (n := n)) fixed = 1
    have hf : ∀ i : Fin 2, freq ((fixed (n := n)) i) = 1 := by
      intro i
      unfold freq fixed
      simp [show (n : ℝ) ≠ 0 by positivity]
    have hM : afterMigration m 1 1 = 1 := by unfold afterMigration; ring
    simp [eventRow, upMass, downMass, sameMass, parentFrequency, hf, hM]

private theorem down_mass_pos {n : ℕ} (hn : 0 < n) {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (x : State n) (i : Fin 2) (hx : 0 < (x i).val) (hf : x ≠ fixed) :
    0 < downMass m x i := by
  have hp : 0 < freq (x i) := by unfold freq; positivity
  have hq : freq (x i) < 1 ∨ freq (x (other i)) < 1 := by
    by_contra! h
    apply hf
    have he (j : Fin 2) (hj : 1 ≤ freq (x j)) : x j = Fin.last n := by
      exact (IslandFixation.frequency_eq_one hn _).1 (le_antisymm (freq_mem hn _).2 hj)
    fin_cases i <;> funext j <;> fin_cases j
    · exact he 0 h.1
    · exact he 1 h.2
    · exact he 0 h.2
    · exact he 1 h.1
  have hm := IslandFixation.migrate_lt_one hm0 hm1 (freq_mem hn _).2 (freq_mem hn _).2 hq
  unfold downMass
  exact div_pos (mul_pos hp (sub_pos.mpr hm)) (by norm_num)

private theorem fall_positive {n : ℕ} (hn : 0 < n) {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (x : State n) (i : Fin 2) (hi : 0 < (x i).val) (hf : x ≠ fixed) :
    0 < (chain hn m hm0.le hm1.le).P x (fall x i) := by
  change 0 < eventRow m x (fall x i)
  unfold eventRow
  have hn' (j : Fin 2) : 0 ≤ (if rise x j = fall x i then upMass m x j else 0) +
      (if fall x j = fall x i then downMass m x j else 0) +
      (if x = fall x i then sameMass m x j else 0) := by
    obtain ⟨hp, hq, hs⟩ := event_mass_nonnegative hn hm0.le hm1.le x j
    exact add_nonneg (add_nonneg (ite_nonneg hp le_rfl) (ite_nonneg hq le_rfl))
      (ite_nonneg hs le_rfl)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun j _ => hn' j) (mem_univ i))
  have hpos := down_mass_pos hn hm0 hm1 x i hi hf
  obtain ⟨hp, _, hs⟩ := event_mass_nonnegative hn hm0.le hm1.le x i
  rw [ite_eq_left rfl]
  exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (ite_nonneg hp le_rfl) hpos)
    (ite_nonneg hs le_rfl)

private theorem site_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

def count {n : ℕ} (x : State n) : ℕ := (x 0).val + (x 1).val

private theorem count_fall {n : ℕ} (x : State n) (i : Fin 2) (hi : 0 < (x i).val) :
    count (fall x i) + 1 = count x := by
  rcases site_cases i with rfl | rfl <;> simp [count, fall, stepDown, Function.update] <;> omega

private theorem fixed_count_eq {n : ℕ} : count (fixed (n := n)) = 2 * n := by
  simp [count, fixed]
  omega

private theorem not_fixed_count_bound {n : ℕ} {x : State n} (hx : x ≠ fixed) :
    count x < 2 * n := by
  have h0 := (x 0).is_le
  have h1 := (x 1).is_le
  by_contra! hh
  apply hx
  unfold count at hh
  funext i
  rcases site_cases i with rfl | rfl
  · apply Fin.ext
    change (x 0).val = n
    omega
  · apply Fin.ext
    change (x 1).val = n
    omega

theorem boundary_reached {n : ℕ} (hn : 0 < n) (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1) :
    (chain hn m hm0.le hm1.le).Reaches (boundary n) := by
  let C := chain hn m hm0.le hm1.le
  have hreach (k : ℕ) :
      ∀ x : State n, count x = k → x ≠ fixed → 0 < C.stepN k x lost := by
    induction k with
    | zero =>
        intro x hx _
        have hX : x = lost := by
          unfold count at hx
          funext j
          rcases site_cases j with rfl | rfl
          · apply Fin.ext
            change (x 0).val = 0
            omega
          · apply Fin.ext
            change (x 1).val = 0
            omega
        subst x
        simp [FinChain.stepN_zero]
    | succ k ih =>
        intro x hx hf
        have hex : ∃ i : Fin 2, 0 < (x i).val := by
          by_cases h : 0 < (x 0).val
          · exact ⟨0, h⟩
          · exact ⟨1, by unfold count at hx; omega⟩
        obtain ⟨i, hi⟩ := hex
        have hc : count (fall x i) = k := by have := count_fall x i hi; omega
        have hne : fall x i ≠ fixed := by
          intro he
          have hB := not_fixed_count_bound hf
          have hN := fixed_count_eq (n := n)
          rw [he, hN] at hc
          omega
        rw [FinChain.stepN_succ, Matrix.mul_apply]
        refine lt_of_lt_of_le (mul_pos (fall_positive hn hm0 hm1 x i hi hf)
          (ih _ hc hne)) ?_
        exact Finset.single_le_sum
          (fun y _ => mul_nonneg (C.nonneg x y) (C.stepN_nonneg k y lost))
          (mem_univ (fall x i))
  intro x
  by_cases hx : x = fixed
  · subst x
    exact ⟨0, fixed, by simp [boundary], by simp [FinChain.stepN_zero]⟩
  · exact ⟨count x, lost, by simp [boundary], hreach _ x rfl hx⟩

theorem expect_event {n : ℕ} (hn : 0 < n) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (f : State n → ℝ) (x : State n) :
    (chain hn m hm0 hm1).expect f x =
      ∑ i : Fin 2, (upMass m x i * f (rise x i) + downMass m x i * f (fall x i) +
        sameMass m x i * f x) := by
  rw [FinChain.expect_apply]
  change (∑ y, eventRow m x y * f y) = _
  simp_rw [eventRow, sum_mul]
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [add_mul, ite_mul, sum_add_distrib]

noncomputable def pooledFrequency {n : ℕ} (x : State n) : ℝ :=
  pooled (freq (x 0)) (freq (x 1))

private theorem pool_update {n : ℕ} (x : State n) (i : Fin 2) (y : Fin (n + 1)) :
    pooledFrequency (Function.update x i y) - pooledFrequency x = (freq y - freq (x i)) / 2 := by
  fin_cases i <;> simp [pooledFrequency, pooled, Function.update] <;> ring

private theorem up_weighted_change {n : ℕ} (hn : 0 < n) (m : ℝ) (x : State n) (i : Fin 2) :
    upMass m x i * (pooledFrequency (rise x i) - pooledFrequency x) =
      upMass m x i / (2 * n) := by
  rw [rise, pool_update]
  have hN : (n : ℝ) ≠ 0 := by positivity
  by_cases htop : (x i).val = n
  · have hf : freq (x i) = 1 := by simp [freq, htop, hN]
    simp [upMass, hf]
  · have hle : (x i).val + 1 ≤ n := Nat.succ_le_of_lt (lt_of_le_of_ne (x i).is_le htop)
    simp only [stepUp, min_eq_left hle, freq, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

private theorem down_weighted_change {n : ℕ} (hn : 0 < n) (m : ℝ) (x : State n) (i : Fin 2) :
    downMass m x i * (pooledFrequency (fall x i) - pooledFrequency x) =
      -downMass m x i / (2 * n) := by
  rw [fall, pool_update]
  have hN : (n : ℝ) ≠ 0 := by positivity
  by_cases hzero : (x i).val = 0
  · have hf : freq (x i) = 0 := by simp [freq, hzero]
    simp [downMass, hf]
  · have hle : 1 ≤ (x i).val := by omega
    simp only [stepDown, freq, Nat.cast_sub hle, Nat.cast_one]
    field_simp
    ring

theorem pooled_harmonic {n : ℕ} (hn : 0 < n) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    (chain hn m hm0 hm1).IsHarmonic pooledFrequency := by
  funext x
  rw [expect_event]
  have h (i : Fin 2) :
      upMass m x i * pooledFrequency (rise x i) + downMass m x i * pooledFrequency (fall x i) +
        sameMass m x i * pooledFrequency x =
      (1 / 2) * pooledFrequency x +
        upMass m x i / (2 * n) - downMass m x i / (2 * n) := by
    have hU := up_weighted_change hn m x i
    have hD := down_weighted_change hn m x i
    have hS := congrArg (fun z : ℝ => z * pooledFrequency x) (event_mass_sum m x i)
    linear_combination hU + hD + hS
  simp_rw [h]
  have hδ (i : Fin 2) : upMass m x i - downMass m x i =
      m * (freq (x (other i)) - freq (x i)) / 2 := by
    unfold upMass downMass parentFrequency afterMigration
    ring
  rw [Fin.sum_univ_two]
  have hN : (n : ℝ) ≠ 0 := by positivity
  have h0 : other 0 = 1 := rfl
  have h1 : other 1 = 0 := rfl
  have hcancel : (upMass m x 0 - downMass m x 0) + (upMass m x 1 - downMass m x 1) = 0 := by
    rw [hδ, hδ, h0, h1]
    ring
  field_simp
  linear_combination hcancel

private theorem pooled_lost {n : ℕ} : pooledFrequency (lost (n := n)) = 0 := by
  simp [pooledFrequency, pooled, lost, freq]

private theorem pooled_fixed {n : ℕ} (hn : 0 < n) : pooledFrequency (fixed (n := n)) = 1 := by
  have hN : (n : ℝ) ≠ 0 := by positivity
  norm_num [pooledFrequency, pooled, fixed, freq, hN]

theorem moran_fixation_eq_pooled {n : ℕ} (hn : 0 < n) (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1)
    (x : State n) :
    ((chain hn m hm0.le hm1.le).pathLaw x).real {ω | ∃ t, ω t = fixed} = pooledFrequency x := by
  have hA := boundary_absorbing hn m hm0.le hm1.le
  have hR := boundary_reached hn m hm0 hm1
  have hf : fixed ∈ boundary n := by simp [boundary]
  refine FinChain.pathLaw_hit_eq_of_isHarmonic hA hR hf
    (pooled_harmonic hn m hm0.le hm1.le) (pooled_fixed hn) ?_ x
  intro b hb hbf
  rcases Finset.mem_insert.mp hb with rfl | hb
  · exact pooled_lost
  · exact (hbf (Finset.mem_singleton.mp hb)).elim

theorem moran_fixation_probability {n : ℕ} (hn : 0 < n) (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1) :
    let C := chain hn m hm0.le hm1.le
    ∃! h : State n → ℝ, C.IsHarmonic h ∧ h lost = 0 ∧ h fixed = 1 ∧
      ∀ x, h x = (C.pathLaw x).real {ω | ∃ t, ω t = fixed} := by
  have hA := boundary_absorbing hn m hm0.le hm1.le
  have hR := boundary_reached hn m hm0 hm1
  have hH := pooled_harmonic hn m hm0.le hm1.le
  refine ⟨pooledFrequency, ⟨hH, pooled_lost, pooled_fixed hn,
    fun x => (moran_fixation_eq_pooled hn m hm0 hm1 x).symm⟩, ?_⟩
  rintro u ⟨hu, hu0, hu1, _⟩
  refine hu.eq_of_eqOn hA hR hH ?_
  intro b hb
  rcases Finset.mem_insert.mp hb with rfl | hb
  · exact hu0.trans pooled_lost.symm
  · rw [Finset.mem_singleton.mp hb, hu1, pooled_fixed hn]

theorem moran_mean_absorption {n : ℕ} (hn : 0 < n) (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1) :
    let C := chain hn m hm0.le hm1.le
    let B := boundary n
    ∃! t : State n → ℝ, (∀ x ∈ B, t x = 0) ∧
      (∀ x ∉ B, t x = 1 + ∑ y, C.P x y * t y) ∧
      ∀ x, t x = ∫ ω, (hitTime B ω : ℝ≥0∞).toReal ∂C.pathLaw x := by
  let C := chain hn m hm0.le hm1.le
  let B := boundary n
  have hA := boundary_absorbing hn m hm0.le hm1.le
  have hR := boundary_reached hn m hm0 hm1
  have hmean (x : State n) :
      (∫ ω, (hitTime B ω : ℝ≥0∞).toReal ∂C.pathLaw x) = C.absorbTime B x := by
    have ht : ∀ᵐ ω ∂C.pathLaw x, (hitTime B ω : ℝ≥0∞) < ⊤ := by
      filter_upwards [FinChain.ae_hitTime_ne_top hA hR x] with ω h
      exact lt_top_iff_ne_top.2 (by simpa using h)
    rw [integral_toReal (aemeasurable_hitTime hA x) ht, FinChain.lintegral_hitTime hA hR x,
      ENNReal.toReal_ofReal (absorbTime_nonneg C _ x)]
  exact ⟨C.absorbTime B, ⟨fun _ hx => FinChain.absorbTime_of_mem hA hx,
    fun _ hx => FinChain.absorbTime_step hA hR hx, fun x => (hmean x).symm⟩,
    fun _ ht => FinChain.eq_absorbTime_of_step hA hR ht.1 ht.2.1⟩

end Rhone.MarkovChain.IslandMoranFixation
