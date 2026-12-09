/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Structured.StructuredHeterozygosity
public import Rhone.MarkovChain.WrightFisher.Information
public import Rhone.MarkovChain.JumpProcesses.FiniteChainAbsorptionSpecs

/-! # Absorption at fixation or loss in two connected Wright–Fisher demes -/

@[expose] public section

namespace Rhone.MarkovChain.IslandFixation

open Finset MeasureTheory StructuredHeterozygosity
open scoped ENNReal

abbrev State (n : ℕ) := Fin (n + 1) × Fin (n + 1)

def loss (n : ℕ) : State n := (0, 0)

def fixation (n : ℕ) : State n := (Fin.last n, Fin.last n)

def boundary (n : ℕ) : Finset (State n) := {loss n, fixation n}

noncomputable def frequency {n : ℕ} (i : Fin (n + 1)) : ℝ := (i : ℝ) / n

theorem frequency_mem {n : ℕ} (hn : 0 < n) (i : Fin (n + 1)) :
    frequency i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by unfold frequency; positivity, (div_le_one (by positivity)).2 (by exact_mod_cast i.is_le)⟩

theorem frequency_eq_one {n : ℕ} (hn : 0 < n) (i : Fin (n + 1)) :
    frequency i = 1 ↔ i = Fin.last n := by
  unfold frequency
  have hN : (n : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hN, one_mul]
  constructor
  · intro h
    apply Fin.ext
    exact_mod_cast h
  · rintro rfl
    rfl

theorem migration_mem {m p q : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    afterMigration m p q ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hm1) hp.1) (mul_nonneg hm0 hq.1)
  · unfold afterMigration
    nlinarith [mul_nonneg (sub_nonneg.mpr hm1) (sub_nonneg.mpr hp.2),
      mul_nonneg hm0 (sub_nonneg.mpr hq.2)]

noncomputable def geneProbability {n : ℕ} (m s : ℝ) (i j : Fin (n + 1)) : ℝ :=
  wfSelectedFrequency s (afterMigration m (frequency i) (frequency j))

noncomputable def chain {n : ℕ} (hn : 0 < n) (m s : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    FinChain (State n) where
  P x y := row n (geneProbability m s x.1 x.2) (geneProbability m s x.2 x.1) y.1 y.2
  nonneg x y := by
    have h₁ := wfSelectedFrequency_mem s (migration_mem hm0 hm1
      (frequency_mem hn x.1) (frequency_mem hn x.2))
    have h₂ := wfSelectedFrequency_mem s (migration_mem hm0 hm1
      (frequency_mem hn x.2) (frequency_mem hn x.1))
    exact row_nonnegative h₁.1 h₁.2 h₂.1 h₂.2 _ _
  row_sum x := by
    rw [Fintype.sum_prod_type]
    let p := geneProbability m s x.1 x.2
    let q := geneProbability m s x.2 x.1
    change (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), row n p q i j) = 1
    simp only [Fin.sum_univ_eq_sum_range]
    rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (n + 1), row n p q i j)]
    exact row_normalized _ _ _

private theorem selected_zero (s : ℝ) : wfSelectedFrequency s 0 = 0 := by
  simp [wfSelectedFrequency]

private theorem selected_one (s : ℝ) : wfSelectedFrequency s 1 = 1 := by
  simp [wfSelectedFrequency, wfSelectionNormalizer, (Real.exp_pos s).ne']

private theorem selected_lt_one (s : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    wfSelectedFrequency s p < 1 := by
  apply (div_lt_one (wfSelectionNormalizer_pos s ⟨hp0, hp1.le⟩)).2
  unfold wfSelectionNormalizer
  linarith

theorem boundary_absorbing {n : ℕ} (hn : 0 < n) (m s : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    (chain hn m s hm0 hm1).IsAbsorbingSet (boundary n) := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · change row n (geneProbability m s 0 0) (geneProbability m s 0 0) 0 0 = 1
    simp [geneProbability, row, binomRow, frequency, afterMigration, selected_zero]
  · rw [mem_singleton] at hx
    subst x
    change row n (geneProbability m s (Fin.last n) (Fin.last n))
      (geneProbability m s (Fin.last n) (Fin.last n)) n n = 1
    have hf := (frequency_eq_one hn (Fin.last n)).2 rfl
    simp [geneProbability, row, binomRow, hf, afterMigration, selected_one]

theorem migrate_lt_one {m p q : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hp : p ≤ 1) (hq : q ≤ 1) (h : p < 1 ∨ q < 1) :
    afterMigration m p q < 1 := by
  unfold afterMigration
  rcases h with hl | hr
  · nlinarith [mul_pos (sub_pos.mpr hm1) (sub_pos.mpr hl),
      mul_nonneg hm0.le (sub_nonneg.mpr hq)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hm1.le) (sub_nonneg.mpr hp),
      mul_pos hm0 (sub_pos.mpr hr)]

theorem boundary_reached {n : ℕ} (hn : 0 < n) (m s : ℝ) (hm0 : 0 < m) (hm1 : m < 1) :
    (chain hn m s hm0.le hm1.le).Reaches (boundary n) := by
  intro x
  by_cases hx : x = fixation n
  · subst x
    refine ⟨0, fixation n, by simp [boundary], ?_⟩
    simp [FinChain.stepN_zero]
  let p := frequency x.1
  let q := frequency x.2
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := frequency_mem hn _
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := frequency_mem hn _
  have h : p < 1 ∨ q < 1 := by
    by_contra! h
    apply hx
    exact Prod.ext ((frequency_eq_one hn _).1 (le_antisymm hp.2 h.1))
      ((frequency_eq_one hn _).1 (le_antisymm hq.2 h.2))
  have h1 := selected_lt_one s (migration_mem hm0.le hm1.le hp hq).1
    (migrate_lt_one hm0 hm1 hp.2 hq.2 h)
  have h2 := selected_lt_one s (migration_mem hm0.le hm1.le hq hp).1
    (migrate_lt_one hm0 hm1 hq.2 hp.2 h.symm)
  refine ⟨1, loss n, by simp [boundary], ?_⟩
  rw [FinChain.stepN_one]
  change 0 < row n (wfSelectedFrequency s (afterMigration m p q))
    (wfSelectedFrequency s (afterMigration m q p)) 0 0
  simp only [row, binomRow, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
    one_mul, Nat.sub_zero]
  exact mul_pos (pow_pos (sub_pos.mpr h1) _) (pow_pos (sub_pos.mpr h2) _)

theorem fixation_probability_unique {n : ℕ} (hn : 0 < n) (m s : ℝ)
    (hm0 : 0 < m) (hm1 : m < 1) :
    ∃! h : State n → ℝ, (chain hn m s hm0.le hm1.le).IsHarmonic h ∧
      h (loss n) = 0 ∧ h (fixation n) = 1 := by
  let C := chain hn m s hm0.le hm1.le
  have hA := boundary_absorbing hn m s hm0.le hm1.le
  have hR := boundary_reached hn m s hm0 hm1
  have hf : fixation n ∈ boundary n := by simp [boundary]
  have hl : loss n ∈ boundary n := by simp [boundary]
  have hne : loss n ≠ fixation n := by
    intro h
    have h₀ := congrArg (fun x : State n => x.1.val) h
    exact hn.ne (by simpa [loss, fixation] using h₀)
  refine ⟨C.absorbProb (fixation n),
    ⟨FinChain.absorbProb_isHarmonic (hA _ hf), ?_, ?_⟩, ?_⟩
  · rw [FinChain.absorbProb_of_isAbsorbing (hA _ hl)]
    simp [hne]
  · rw [FinChain.absorbProb_of_isAbsorbing (hA _ hf)]
    simp
  · rintro h ⟨hh, h0, h1⟩
    symm
    apply FinChain.absorbProb_eq_of_isHarmonic hA hR hf hh h1
    intro b hb hbf
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact h0
    · exact (hbf (Finset.mem_singleton.mp hb)).elim

theorem fixation_probability_eq_path {n : ℕ} (hn : 0 < n) (m s : ℝ)
    (hm0 : 0 < m) (hm1 : m < 1) (x : State n) :
    ((chain hn m s hm0.le hm1.le).pathLaw x).real {ω | ∃ t, ω t = fixation n} =
      (chain hn m s hm0.le hm1.le).absorbProb (fixation n) x :=
  FinChain.pathLaw_hit_eq_absorbProb
    (boundary_absorbing hn m s hm0.le hm1.le _ (by simp [boundary])) x

theorem mean_time_unique {n : ℕ} (hn : 0 < n) (m s : ℝ) (hm0 : 0 < m) (hm1 : m < 1) :
    ∃! t : State n → ℝ, (∀ x ∈ boundary n, t x = 0) ∧
      (∀ x ∉ boundary n, t x = 1 + ∑ y, (chain hn m s hm0.le hm1.le).P x y * t y) := by
  let C := chain hn m s hm0.le hm1.le
  have hA := boundary_absorbing hn m s hm0.le hm1.le
  have hR := boundary_reached hn m s hm0 hm1
  exact ⟨C.absorbTime (boundary n),
    ⟨fun _ hx => FinChain.absorbTime_of_mem hA hx,
      fun _ hx => FinChain.absorbTime_step hA hR hx⟩,
    fun _ ht => FinChain.eq_absorbTime_of_step hA hR ht.1 ht.2⟩

theorem mean_time_eq_path {n : ℕ} (hn : 0 < n) (m s : ℝ) (hm0 : 0 < m) (hm1 : m < 1)
    (x : State n) :
    (∫ ω, (hitTime (boundary n) ω : ℝ≥0∞).toReal
      ∂(chain hn m s hm0.le hm1.le).pathLaw x) =
      (chain hn m s hm0.le hm1.le).absorbTime (boundary n) x := by
  let C := chain hn m s hm0.le hm1.le
  have hA := boundary_absorbing hn m s hm0.le hm1.le
  have hR := boundary_reached hn m s hm0 hm1
  have hT := aemeasurable_hitTime hA x
  have ht : ∀ᵐ ω ∂C.pathLaw x, (hitTime (boundary n) ω : ℝ≥0∞) < ⊤ := by
    filter_upwards [FinChain.ae_hitTime_ne_top hA hR x] with ω h
    exact lt_top_iff_ne_top.2 (by simpa using h)
  rw [integral_toReal hT ht, FinChain.lintegral_hitTime hA hR x,
    ENNReal.toReal_ofReal (absorbTime_nonneg C _ x)]

noncomputable def pooledFrequency {n : ℕ} (x : State n) : ℝ :=
  pooled (frequency x.1) (frequency x.2)

private theorem weighted_first_count (n : ℕ) (p q : ℝ) :
    (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), row n p q i j * i) = n * p := by
  calc
    _ = ∑ i ∈ range (n + 1), binomRow n p i * i *
        (∑ j ∈ range (n + 1), binomRow n q j) := by
      simp only [row, mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    _ = _ := by simp [sum_binomRow, sum_binomRow_mul]

private theorem weighted_second_count (n : ℕ) (p q : ℝ) :
    (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), row n p q i j * j) = n * q := by
  rw [sum_comm, ← weighted_first_count n q p]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    simp [row, mul_comm (binomRow n p j)]

theorem row_expected_pooled {n : ℕ} (hn : 0 < n) (p q : ℝ) :
    (∑ y : State n, row n p q y.1 y.2 * pooledFrequency y) = pooled p q := by
  rw [Fintype.sum_prod_type]
  change (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), row n p q i j *
    pooled ((i : ℝ) / n) ((j : ℝ) / n)) = pooled p q
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ∑ j : Fin (n + 1), row n p q i j *
    pooled ((i : ℝ) / n) ((j : ℝ) / n))]
  have hnR : (n : ℝ) ≠ 0 := by positivity
  calc
    _ = ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), row n p q i j *
        pooled ((i : ℝ) / n) ((j : ℝ) / n) := by
      exact sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (fun j : ℕ =>
        row n p q i j * pooled ((i : ℝ) / n) ((j : ℝ) / n)) _
    _ = (1 / (2 * (n : ℝ))) *
      ((∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), row n p q i j * i) +
       (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), row n p q i j * j)) := by
      simp only [mul_add, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
        unfold pooled
        ring
    _ = _ := by
      rw [weighted_first_count, weighted_second_count]
      unfold pooled
      field_simp

theorem pooledFrequency_expect_step {n : ℕ} (hn : 0 < n) (m s : ℝ)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (x : State n) :
    (chain hn m s hm0 hm1).expect pooledFrequency x =
      pooled (geneProbability m s x.1 x.2) (geneProbability m s x.2 x.1) := by
  rw [FinChain.expect_apply]
  exact row_expected_pooled hn _ _

theorem pooled_neutral_harmonic {n : ℕ} (hn : 0 < n) (m : ℝ)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    (chain hn m 0 hm0 hm1).IsHarmonic pooledFrequency := by
  funext x
  rw [pooledFrequency_expect_step]
  have h (p : ℝ) : wfSelectedFrequency 0 p = p := by
    unfold wfSelectedFrequency wfSelectionNormalizer
    simp
  simp only [geneProbability, h, pooledFrequency, pooled, afterMigration]
  ring

theorem neutral_fixation_eq_pooled {n : ℕ} (hn : 0 < n) (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1)
    (x : State n) :
    ((chain hn m 0 hm0.le hm1.le).pathLaw x).real {ω | ∃ t, ω t = fixation n} =
      pooledFrequency x := by
  refine FinChain.pathLaw_hit_eq_of_isHarmonic (boundary_absorbing hn m 0 hm0.le hm1.le)
    (boundary_reached hn m 0 hm0 hm1) (by simp [boundary])
    (pooled_neutral_harmonic hn m hm0.le hm1.le) ?_ ?_ x
  · have hf := (frequency_eq_one hn (Fin.last n)).2 rfl
    norm_num [pooledFrequency, fixation, pooled, hf]
  · intro b hb hbf
    rcases Finset.mem_insert.mp hb with rfl | hb
    · simp [pooledFrequency, loss, frequency, pooled]
    · exact (hbf (Finset.mem_singleton.mp hb)).elim

theorem selected_gene_probability_gt {s p : ℝ} (hs : 0 < s) (hp0 : 0 < p) (hp1 : p < 1) :
    p < wfSelectedFrequency s p := by
  have hden := wfSelectionNormalizer_pos s ⟨hp0.le, hp1.le⟩
  apply (lt_div_iff₀ hden).2
  have hExp : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs
  have hgap : 0 < p * (1 - p) * (Real.exp s - 1) :=
    mul_pos (mul_pos hp0 (sub_pos.mpr hp1)) (sub_pos.mpr hExp)
  unfold wfSelectionNormalizer
  linear_combination hgap

theorem selected_fixation_probability {n : ℕ} (hn : 0 < n) (m s : ℝ)
    (hm0 : 0 < m) (hm1 : m < 1) :
    let C := chain hn m s hm0.le hm1.le
    ∃! h : State n → ℝ, C.IsHarmonic h ∧ h (loss n) = 0 ∧ h (fixation n) = 1 ∧
      ∀ x, h x = (C.pathLaw x).real {ω | ∃ t, ω t = fixation n} := by
  let C := chain hn m s hm0.le hm1.le
  obtain ⟨h, hh, hu⟩ := fixation_probability_unique hn m s hm0 hm1
  have hA := boundary_absorbing hn m s hm0.le hm1.le
  have hR := boundary_reached hn m s hm0 hm1
  refine ⟨h, ⟨hh.1, hh.2.1, hh.2.2, fun x => ?_⟩, fun f hf => hu _ ⟨hf.1, hf.2.1, hf.2.2.1⟩⟩
  symm
  refine FinChain.pathLaw_hit_eq_of_isHarmonic hA hR (by simp [boundary]) hh.1 hh.2.2 ?_ x
  intro y hy hyf
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact hh.2.1
  · exact (hyf (Finset.mem_singleton.mp hy)).elim

theorem neutral_fixation_probability {n : ℕ} (hn : 0 < n) (m : ℝ)
    (hm0 : 0 < m) (hm1 : m < 1) :
    let C := chain hn m 0 hm0.le hm1.le
    ∃! h : State n → ℝ, C.IsHarmonic h ∧ h (loss n) = 0 ∧ h (fixation n) = 1 ∧
      ∀ x, h x = pooledFrequency x := by
  obtain ⟨h, hh, hU⟩ := selected_fixation_probability hn m 0 hm0 hm1
  refine ⟨h, ⟨hh.1, hh.2.1, hh.2.2.1, fun x => ?_⟩, ?_⟩
  · exact (hh.2.2.2 x).trans (neutral_fixation_eq_pooled hn m hm0 hm1 x)
  · rintro y ⟨hy, hy0, hy1, hx⟩
    exact hU y ⟨hy, hy0, hy1, fun x => (hx x).trans (neutral_fixation_eq_pooled hn m hm0 hm1 x).symm⟩

theorem selected_mean_absorption_time {n : ℕ} (hn : 0 < n) (m s : ℝ)
    (hm0 : 0 < m) (hm1 : m < 1) :
    let C := chain hn m s hm0.le hm1.le
    ∃! t : State n → ℝ, (∀ x ∈ boundary n, t x = 0) ∧
      (∀ x ∉ boundary n, t x = 1 + ∑ y, C.P x y * t y) ∧
      ∀ x, t x = ∫ ω, (hitTime (boundary n) ω : ℝ≥0∞).toReal ∂C.pathLaw x := by
  let C := chain hn m s hm0.le hm1.le
  have hA := boundary_absorbing hn m s hm0.le hm1.le
  have hR := boundary_reached hn m s hm0 hm1
  refine ⟨C.absorbTime (boundary n), ⟨fun _ hx => FinChain.absorbTime_of_mem hA hx,
    fun _ hx => FinChain.absorbTime_step hA hR hx, fun x => (mean_time_eq_path hn m s hm0 hm1 x).symm⟩, ?_⟩
  exact fun _ ht => FinChain.eq_absorbTime_of_step hA hR ht.1 ht.2.1

theorem neutral_mean_absorption_time {n : ℕ} (hn : 0 < n) (m : ℝ)
    (hm0 : 0 < m) (hm1 : m < 1) :
    let C := chain hn m 0 hm0.le hm1.le
    ∃! t : State n → ℝ, (∀ x ∈ boundary n, t x = 0) ∧
      (∀ x ∉ boundary n, t x = 1 + ∑ y, C.P x y * t y) ∧
      ∀ x, t x = ∫ ω, (hitTime (boundary n) ω : ℝ≥0∞).toReal ∂C.pathLaw x :=
  selected_mean_absorption_time hn m 0 hm0 hm1

end Rhone.MarkovChain.IslandFixation
