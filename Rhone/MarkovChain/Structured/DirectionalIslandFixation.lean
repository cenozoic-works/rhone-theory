/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Structured.IslandFixation

/-! # Fixation under directional migration between unequal demes -/

@[expose] public section

namespace Rhone.MarkovChain.DirectionalIslandFixation

open Finset MeasureTheory
open StructuredHeterozygosity (afterMigration)
open IslandFixation (frequency frequency_mem frequency_eq_one migration_mem migrate_lt_one)
open scoped ENNReal

abbrev State (L R : ℕ) := Fin (L + 1) × Fin (R + 1)

def loss (L R : ℕ) : State L R := (0, 0)
def fixation (L R : ℕ) : State L R := (Fin.last L, Fin.last R)
def boundary (L R : ℕ) : Finset (State L R) := {loss L R, fixation L R}

noncomputable def destinationLeft {L R : ℕ} (u : ℝ) (x : State L R) : ℝ :=
  afterMigration u (frequency x.1) (frequency x.2)

noncomputable def destinationRight {L R : ℕ} (v : ℝ) (x : State L R) : ℝ :=
  afterMigration v (frequency x.2) (frequency x.1)

private theorem sum_binom_fin (N : ℕ) (p : ℝ) :
    ∑ i : Fin (N + 1), binomRow N p i = 1 :=
  (Fin.sum_univ_eq_sum_range (fun i => binomRow N p i) _).trans (sum_binomRow N p)

private theorem sum_binom_freq {N : ℕ} (hN : 0 < N) (q : ℝ) :
    ∑ i : Fin (N + 1), binomRow N q i * frequency i = q := by
  unfold frequency
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => binomRow N q i * ((i : ℝ) / N))]
  simp_rw [div_eq_mul_inv, ← mul_assoc]
  rw [← sum_mul, sum_binomRow_mul]
  have hn : (N : ℝ) ≠ 0 := by positivity
  field_simp

noncomputable def chain {L R : ℕ} (hL : 0 < L) (hR : 0 < R) (u v : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    FinChain (State L R) where
  P x y := binomRow L (destinationLeft u x) y.1 * binomRow R (destinationRight v x) y.2
  nonneg x y := by
    have hl := migration_mem hu0 hu1 (frequency_mem hL x.1) (frequency_mem hR x.2)
    have hr := migration_mem hv0 hv1 (frequency_mem hR x.2) (frequency_mem hL x.1)
    exact mul_nonneg (binomRow_nonneg hl.1 hl.2 _) (binomRow_nonneg hr.1 hr.2 _)
  row_sum x := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, sum_binom_fin, mul_one]

theorem boundaries_absorbing {L R : ℕ} (hL : 0 < L) (hR : 0 < R) (u v : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (chain hL hR u v hu0 hu1 hv0 hv1).IsAbsorbingSet (boundary L R) := by
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · change binomRow L (destinationLeft u (loss L R)) 0 *
      binomRow R (destinationRight v (loss L R)) 0 = 1
    simp [destinationLeft, destinationRight, loss, afterMigration, frequency, binomRow]
  · rw [mem_singleton] at hx
    subst x
    change binomRow L (destinationLeft u (fixation L R)) L *
      binomRow R (destinationRight v (fixation L R)) R = 1
    have h (m : ℝ) : afterMigration m 1 1 = 1 := by unfold afterMigration; ring
    simp [destinationLeft, destinationRight, fixation, (frequency_eq_one hL _).2 rfl,
      (frequency_eq_one hR _).2 rfl, h, binomRow]

theorem reaches_boundary {L R : ℕ} (hL : 0 < L) (hR : 0 < R) (u v : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    (chain hL hR u v hu0.le hu1.le hv0.le hv1.le).Reaches (boundary L R) := by
  intro x
  by_cases hx : x = fixation L R
  · subst x
    exact ⟨0, fixation L R, by simp [boundary], by simp [FinChain.stepN_zero]⟩
  let p := frequency x.1
  let q := frequency x.2
  have hp : p ≤ 1 := (frequency_mem hL x.1).2
  have hq : q ≤ 1 := (frequency_mem hR x.2).2
  have h : p < 1 ∨ q < 1 := by
    by_contra! h
    exact hx (Prod.ext ((frequency_eq_one hL _).1 (le_antisymm hp h.1))
      ((frequency_eq_one hR _).1 (le_antisymm hq h.2)))
  have hleft := migrate_lt_one hu0 hu1 hp hq h
  have hright := migrate_lt_one hv0 hv1 hq hp h.symm
  refine ⟨1, loss L R, by simp [boundary], ?_⟩
  rw [FinChain.stepN_one]
  change 0 < binomRow L (afterMigration u p q) 0 * binomRow R (afterMigration v q p) 0
  simp only [binomRow, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero]
  exact mul_pos (pow_pos (sub_pos.mpr hleft) _) (pow_pos (sub_pos.mpr hright) _)

noncomputable def migrationWeightedFrequency {L R : ℕ} (u v : ℝ) (x : State L R) : ℝ :=
  (v * frequency x.1 + u * frequency x.2) / (u + v)

theorem migration_weights_stationary (u v : ℝ) :
    v / (u + v) * (1 - u) + u / (u + v) * v = v / (u + v) ∧
      v / (u + v) * u + u / (u + v) * (1 - v) = u / (u + v) := by
  constructor <;> ring

theorem migration_weighted_harmonic {L R : ℕ} (hL : 0 < L) (hR : 0 < R) (u v : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (chain hL hR u v hu0 hu1 hv0 hv1).IsHarmonic (migrationWeightedFrequency u v) := by
  funext x
  let p := destinationLeft u x
  let q := destinationRight v x
  let f := fun i : Fin (L + 1) => binomRow L p i
  let g := fun j : Fin (R + 1) => binomRow R q j
  rw [FinChain.expect_apply, Fintype.sum_prod_type]
  change (∑ i, ∑ j, f i * g j * migrationWeightedFrequency u v (i,j)) = migrationWeightedFrequency u v x
  have hf : ∑ i, f i = 1 := sum_binom_fin L p
  have hg : ∑ j, g j = 1 := sum_binom_fin R q
  have hmi : ∑ i, f i * frequency i = p := sum_binom_freq hL p
  have hmj : ∑ j, g j * frequency j = q := sum_binom_freq hR q
  have hI : (∑ i, ∑ j, (f i * g j) * frequency i) = p := by
    calc
      _ = ∑ i, (f i * frequency i) * ∑ j, g j := by
        simp only [mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      _ = _ := by rw [hg]; simpa using hmi
  have hJ : (∑ i, ∑ j, (f i * g j) * frequency j) = q := by
    simp_rw [mul_assoc, ← mul_sum]
    rw [hmj, ← sum_mul, hf, one_mul]
  calc
    _ = (v * p + u * q) / (u + v) := by
      rw [← hI, ← hJ]
      simp only [migrationWeightedFrequency, div_eq_mul_inv, mul_sum,
        sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    _ = _ := by unfold migrationWeightedFrequency p q destinationLeft destinationRight afterMigration; ring

theorem fixation_eq_migrationWeightedFrequency {L R : ℕ} (hL : 0 < L) (hR : 0 < R) (u v : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) (x : State L R) :
    let C := chain hL hR u v hu0.le hu1.le hv0.le hv1.le
    (C.pathLaw x).real {ω | ∃ k, ω k = fixation L R} = migrationWeightedFrequency u v x := by
  apply FinChain.pathLaw_hit_eq_of_isHarmonic
    (boundaries_absorbing hL hR u v hu0.le hu1.le hv0.le hv1.le)
    (reaches_boundary hL hR u v hu0 hu1 hv0 hv1) (by simp [boundary])
    (migration_weighted_harmonic hL hR u v hu0.le hu1.le hv0.le hv1.le) ?_ ?_ x
  · have hpos : u + v ≠ 0 := (add_pos hu0 hv0).ne'
    simp only [migrationWeightedFrequency, fixation, (frequency_eq_one hL _).2 rfl,
      (frequency_eq_one hR _).2 rfl, mul_one]
    rw [add_comm v u, div_self hpos]
  · intro y hy hyf
    rcases mem_insert.mp hy with rfl | hy
    · simp [migrationWeightedFrequency, loss, frequency]
    · exact (hyf (mem_singleton.mp hy)).elim

theorem fixation_unique {L R : ℕ} (hL : 0 < L) (hR : 0 < R) (u v : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    let C := chain hL hR u v hu0.le hu1.le hv0.le hv1.le
    ∃! f : State L R → ℝ,
      C.IsHarmonic f ∧ f (loss L R) = 0 ∧ f (fixation L R) = 1 := by
  let C := chain hL hR u v hu0.le hu1.le hv0.le hv1.le
  have hA := boundaries_absorbing hL hR u v hu0.le hu1.le hv0.le hv1.le
  have hReach := reaches_boundary hL hR u v hu0 hu1 hv0 hv1
  have hl : loss L R ∈ boundary L R := by simp [boundary]
  have hf : fixation L R ∈ boundary L R := by simp [boundary]
  have hne : loss L R ≠ fixation L R := by
    intro e
    exact hL.ne (by simpa [loss, fixation] using congrArg (fun x : State L R => x.1.val) e)
  refine ⟨C.absorbProb (fixation L R), ⟨FinChain.absorbProb_isHarmonic (hA _ hf), ?_, ?_⟩, ?_⟩
  · rw [FinChain.absorbProb_of_isAbsorbing (hA _ hl)]
    simp [hne]
  · rw [FinChain.absorbProb_of_isAbsorbing (hA _ hf)]
    simp
  · rintro f ⟨hh, h0, h1⟩
    symm
    apply FinChain.absorbProb_eq_of_isHarmonic hA hReach hf hh h1
    intro x hx hxf
    rcases mem_insert.mp hx with rfl | hx
    · exact h0
    · exact (hxf (mem_singleton.mp hx)).elim

theorem directional_mean_absorption_time {L R : ℕ} (hL : 0 < L) (hR : 0 < R) (u v : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    let C := chain hL hR u v hu0.le hu1.le hv0.le hv1.le
    let B := boundary L R
    ∃! t : State L R → ℝ, (∀ x ∈ B, t x = 0) ∧
      (∀ x ∉ B, t x = 1 + ∑ y, C.P x y * t y) ∧
      ∀ x, t x = ∫ ω, (hitTime B ω : ℝ≥0∞).toReal ∂C.pathLaw x := by
  let C := chain hL hR u v hu0.le hu1.le hv0.le hv1.le
  let B := boundary L R
  have hB := boundaries_absorbing hL hR u v hu0.le hu1.le hv0.le hv1.le
  have hReach := reaches_boundary hL hR u v hu0 hu1 hv0 hv1
  have hmean (x : State L R) :
      (∫ ω, (hitTime B ω : ℝ≥0∞).toReal ∂C.pathLaw x) = C.absorbTime B x := by
    have ht : ∀ᵐ ω ∂C.pathLaw x, (hitTime B ω : ℝ≥0∞) < ⊤ := by
      filter_upwards [FinChain.ae_hitTime_ne_top hB hReach x] with ω h
      exact lt_top_iff_ne_top.2 (by simpa using h)
    rw [integral_toReal (aemeasurable_hitTime hB x) ht, FinChain.lintegral_hitTime hB hReach x,
      ENNReal.toReal_ofReal (absorbTime_nonneg C _ x)]
  exact ⟨C.absorbTime B, ⟨fun _ hx => FinChain.absorbTime_of_mem hB hx,
    fun _ hx => FinChain.absorbTime_step hB hReach hx, fun x => (hmean x).symm⟩,
    fun _ ht => FinChain.eq_absorbTime_of_step hB hReach ht.1 ht.2.1⟩

theorem directional_fixation_example :
    let C := chain (L := 2) (R := 3) (by decide) (by decide)
      (1 / 4) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (C.pathLaw (2, 0)).real {ω | ∃ k, ω k = fixation 2 3} = 4 / 7 := by
  dsimp only
  rw [fixation_eq_migrationWeightedFrequency (by decide) (by decide) (1 / 4) (1 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [migrationWeightedFrequency, frequency]

theorem pooled_copy_fraction_not_fixation :
    let C := chain (L := 2) (R := 3) (by decide) (by decide)
      (1 / 4) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (C.pathLaw (2, 0)).real {ω | ∃ k, ω k = fixation 2 3} ≠ (2 : ℝ) / (2 + 3) := by
  dsimp only
  rw [directional_fixation_example]
  norm_num

end Rhone.MarkovChain.DirectionalIslandFixation
