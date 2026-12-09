/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.HaploidRecombinationHeterozygosity

/-! # Focal heterozygosity of a single haploid Moran replacement with parental refresh -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.MoranRecombination

open Finset MeasureTheory
open HaploidRecombination (Haplotype Population gameteLaw locusCount locusCount_val
  focal_gamete_mass)

/-- Replace one uniformly drawn old roster entry by a gamete sampled from the old roster. -/
def replace {N K : ℕ} (s : Population N K) (victim : Fin N) (g : Haplotype K) :
    Population N K :=
  Function.update s victim g

/-- Joint mass of an independent uniform victim and recombinant offspring. -/
def eventMass {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval)
    (s : Population N K) (e : Fin N × Haplotype K) : ℝ :=
  (gameteLaw hN r s).real {e.2} / N

private theorem sum_gamete_singleton {N K : ℕ} (hN : 0 < N)
    (r : Fin K → unitInterval) (s : Population N K) :
    ∑ g, (gameteLaw hN r s).real {g} = 1 := by
  rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

private theorem sum_eventMass {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval)
    (s : Population N K) : ∑ e, eventMass hN r s e = 1 := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [Fintype.sum_prod_type, eventMass, ← sum_div,
    nsmul_eq_mul, hn]

/-- Sum the event masses that produce each actual replacement roster. -/
def chain {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval) : FinChain (Population N K) where
  P s t := ∑ e : Fin N × Haplotype K, if replace s e.1 e.2 = t then eventMass hN r s e else 0
  nonneg s t := sum_nonneg fun _ _ => by
    split
    · exact div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
    · exact le_rfl
  row_sum s := by
    rw [sum_comm]
    simp [sum_eventMass]

theorem expect_event {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval)
    (f : Population N K → ℝ) (s : Population N K) :
    (chain hN r).expect f s = ∑ e : Fin N × Haplotype K,
      eventMass hN r s e * f (replace s e.1 e.2) := by
  simp only [FinChain.expect_apply, chain, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

private def indicator (b : Bool) : ℝ := if b = true then 1 else 0

private theorem locusCount_sum {N K : ℕ} (locus : Fin (K + 1)) (s : Population N K) :
    (locusCount locus s : ℝ) = ∑ i, indicator (s i locus) := by
  rw [locusCount_val, Finset.card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  cases s i locus <;> norm_num [indicator]

theorem locusCount_replace {N K : ℕ} (locus : Fin (K + 1)) (s : Population N K)
    (victim : Fin N) (g : Haplotype K) :
    (locusCount locus (replace s victim g) : ℝ) = (locusCount locus s : ℝ) +
      (if g locus = true then 1 else 0) - (if s victim locus = true then 1 else 0) := by
  rw [locusCount_sum, locusCount_sum, ← add_sum_erase _ _ (mem_univ victim),
     ← add_sum_erase _ _ (mem_univ victim)]
  have h : ∑ i ∈ univ.erase victim, indicator (replace s victim g i locus) =
      ∑ i ∈ univ.erase victim, indicator (s i locus) := by
    apply sum_congr rfl
    intro i hi
    simp [replace, (mem_erase.mp hi).1]
  rw [h]
  simp only [replace, Function.update_self, indicator]
  ring

private theorem sum_bool_mass {α : Type*} [Fintype α] (w : α → ℝ) (b : α → Bool)
    (p : ℝ) (h : ∑ i, w i = 1) (hp : ∑ i with b i = true, w i = p) (f : Bool → ℝ) :
    ∑ i, w i * f (b i) = (1 - p) * f false + p * f true := by
  classical
  have he : ∀ i, w i * f (b i) =
      w i * f false + (if b i = true then w i else 0) * (f true - f false) := by
    intro i
    cases b i <;> (simp <;> ring)
  simp_rw [he]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_filter, h, hp]
  ring

private theorem sum_victim {N : ℕ} (hN : 0 < N)
    : ∑ _i : Fin N, (1 : ℝ) / N = 1 := by
  simp [nsmul_eq_mul, Nat.cast_ne_zero.mpr hN.ne']

private theorem sum_victim_true {N K : ℕ} (s : Population N K) (locus : Fin (K + 1)) :
    ∑ i with s i locus = true, (1 : ℝ) / N = (locusCount locus s : ℝ) / N := by
  simp [nsmul_eq_mul, locusCount_val, div_eq_mul_inv]

private theorem sum_gamete_true {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval)
    (s : Population N K) (locus : Fin (K + 1)) :
    ∑ g with g locus = true, (gameteLaw hN r s).real {g} = (locusCount locus s : ℝ) / N := by
  rw [sum_measureReal_singleton]
  convert focal_gamete_mass hN r s locus using 2
  ext g
  simp

/-- With independent refresh from the old roster, every focal locus has the same Moran decay. -/
theorem focal_heterozygosity {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval)
    (locus : Fin (K + 1)) (s : Population N K) :
    (chain hN r).expect (fun pop => het N (locusCount locus pop)) s =
      (1 - 2 / (N : ℝ) ^ 2) * het N (locusCount locus s) := by
  let p := (locusCount locus s : ℝ) / N
  let H (v c : Bool) : ℝ :=
    2 * (p + (indicator c - indicator v) / N) * (1 - (p + (indicator c - indicator v) / N))
  rw [expect_event, Fintype.sum_prod_type]
  have hterm (i : Fin N) (g : Haplotype K) :
      eventMass hN r s (i, g) * het N (locusCount locus (replace s i g)) =
      (1 / (N : ℝ)) * ((gameteLaw hN r s).real {g} * H (s i locus) (g locus)) := by
    simp only [eventMass, het, locusCount_replace, H, indicator, p]
    ring
  simp_rw [hterm, ← mul_sum,
    sum_bool_mass _ _ p (sum_gamete_singleton hN r s) (sum_gamete_true hN r s locus)]
  rw [mul_sum, sum_bool_mass _ _ p (sum_victim hN) (sum_victim_true s locus)
    (fun v => (1 - p) * H v false + p * H v true)]
  simp only [H, indicator, Bool.false_eq_true, ite_false, ite_true, het, ← show
    (locusCount locus s : ℝ) / N = p from rfl]
  ring

theorem focal_heterozygosity_iterate {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval)
    (locus : Fin (K + 1)) (t : ℕ) (s : Population N K) :
    (chain hN r).expectN t (fun pop => het N (locusCount locus pop)) s =
      (1 - 2 / (N : ℝ) ^ 2) ^ t * het N (locusCount locus s) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [FinChain.expectN_succ', show (chain hN r).expect (fun pop => het N (locusCount locus pop)) =
      (1 - 2 / (N : ℝ) ^ 2) • (fun pop => het N (locusCount locus pop)) from
      funext (focal_heterozygosity hN r locus), FinChain.expectN_smul]
    simp only [Pi.smul_apply, smul_eq_mul, ih, pow_succ]
    ring

def halfRoster (N K : ℕ) : Population N K := fun i _ => decide (i.val < N / 2)

def thirdRefresh {K : ℕ} : Fin K → unitInterval :=
  fun _ => ⟨1 / 3, by constructor <;> norm_num⟩

/-- At two copies the one-event value agrees with the diploid-equivalent census reading. -/
theorem two_copy_census_readings :
    (chain (N := 2) (K := 1) (by decide) thirdRefresh).expect
        (fun pop => het 2 (locusCount 0 pop)) (halfRoster 2 1) = 1 / 4 ∧
    (1 - 1 / (2 * (2 : ℝ))) * het 2 (locusCount 0 (halfRoster 2 1)) = 3 / 8 ∧
    (1 - 1 / (2 * (1 : ℝ))) * het 2 (locusCount 0 (halfRoster 2 1)) = 1 / 4 := by
  have hc : (locusCount 0 (halfRoster 2 1)).val = 1 := by decide
  rw [focal_heterozygosity]
  norm_num [het, hc]

/-- At six copies the event differs from the literal factor under either census, at every locus. -/
theorem six_copy_census_readings {K : ℕ} (locus : Fin (K + 1)) :
    (chain (N := 6) (by decide) thirdRefresh).expect
        (fun pop => het 6 (locusCount locus pop)) (halfRoster 6 K) = 17 / 36 ∧
    (1 - 1 / (2 * (6 : ℝ))) * het 6 (locusCount locus (halfRoster 6 K)) = 11 / 24 ∧
    (1 - 1 / (2 * (3 : ℝ))) * het 6 (locusCount locus (halfRoster 6 K)) = 5 / 12 := by
  have hc : (locusCount locus (halfRoster 6 K)).val = 3 := by
    change (univ.filter fun i : Fin 6 => decide (i.val < 6 / 2) = true).card = 3
    decide
  rw [focal_heterozygosity]
  norm_num [het, hc]

end Rhone.MarkovChain.MoranRecombination
