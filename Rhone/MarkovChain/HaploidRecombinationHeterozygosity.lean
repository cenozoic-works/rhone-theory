/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Diploid.RecombinationHeterozygosity

/-! # Focal heterozygosity in haploid Wright–Fisher reproduction with parental refresh -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HaploidRecombination

open Finset MeasureTheory
open scoped ENNReal
open DiploidRecombination (switchWeight)

abbrev Haplotype (K : ℕ) := Fin (K + 1) → Bool
abbrev Population (N K : ℕ) := Fin N → Haplotype K
abbrev Draw (N K : ℕ) := (Fin (K + 1) → Fin N) × (Fin K → Bool)

/-- The most recent interval where the offspring drew a new parent, or slot zero. -/
def sourceSlot {K : ℕ} (d : Fin K → Bool) (locus : Fin (K + 1)) : Fin (K + 1) :=
  ⟨(univ.filter fun j : Fin K => j.val < locus.val ∧ d j = true).sup (fun j => j.val + 1),
    Nat.lt_succ_of_le (le_trans (Finset.sup_le fun _j hj =>
      Nat.succ_le_of_lt (mem_filter.mp hj).2.1) (Nat.le_of_lt_succ locus.isLt))⟩

def gamete {N K : ℕ} (s : Population N K) (d : Draw N K) : Haplotype K :=
  fun locus => s (d.1 (sourceSlot d.2 locus)) locus

private theorem switchWeight_nonneg {K : ℕ} (r : Fin K → unitInterval) (d : Fin K → Bool) :
    0 ≤ switchWeight r d := by
  apply prod_nonneg
  intro j _
  split <;> linarith [(r j).property.1, (r j).property.2]

private theorem sum_switchWeight {K : ℕ} (r : Fin K → unitInterval) :
    ∑ d : Fin K → Bool, switchWeight r d = 1 := by
  unfold switchWeight
  rw [← Fintype.prod_sum (κ := fun _ : Fin K => Bool)
    (fun j b => if b = true then (r j : ℝ) else 1 - (r j : ℝ))]
  simp

def drawWeight {N K : ℕ} (r : Fin K → unitInterval) (d : Draw N K) : ℝ :=
  switchWeight r d.2 / (N : ℝ) ^ (K + 1)

private theorem drawWeight_nonneg {N K : ℕ} (r : Fin K → unitInterval) (d : Draw N K) :
    0 ≤ drawWeight r d :=
  div_nonneg (switchWeight_nonneg _ _) (pow_nonneg (Nat.cast_nonneg _) _)

private theorem sum_drawWeight {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval) :
    ∑ d : Draw N K, drawWeight r d = 1 := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [Fintype.sum_prod_type, drawWeight, ← sum_div, sum_switchWeight]
  simp [nsmul_eq_mul, Nat.cast_pow, hn]

def drawPMF {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval) : PMF (Draw N K) :=
  PMF.ofFintype (fun d => ENNReal.ofReal (drawWeight r d)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun d _ => drawWeight_nonneg r d),
      sum_drawWeight hN, ENNReal.ofReal_one])

def gameteLaw {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval) (s : Population N K) :
    Measure (Haplotype K) := ((drawPMF hN r).map (gamete s)).toMeasure

instance {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval) (s : Population N K) :
    IsProbabilityMeasure (gameteLaw hN r s) := by unfold gameteLaw; infer_instance

theorem gameteLaw_event {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval)
    (s : Population N K) (A : Set (Haplotype K)) [DecidablePred (· ∈ A)] :
    (gameteLaw hN r s).real A =
      ∑ d : Draw N K, if gamete s d ∈ A then drawWeight r d else 0 := by
  rw [gameteLaw, measureReal_def, PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _) .of_discrete,
    PMF.toMeasure_apply_fintype]
  rw [ENNReal.toReal_sum (fun d _ => by
    by_cases hd : gamete s d ∈ A <;> simp [Set.indicator, hd, drawPMF])]
  apply sum_congr rfl
  intro d _
  by_cases hd : gamete s d ∈ A <;>
    simp [Set.indicator, hd, drawPMF, ENNReal.toReal_ofReal (drawWeight_nonneg _ _)]

private theorem average_seed {N K : ℕ} (hN : 0 < N) (locus : Fin (K + 1)) (f : Fin N → ℝ) :
    (∑ seeds : Fin (K + 1) → Fin N, f (seeds locus) / (N : ℝ) ^ (K + 1)) =
      (∑ u, f u) / (N : ℝ) := by
  classical
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h : (∑ seeds : Fin (K + 1) → Fin N, f (seeds locus)) = (∑ u, f u) * (N : ℝ) ^ K := by
    calc
      _ = ∑ seeds : Fin (K + 1) → Fin N,
          ∏ j : Fin (K + 1), if j = locus then f (seeds j) else 1 := by
        apply sum_congr rfl
        intro seeds _
        rw [Finset.prod_eq_single locus]
        · simp
        · intro j _ hj
          simp [hj]
        · simp
      _ = ∏ j : Fin (K + 1), ∑ u : Fin N, if j = locus then f u else 1 :=
        (Fintype.prod_sum (κ := fun _ : Fin (K + 1) => Fin N)
          (fun j u => if j = locus then f u else 1)).symm
      _ = _ := by
        rw [← Finset.mul_prod_erase _ _ (mem_univ locus)]
        have hconst (j : Fin (K + 1)) (hj : j ∈ univ.erase locus) :
            (∑ u : Fin N, if j = locus then f u else 1) = (N : ℝ) := by
          simp [(mem_erase.mp hj).1, nsmul_eq_mul]
        rw [Finset.prod_congr rfl hconst]
        simp [Finset.card_erase_of_mem (mem_univ locus)]
  rw [← sum_div, h, pow_succ]
  field_simp [hn]

def locusCount {N K : ℕ} (locus : Fin (K + 1)) (s : Population N K) : Fin (N + 1) := by
  refine ⟨(univ.filter fun j => s j locus = true).card, Nat.lt_succ_of_le ?_⟩
  simpa using card_filter_le (s := (univ : Finset (Fin N))) (fun j => s j locus = true)

theorem locusCount_val {N K : ℕ} (locus : Fin (K + 1)) (s : Population N K) :
    (locusCount locus s).val = (univ.filter fun j => s j locus = true).card := rfl

theorem focal_gamete_mass {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval)
    (s : Population N K) (locus : Fin (K + 1)) :
    (gameteLaw hN r s).real {g | g locus = true} = (locusCount locus s : ℝ) / N := by
  classical
  let A : Set (Haplotype K) := {g | g locus = true}
  let I (p : Fin N) : ℝ := if s p locus = true then 1 else 0
  change (gameteLaw hN r s).real A = _
  rw [gameteLaw_event]
  calc
    _ = ∑ d : Fin K → Bool, switchWeight r d *
        (∑ seeds : Fin (K + 1) → Fin N, I (seeds (sourceSlot d locus)) / (N : ℝ) ^ (K + 1)) := by
      rw [Fintype.sum_prod_type, sum_comm]
      apply sum_congr rfl
      intro d _
      rw [mul_sum]
      apply sum_congr rfl
      intro seeds _
      by_cases h : s (seeds (sourceSlot d locus)) locus = true <;>
        simp [gamete, drawWeight, A, I, h, div_eq_mul_inv]
    _ = (∑ p, I p) / N := by
      simp_rw [average_seed hN, ← sum_mul, sum_switchWeight, one_mul]
    _ = _ := by
      congr 1
      rw [locusCount_val, Finset.card_filter, Nat.cast_sum]
      apply sum_congr rfl
      intro j _
      unfold I
      split <;> norm_num

def generationRow {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval) (s : Population N K) :
    Measure (Population N K) :=
  Measure.pi fun _ : Fin N => gameteLaw hN r s

instance {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval) (s : Population N K) :
    IsProbabilityMeasure (generationRow hN r s) := by unfold generationRow; infer_instance

def chain {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval) : FinChain (Population N K) where
  P s t := (generationRow hN r s).real {t}
  nonneg _ _ := ENNReal.toReal_nonneg
  row_sum s := by rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

theorem focal_count_lumps {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval)
    (locus : Fin (K + 1)) :
    (chain hN r).Lumps (locusCount locus) (wfChain N) := by
  intro s j
  classical
  let A : Set (Haplotype K) := {g | g locus = true}
  let μ := gameteLaw hN r s
  have hf : (↑(univ.filter fun t => locusCount locus t = j) : Set (Population N K)) =
      {t | (univ.filter fun i => t i ∈ A).card = j.val} := by
    ext t
    simp [A, locusCount_val, Fin.ext_iff]
  change (∑ t with locusCount locus t = j, (generationRow hN r s).real {t}) =
    binomRow N ((locusCount locus s : ℝ) / N) j
  rw [sum_measureReal_singleton, hf, generationRow, measureReal_def,
    pi_card_mem μ N (MeasurableSet.of_discrete : MeasurableSet A)]
  have hA : μ.real A = (locusCount locus s : ℝ) / N := focal_gamete_mass hN r s locus
  have hAc : μ.real Aᶜ = 1 - μ.real A := by rw [measureReal_compl .of_discrete, probReal_univ]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ← measureReal_def, hAc, hA, binomRow]

theorem focal_heterozygosity_iterate {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval)
    (locus : Fin (K + 1)) (t : ℕ) (s : Population N K) :
    (chain hN r).expectN t (fun pop => het N (locusCount locus pop)) s =
      (1 - 1 / (N : ℝ)) ^ t * het N (locusCount locus s) := by
  change (chain hN r).expectN t ((fun i : Fin (N + 1) => het N i) ∘ locusCount locus) s = _
  rw [(focal_count_lumps hN r locus).expectN_comp, Function.comp_apply]
  change ((wf N).toFinChain (wf_isStochastic N)).expectN t (fun i => het N i) (locusCount locus s) = _
  rw [CountKernel.toFinChain_expectN, wf_expectIter_het]

theorem focal_heterozygosity {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval)
    (locus : Fin (K + 1)) (s : Population N K) :
    (chain hN r).expect (fun pop => het N (locusCount locus pop)) s =
      (1 - 1 / (N : ℝ)) * het N (locusCount locus s) := by
  simpa only [FinChain.expectN_one, pow_one] using focal_heterozygosity_iterate hN r locus 1 s

def exampleRoster : Population 2 1 := fun i _ => decide (i = 1)

def halfRefresh : Fin 1 → unitInterval := fun _ => ⟨1 / 2, by constructor <;> norm_num⟩

theorem two_copies_literal_factor_fails :
    (0 : ℝ) < halfRefresh 0 ∧
      (chain (N := 2) (by decide) halfRefresh).expect
        (fun pop => het 2 (locusCount 0 pop)) exampleRoster = 1 / 4 ∧
      (1 - 1 / (2 * (2 : ℝ))) * het 2 (locusCount 0 exampleRoster) = 3 / 8 := by
  have hc : (locusCount 0 exampleRoster).val = 1 := by decide
  refine ⟨by norm_num [halfRefresh], ?_, ?_⟩
  · rw [focal_heterozygosity (by decide) halfRefresh 0 exampleRoster]
    norm_num [het, hc]
  · norm_num [het, hc]

end Rhone.MarkovChain.HaploidRecombination
