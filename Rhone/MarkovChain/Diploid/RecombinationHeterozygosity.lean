/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.MultinomialAllocation
public import Rhone.MarkovChain.DriftHeterozygosity
public import Rhone.MarkovChain.CoreBridge
public import Rhone.MarkovChain.Lumping
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Focal heterozygosity under within-parent diploid recombination -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.DiploidRecombination

open Finset MeasureTheory
open scoped ENNReal

abbrev Haplotype (K : ℕ) := Fin (K + 1) → Bool
abbrev Population (N K : ℕ) := Fin (N * 2) → Haplotype K
abbrev Meiosis (N K : ℕ) := Fin N × Fin 2 × (Fin K → Bool)

def homolog {K : ℕ} (b : Fin 2) (d : Fin K → Bool) (locus : Fin (K + 1)) : Fin 2 :=
  if (univ.filter fun j : Fin K => j.val < locus.val ∧ d j = true).card % 2 = 1
    then 1 - b else b

def gamete {N K : ℕ} (s : Population N K) (draw : Meiosis N K) : Haplotype K :=
  fun locus => s (finProdFinEquiv (draw.1, homolog draw.2.1 draw.2.2 locus)) locus

def switchWeight {K : ℕ} (r : Fin K → unitInterval) (d : Fin K → Bool) : ℝ :=
  ∏ j, if d j then (r j : ℝ) else 1 - (r j : ℝ)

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

def meiosisWeight {N K : ℕ} (r : Fin K → unitInterval) (draw : Meiosis N K) : ℝ :=
  switchWeight r draw.2.2 / (N * 2 : ℕ)

private theorem meiosisWeight_nonneg {N K : ℕ} (r : Fin K → unitInterval) (draw : Meiosis N K) :
    0 ≤ meiosisWeight r draw :=
  div_nonneg (switchWeight_nonneg _ _) (Nat.cast_nonneg _)

private theorem sum_meiosisWeight {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval) :
    ∑ d : Meiosis N K, meiosisWeight r d = 1 := by
  simp only [Fintype.sum_prod_type, meiosisWeight, ← sum_div, sum_switchWeight]
  simp [nsmul_eq_mul, div_self (by positivity : ((N : ℝ) * 2) ≠ 0)]

def meiosisPMF {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval) : PMF (Meiosis N K) :=
  PMF.ofFintype (fun d => ENNReal.ofReal (meiosisWeight r d)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun d _ => meiosisWeight_nonneg r d),
      sum_meiosisWeight hN, ENNReal.ofReal_one])

def gameteLaw {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval) (s : Population N K) :
    Measure (Haplotype K) := ((meiosisPMF hN r).map (gamete s)).toMeasure

instance {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval) (s : Population N K) :
    IsProbabilityMeasure (gameteLaw hN r s) := by unfold gameteLaw; infer_instance

private theorem gameteLaw_event {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval)
    (s : Population N K) (A : Set (Haplotype K)) [DecidablePred (· ∈ A)] :
    (gameteLaw hN r s).real A =
      ∑ d : Meiosis N K, if gamete s d ∈ A then meiosisWeight r d else 0 := by
  rw [gameteLaw, measureReal_def,
    PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _) .of_discrete,
    PMF.toMeasure_apply_fintype]
  rw [ENNReal.toReal_sum (fun d _ => by
    by_cases hd : gamete s d ∈ A <;> simp [Set.indicator, hd, meiosisPMF])]
  apply sum_congr rfl
  intro d _
  by_cases hd : gamete s d ∈ A <;>
    simp [Set.indicator, hd, meiosisPMF, ENNReal.toReal_ofReal (meiosisWeight_nonneg _ _)]

def locusCount {N K : ℕ} (locus : Fin (K + 1)) (s : Population N K) : Fin (N * 2 + 1) :=
  ⟨(univ.filter fun j => s j locus = true).card,
    Nat.lt_succ_of_le (by
      simpa using card_filter_le (s := (univ : Finset (Fin (N * 2))))
        (fun j => s j locus = true))⟩

private theorem sum_homolog {K : ℕ} (d : Fin K → Bool) (locus : Fin (K + 1))
    (f : Fin 2 → ℝ) : (∑ b, f (homolog b d locus)) = ∑ b, f b := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  unfold homolog
  split <;> simp [add_comm]

theorem focal_gamete_mass {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval)
    (s : Population N K) (locus : Fin (K + 1)) :
    (gameteLaw hN r s).real {g | g locus = true} = (locusCount locus s : ℝ) / (N * 2 : ℕ) := by
  classical
  let A : Set (Haplotype K) := {g | g locus = true}
  change (gameteLaw hN r s).real A = _
  rw [gameteLaw_event]
  let I (p : Fin N) (b : Fin 2) : ℝ := if s (finProdFinEquiv (p, b)) locus = true then 1 else 0
  calc
    _ = ∑ p : Fin N, ∑ b : Fin 2, ∑ d : Fin K → Bool,
        I p (homolog b d locus) * (switchWeight r d / (N * 2 : ℕ)) := by
      simp only [Fintype.sum_prod_type]
      refine sum_congr rfl fun p _ => sum_congr rfl fun b _ => sum_congr rfl fun d _ => ?_
      by_cases hd : s (finProdFinEquiv (p, homolog b d locus)) locus = true <;>
        simp [I, A, gamete, meiosisWeight, hd]
    _ = (∑ p : Fin N, ∑ b : Fin 2, I p b) / (N * 2 : ℕ) := by
      rw [sum_div]
      apply sum_congr rfl
      intro p _
      rw [sum_comm]
      simp_rw [← sum_mul, sum_homolog]
      rw [← mul_sum, ← sum_div, sum_switchWeight]
      ring
    _ = _ := by
      congr 1
      rw [← Fintype.sum_prod_type (fun q : Fin N × Fin 2 => I q.1 q.2)]
      calc
        _ = ∑ j : Fin (N * 2), if s j locus = true then (1 : ℝ) else 0 := by
          simpa only [I, Prod.mk.eta] using
            Equiv.sum_comp (finProdFinEquiv : Fin N × Fin 2 ≃ Fin (N * 2))
              (fun j => if s j locus = true then (1 : ℝ) else 0)
        _ = _ := by
          change _ = ((univ.filter fun j => s j locus = true).card : ℝ)
          rw [Finset.card_filter, Nat.cast_sum]
          apply sum_congr rfl
          intro j _
          split <;> norm_num

def generationRow {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval) (s : Population N K) :
    Measure (Population N K) :=
  Measure.pi fun _ : Fin (N * 2) => gameteLaw hN r s

instance {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval) (s : Population N K) :
    IsProbabilityMeasure (generationRow hN r s) := by unfold generationRow; infer_instance

def chain {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval) : FinChain (Population N K) where
  P s t := (generationRow hN r s).real {t}
  nonneg _ _ := ENNReal.toReal_nonneg
  row_sum s := by rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

theorem focal_count_lumps {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval)
    (locus : Fin (K + 1)) :
    (chain hN r).Lumps (locusCount locus) (wfChain (N * 2)) := by
  intro s j
  classical
  let A : Set (Haplotype K) := {g | g locus = true}
  let μ := gameteLaw hN r s
  have hf : (↑(univ.filter fun t => locusCount locus t = j) : Set (Population N K)) =
      {t | (univ.filter fun i => t i ∈ A).card = j.val} := by
    ext t
    simp [A, locusCount, Fin.ext_iff]
  change (∑ t with locusCount locus t = j, (generationRow hN r s).real {t}) =
    binomRow (N * 2) ((locusCount locus s : ℝ) / (N * 2 : ℕ)) j
  rw [sum_measureReal_singleton, hf, generationRow, measureReal_def,
    pi_card_mem μ (N * 2) (MeasurableSet.of_discrete : MeasurableSet A)]
  have hA : μ.real A = (locusCount locus s : ℝ) / (N * 2 : ℕ) :=
    focal_gamete_mass hN r s locus
  have hAc : μ.real Aᶜ = 1 - μ.real A := by rw [measureReal_compl .of_discrete, probReal_univ]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ← measureReal_def, hAc, hA, binomRow]

theorem focal_heterozygosity_iterate {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval)
    (locus : Fin (K + 1)) (t : ℕ) (s : Population N K) :
    (chain hN r).expectN t (fun pop => het (N * 2) (locusCount locus pop)) s =
      (1 - 1 / ((2 * N : ℕ) : ℝ)) ^ t * het (N * 2) (locusCount locus s) := by
  change (chain hN r).expectN t
      ((fun i : Fin (N * 2 + 1) => het (N * 2) i) ∘ locusCount locus) s = _
  rw [(focal_count_lumps hN r locus).expectN_comp, Function.comp_apply]
  change ((wf (N * 2)).toFinChain (wf_isStochastic (N * 2))).expectN t
    (fun i => het (N * 2) i) (locusCount locus s) = _
  rw [CountKernel.toFinChain_expectN, wf_expectIter_het, Nat.mul_comm 2 N]

theorem two_locus_gamete_choices {N : ℕ} (s : Population N 1) (p : Fin N)
    (b : Fin 2) (flip : Bool) :
    gamete s (p, b, fun _ => flip) =
      ![s (finProdFinEquiv (p, b)) 0,
        s (finProdFinEquiv (p, if flip then 1 - b else b)) 1] := by
  funext locus
  fin_cases locus
  · simp [gamete, homolog]
  · cases flip <;> simp [gamete, homolog]

theorem two_locus_switch_mass (r : unitInterval) (flip : Bool) :
    switchWeight (K := 1) (fun _ => r) (fun _ => flip) = if flip then (r : ℝ) else 1 - (r : ℝ) := by
  simp [switchWeight]

/-- Source: durrett2008, sec. 1.2, Thm 1.3, p. 7; durrett2008, sec. 8.2, Lemma 8.1, pp. 322–323. -/
theorem heterozygosity_decay_wf_diploid_recombination {N : ℕ} (hN : 0 < N)
    (r : unitInterval) (locus : Fin 2) (t : ℕ) (s : Population N 1) :
    (chain hN (fun _ : Fin 1 => r)).expectN t
      (fun pop => het (N * 2) (locusCount locus pop)) s =
      (1 - 1 / ((2 * N : ℕ) : ℝ)) ^ t * het (N * 2) (locusCount locus s) :=
  focal_heterozygosity_iterate hN (fun _ => r) locus t s

/-- Source: durrett2008, sec. 1.2, Thm 1.3, p. 7; durrett2008, sec. 8.2, Lemma 8.1, pp. 322–323. -/
theorem heterozygosity_decay_wf_diploid_multilocus {N K : ℕ} (hN : 0 < N)
    (r : Fin (K + 2) → unitInterval) (locus : Fin (K + 2 + 1)) (t : ℕ)
    (s : Population N (K + 2)) :
    (chain hN r).expectN t (fun pop => het (N * 2) (locusCount locus pop)) s =
      (1 - 1 / ((2 * N : ℕ) : ℝ)) ^ t * het (N * 2) (locusCount locus s) :=
  focal_heterozygosity_iterate hN r locus t s

end Rhone.MarkovChain.DiploidRecombination
