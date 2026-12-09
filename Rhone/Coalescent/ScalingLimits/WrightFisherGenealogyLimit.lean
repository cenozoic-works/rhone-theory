/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.MohleLimit
public import Rhone.MarkovChain.WrightFisher.OffspringFactorialMoment
public import Rhone.MarkovChain.WrightFisherDiploid

/-!
# Kingman's coalescent as the genealogy limit of the neutral Wright–Fisher model

Source: berestycki2009, Theorems 2.3–2.5, pp. 44–48. -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Filter Topology Rhone.MarkovChain

/-- Source: ewens2004, sec. 3.3; mohle_sagitov2001, p. 1548, eq. (4). -/
theorem wfModel_pairCoalProb (N : ℕ) (hN : 2 ≤ N) : (wfModel N).pairCoalProb = 1 / (N : ℝ) := by
  have h1 : ((N : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN0 : (N : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [pairCoalProb_eq_offspringVariance (wfModel N) ⟨0, by omega⟩, wfModel_offspringVariance]
  field_simp

/-- Source: cannings1974, sec. 3.1, pp. 268–269; mohle_sagitov2001, p. 1548, eq. (4). -/
theorem wfModel_tripleCoalProb (N : ℕ) (hN : 3 ≤ N) :
    (wfModel N).tripleCoalProb = 1 / (N : ℝ) ^ 2 := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : ((N : ℝ) - 1) ≠ 0 := by linarith
  have h2 : ((N : ℝ) - 2) ≠ 0 := by linarith
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hk : (wfModel N).tripleCoalProb =
      (∑ ω, (wfModel N).w ω *
        (((wfModel N).ν ω ⟨0, by omega⟩ : ℝ) * (((wfModel N).ν ω ⟨0, by omega⟩ : ℝ) - 1) *
          (((wfModel N).ν ω ⟨0, by omega⟩ : ℝ) - 2))) / (((N : ℝ) - 1) * ((N : ℝ) - 2)) :=
    (wfModel N).tripleCoalProb_eq ⟨0, by omega⟩
  have hm := wfModel_sum_w_descFactorial N 3 ⟨0, by omega⟩
  simp only [CanningsModel.cast_descFactorial_three] at hm
  rw [hk, hm]
  field_simp

/--
Source: berestycki2009, Theorems 2.3–2.5, pp. 44–48; mohle_sagitov2001, pp. 1549–1551, eq. (5)–(9),
Thm 2.1. -/
theorem wfModel_genealogy_kingman (K : ℕ → ℕ) (hK : Tendsto (fun m => (K m : ℝ)) atTop atTop)
    (α : Type*) [Fintype α] [DecidableEq α] {t : ℝ} (ht : 0 ≤ t)
    (π σ : Finpartition (univ : Finset α)) :
    Tendsto (fun m : ℕ => ((wfModel (K m)).ancestralMatrix α ^ ⌊t * (K m : ℝ)⌋₊) π σ) atTop
      (𝓝 ((partitionChain α).semigroup t π σ)) := by
  have hev : ∀ᶠ m in atTop, (3 : ℝ) ≤ K m := hK.eventually_ge_atTop 3
  have hpair : ∀ᶠ m in atTop, (wfModel (K m)).pairCoalProb = 1 / (K m : ℝ) := by
    filter_upwards [hev] with m hm
    have h3 : 3 ≤ K m := by exact_mod_cast hm
    exact wfModel_pairCoalProb (K m) (by omega)
  have hd : Tendsto (fun m => (wfModel (K m)).tripleCoalProb / (wfModel (K m)).pairCoalProb)
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun m => 1 / (K m : ℝ)) atTop (𝓝 0) := by
      exact hK.inv_tendsto_atTop.congr fun m => by simp [one_div]
    refine hinv.congr' ?_
    filter_upwards [hev, hpair] with m hm hp
    rw [hp, wfModel_tripleCoalProb (K m) (by exact_mod_cast hm)]
    have : (K m : ℝ) ≠ 0 := by linarith
    field_simp
  have hc : ∀ᶠ m in atTop, 0 < (wfModel (K m)).pairCoalProb := by
    filter_upwards [hev, hpair] with m hm hp
    rw [hp]
    have : (0 : ℝ) < K m := by linarith
    positivity
  have h := mohle_limit' K (fun m => wfModel (K m)) α hK hd hc ht π σ
  refine h.congr' ?_
  filter_upwards [hpair] with m hp
  have hfl : t / (1 / (K m : ℝ)) = t * K m := by rw [one_div, div_inv_eq_mul]
  rw [hp, hfl]

/-- Source: berestycki2009, Theorems 2.3–2.5, pp. 44–48. -/
theorem wf_haploid_neutral_genealogy_kingman (α : Type*) [Fintype α] [DecidableEq α] {t : ℝ}
    (ht : 0 ≤ t) (π σ : Finpartition (univ : Finset α)) :
    Tendsto (fun m : ℕ => ((wfModel (m + 2)).ancestralMatrix α ^
      ⌊t * ((m + 2 : ℕ) : ℝ)⌋₊) π σ) atTop
      (𝓝 ((partitionChain α).semigroup t π σ)) :=
  wfModel_genealogy_kingman (fun m => m + 2)
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)) α ht π σ

/-- Source: berestycki2009, Theorems 2.3–2.5, pp. 44–48; ewens2004, sec. 3.2. -/
theorem wf_diploid_neutral_genealogy_kingman (α : Type*) [Fintype α] [DecidableEq α] {t : ℝ}
    (ht : 0 ≤ t) (π σ : Finpartition (univ : Finset α)) :
    (∀ N : ℕ, (wfModel (2 * N)).countKernel = wfDiploid N) ∧
    Tendsto (fun m : ℕ => ((wfModel (2 * (m + 1))).ancestralMatrix α ^
      ⌊t * ((2 * (m + 1) : ℕ) : ℝ)⌋₊) π σ) atTop
      (𝓝 ((partitionChain α).semigroup t π σ)) :=
  ⟨fun N => wfModel_countKernel (2 * N),
    wfModel_genealogy_kingman (fun m => 2 * (m + 1))
      (tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (f := id) (fun m => by simp only [id]; omega) tendsto_id))
      α ht π σ⟩

end Rhone.Coalescent
