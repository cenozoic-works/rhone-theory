/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SamplingFormulas.FlemingViotEwens
public import Rhone.Coalescent.EsfPair.Final

/-!
# Refutation of joint-haplotype Ewens sampling probabilities for the two-locus Fleming–Viot process

For every `K ≥ 1` and recombination rate `ρ ≥ 0`, the neutral two-locus `K × K`-type Fleming–Viot
diffusion with uniform parent-independent mutation (`θ_A = θ_B = 1`, `π_A = π_B = 1/K`, pair
coalescence rate `1`, per-locus mutation `1/2`, recombination split rate `ρ/2` on the coalescent
clock) admits a stationary continuous-time path process and a unique stationary probability
measure `ν_K` on `gameteSimplex K K`.

From `IsStationaryLaw.samplingMoment_eq_q` and the exact two-locus recursion `IsSolution`, the
stationary haplotype pair agreement probability `H_K(ρ) = ∑_{i,j} E_{ν_K}[x_{ij}²]` satisfies
  `H_K(ρ) = (4(ρ + 20)(1 + 1/K + 1/K²) + ρ(ρ + 16)(1 + 1/K)²) / (4(ρ + 4)(ρ + 15))`
and converges as `K → ∞` to
  `h_A(ρ) = (ρ² + 20ρ + 80) / (4(ρ + 4)(ρ + 15))`.
For every `ρ > 0`, `h_A(ρ) - 1/3 = -ρ(ρ + 16) / (12(ρ + 4)(ρ + 15)) < 0`, so the joint haplotype
law strictly disagrees with one-locus `Ewens(θ_A + θ_B) = Ewens(2)` (which predicts `1/3`), even
though each one-locus marginal is `Ewens(1)` for all `ρ ≥ 0`. At the witness `ρ = 2`,
`h_A(2) = 31/102 ≠ 1/3`.

Source: durrett2008, sec. 3.1.1, pp. 83–85; sec. 1.3.1, Thm 1.11, pp. 18–19; ewens1972,
eqs. (29)–(30).
-/

@[expose] public section

namespace Rhone.Probability.FlemingViotMultilocusEwens

open MeasureTheory Finset Filter Topology MvPolynomial
open Rhone.LinearAlgebra.Recursion Rhone.Coalescent Rhone.Coalescent.EsfPair
open Rhone.Diffusion Rhone.Probability Rhone.Probability.FlemingViotEwens Rhone.Statistics
open scoped NNReal

/-- Stationary haplotype pair agreement `∑_{i,j} E_ν[x_{i,j}²]` of a `K × K`-type two-locus
Fleming–Viot stationary law `ν`. -/
noncomputable def fvTwoLocusHaplotypePair {K : ℕ} (ν : Measure (gameteSimplex K K)) : ℝ :=
  ∑ i : Fin K, ∑ j : Fin K, ∫ x, (x : Fin K × Fin K → ℝ) (i, j) ^ 2 ∂ν

/-- Infinite-alleles (`K → ∞`) haplotype pair agreement limit at `θ_A = θ_B = 1` as a function of
recombination rate `ρ ≥ 0`: `(ρ² + 20ρ + 80) / (4(ρ + 4)(ρ + 15))`. -/
noncomputable def fvTwoLocusHaplotypePairLimit (ρ : ℝ) : ℝ :=
  (ρ ^ 2 + 20 * ρ + 80) / (4 * (ρ + 4) * (ρ + 15))

/-- Existence of a stationary continuous-time path process and uniqueness of the stationary
probability law for the neutral `K × K`-type recombining Fleming–Viot diffusion with uniform PIM. -/
theorem existsUnique_fvTwoLocusStationaryLaw {K : ℕ} (hK : 0 < K)
    {θA θB ρ : ℝ} (hθA : 0 < θA) (hθB : 0 < θB) (hρ : 0 ≤ ρ) :
    ∃ (ν : Measure (gameteSimplex K K)) (P : Measure C(ℝ≥0, Fin K × Fin K → ℝ)),
      IsProcessStationary θA θB ρ (uniformMutationPi K) (uniformMutationPi K) ⟨0, hK⟩ 0 ν P ∧
      IsStationaryLaw θA θB ρ (uniformMutationPi K) (uniformMutationPi K) ⟨0, hK⟩ 0 ν ∧
      ∀ ν', IsStationaryLaw θA θB ρ (uniformMutationPi K) (uniformMutationPi K) ⟨0, hK⟩ 0 ν' →
        ν' = ν := by
  obtain ⟨ν, P, hP⟩ := Coalescent.exists_isProcessStationary hθA.le hθB.le hρ
    (uniformMutationPi_nonneg K) (uniformMutationPi_nonneg K)
    (sum_uniformMutationPi hK) (sum_uniformMutationPi hK) ⟨0, hK⟩ 0
  refine ⟨ν, P, hP, hP.isStationaryLaw, fun ν' hν' => ?_⟩
  exact hν'.eq_of_zero hθA hθB hρ (sum_uniformMutationPi hK) (sum_uniformMutationPi hK)
    hP.isStationaryLaw

section ExactFiniteKRecursion

def mkCfg {K : ℕ} (i j : Fin K) (na nb nc : ℕ) : Config K K where
  a := Function.update (fun _ => 0) i na
  b := Function.update (fun _ => 0) j nb
  c := Function.update (fun _ _ => 0) i (Function.update (fun _ => 0) j nc)

private theorem mkCfg_sumA {K : ℕ} (i j : Fin K) (na nb nc : ℕ) :
    (mkCfg i j na nb nc).sumA = na := by
  rw [Config.sumA, mkCfg, sum_update]
  simp

private theorem mkCfg_sumB {K : ℕ} (i j : Fin K) (na nb nc : ℕ) :
    (mkCfg i j na nb nc).sumB = nb := by
  rw [Config.sumB, mkCfg, sum_update]
  simp

private theorem mkCfg_cRow {K : ℕ} (i j : Fin K) (na nb nc : ℕ) (k : Fin K) :
    (mkCfg i j na nb nc).cRow k = if k = i then nc else 0 := by
  by_cases hk : k = i
  · subst hk
    rw [Config.cRow, mkCfg]
    simp only [Function.update_self, ↓reduceIte]
    rw [sum_update]
    simp
  · simp [mkCfg, Config.cRow, hk]

private theorem mkCfg_cCol {K : ℕ} (i j : Fin K) (na nb nc : ℕ) (l : Fin K) :
    (mkCfg i j na nb nc).cCol l = if l = j then nc else 0 := by
  by_cases hl : l = j
  · subst hl
    simp only [mkCfg, Config.cCol, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Function.update_of_ne hk]
    · simp
  · simp only [mkCfg, Config.cCol, hl, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = i
    · subst hk; simp [Function.update_of_ne hl]
    · simp [Function.update_of_ne hk]

private theorem mkCfg_t {K : ℕ} (i j : Fin K) (na nb nc : ℕ) :
    (mkCfg i j na nb nc).t = nc := by
  rw [Config.t_eq_sum_cRow]
  simp_rw [mkCfg_cRow]
  simp

private theorem mkCfg_nA {K : ℕ} (i j : Fin K) (na nb nc : ℕ) :
    (mkCfg i j na nb nc).nA = na + nc := by
  simp [Config.nA, mkCfg_sumA, mkCfg_t]

private theorem mkCfg_nB {K : ℕ} (i j : Fin K) (na nb nc : ℕ) :
    (mkCfg i j na nb nc).nB = nb + nc := by
  simp [Config.nB, mkCfg_sumB, mkCfg_t]

private theorem mkCfg_n {K : ℕ} (i j : Fin K) (na nb nc : ℕ) :
    (mkCfg i j na nb nc).n = na + nb + nc := by
  simp [Config.n, mkCfg_sumA, mkCfg_sumB, mkCfg_t]

private theorem mkCfg_eA {K : ℕ} (i j : Fin K) : mkCfg i j 1 0 0 = Config.eA i := by
  ext k l <;> simp [mkCfg, Config.eA, incf]

private theorem mkCfg_eB {K : ℕ} (i j : Fin K) : mkCfg i j 0 1 0 = Config.eB j := by
  ext k l <;> simp [mkCfg, Config.eB, incf]

private theorem mkCfg_eC {K : ℕ} (i j : Fin K) : mkCfg i j 0 0 1 = Config.eC i j := by
  ext k l
  · simp [mkCfg, Config.eC]
  · simp [mkCfg, Config.eC]
  · by_cases hk : k = i
    · subst hk; simp [mkCfg, Config.eC, Config.incC, incf]
    · simp [mkCfg, Config.eC, Config.incC, Function.update_of_ne hk]

private theorem mkCfg_dropA {K : ℕ} (i j : Fin K) (na nb nc : ℕ) :
    (mkCfg i j (na + 1) nb nc).dropA i = mkCfg i j na nb nc := by
  ext k l <;> simp [mkCfg, Config.dropA, decf]

private theorem mkCfg_dropB {K : ℕ} (i j : Fin K) (na nb nc : ℕ) :
    (mkCfg i j na (nb + 1) nc).dropB j = mkCfg i j na nb nc := by
  ext k l <;> simp [mkCfg, Config.dropB, decf]

private theorem mkCfg_dropC {K : ℕ} (i j : Fin K) (na nb nc : ℕ) :
    (mkCfg i j na nb (nc + 1)).dropC i j = mkCfg i j na nb nc := by
  ext k l
  · simp [mkCfg, Config.dropC]
  · simp [mkCfg, Config.dropC]
  · by_cases hk : k = i
    · subst hk
      by_cases hl : l = j
      · subst hl; simp [mkCfg, Config.dropC, Config.decC, decf]
      · simp [mkCfg, Config.dropC, Config.decC, decf, Function.update_of_ne hl]
    · simp [mkCfg, Config.dropC, Config.decC, Function.update_of_ne hk]

private theorem mkCfg_mergeAB {K : ℕ} (i j : Fin K) (na nb nc : ℕ) :
    (mkCfg i j (na + 1) (nb + 1) nc).mergeAB i j = mkCfg i j na nb (nc + 1) := by
  ext k l
  · simp [mkCfg, Config.mergeAB, decf]
  · simp [mkCfg, Config.mergeAB, decf]
  · by_cases hk : k = i
    · subst hk
      by_cases hl : l = j
      · subst hl; simp [mkCfg, Config.mergeAB, Config.incC, incf]
      · simp [mkCfg, Config.mergeAB, Config.incC, incf, Function.update_of_ne hl]
    · simp [mkCfg, Config.mergeAB, Config.incC, Function.update_of_ne hk]

private theorem mkCfg_killA {K : ℕ} (i j : Fin K) (na nb nc : ℕ) :
    (mkCfg i j na nb (nc + 1)).killA i j = mkCfg i j na (nb + 1) nc := by
  ext k l
  · simp [mkCfg, Config.killA]
  · simp [mkCfg, Config.killA, incf]
  · by_cases hk : k = i
    · subst hk
      by_cases hl : l = j
      · subst hl; simp [mkCfg, Config.killA, Config.decC, decf]
      · simp [mkCfg, Config.killA, Config.decC, decf, Function.update_of_ne hl]
    · simp [mkCfg, Config.killA, Config.decC, Function.update_of_ne hk]

private theorem mkCfg_killB {K : ℕ} (i j : Fin K) (na nb nc : ℕ) :
    (mkCfg i j na nb (nc + 1)).killB i j = mkCfg i j (na + 1) nb nc := by
  ext k l
  · simp [mkCfg, Config.killB, incf]
  · simp [mkCfg, Config.killB]
  · by_cases hk : k = i
    · subst hk
      by_cases hl : l = j
      · subst hl; simp [mkCfg, Config.killB, Config.decC, decf]
      · simp [mkCfg, Config.killB, Config.decC, decf, Function.update_of_ne hl]
    · simp [mkCfg, Config.killB, Config.decC, Function.update_of_ne hk]

private theorem mkCfg_split {K : ℕ} (i j : Fin K) (na nb nc : ℕ) :
    (mkCfg i j na nb (nc + 1)).split i j = mkCfg i j (na + 1) (nb + 1) nc := by
  ext k l
  · simp [mkCfg, Config.split, incf]
  · simp [mkCfg, Config.split, incf]
  · by_cases hk : k = i
    · subst hk
      by_cases hl : l = j
      · subst hl; simp [mkCfg, Config.split, Config.decC, decf]
      · simp [mkCfg, Config.split, Config.decC, decf, Function.update_of_ne hl]
    · simp [mkCfg, Config.split, Config.decC, Function.update_of_ne hk]

private theorem rhs_mkCfg {K : ℕ} (ρ x : ℝ) (q : Config K K → ℝ) (i j : Fin K)
    (na nb nc : ℕ) :
    rhs 1 1 ρ (fun _ : Fin K => x) (fun _ : Fin K => x) q (mkCfg i j na nb nc) =
      (((na * (na - 1 + 2 * nc) : ℕ) : ℝ) * q ((mkCfg i j na nb nc).dropA i)) +
      (((nb * (nb - 1 + 2 * nc) : ℕ) : ℝ) * q ((mkCfg i j na nb nc).dropB j)) +
      (((nc * (nc - 1) : ℕ) : ℝ) * q ((mkCfg i j na nb nc).dropC i j)) +
      (((2 * (na * nb) : ℕ) : ℝ) * q ((mkCfg i j na nb nc).mergeAB i j)) +
      x * ((na : ℝ) * q ((mkCfg i j na nb nc).dropA i) +
        (nc : ℝ) * q ((mkCfg i j na nb nc).killA i j)) +
      x * ((nb : ℝ) * q ((mkCfg i j na nb nc).dropB j) +
        (nc : ℝ) * q ((mkCfg i j na nb nc).killB i j)) +
      ρ * ((nc : ℝ) * q ((mkCfg i j na nb nc).split i j)) := by
  unfold rhs
  have hA : ∑ k : Fin K, (((mkCfg i j na nb nc).coalA k : ℕ) : ℝ) *
      q ((mkCfg i j na nb nc).dropA k) =
      ((na * (na - 1 + 2 * nc) : ℕ) : ℝ) * q ((mkCfg i j na nb nc).dropA i) := by
    rw [Finset.sum_eq_single i]
    · rw [Config.coalA, mkCfg_cRow]
      simp [mkCfg]
    · intro k _ hk; simp [Config.coalA, mkCfg, Function.update_of_ne hk]
    · simp
  have hB : ∑ l : Fin K, (((mkCfg i j na nb nc).coalB l : ℕ) : ℝ) *
      q ((mkCfg i j na nb nc).dropB l) =
      ((nb * (nb - 1 + 2 * nc) : ℕ) : ℝ) * q ((mkCfg i j na nb nc).dropB j) := by
    rw [Finset.sum_eq_single j]
    · rw [Config.coalB, mkCfg_cCol]
      simp [mkCfg]
    · intro l _ hl; simp [Config.coalB, mkCfg, Function.update_of_ne hl]
    · simp
  have hC : ∑ k : Fin K, ∑ l : Fin K, (((mkCfg i j na nb nc).coalC k l : ℕ) : ℝ) *
      q ((mkCfg i j na nb nc).dropC k l) =
      ((nc * (nc - 1) : ℕ) : ℝ) * q ((mkCfg i j na nb nc).dropC i j) := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [Config.coalC, mkCfg]
      · intro l _ hl; simp [Config.coalC, mkCfg, Function.update_of_ne hl]
      · simp
    · intro k _ hk
      refine Finset.sum_eq_zero fun l _ => ?_
      simp [Config.coalC, mkCfg, Function.update_of_ne hk]
    · simp
  have hAB : ∑ k : Fin K, ∑ l : Fin K, (((mkCfg i j na nb nc).coalAB k l : ℕ) : ℝ) *
      q ((mkCfg i j na nb nc).mergeAB k l) =
      ((2 * (na * nb) : ℕ) : ℝ) * q ((mkCfg i j na nb nc).mergeAB i j) := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [Config.coalAB, mkCfg]
      · intro l _ hl; simp [Config.coalAB, mkCfg, Function.update_of_ne hl]
      · simp
    · intro k _ hk
      refine Finset.sum_eq_zero fun l _ => ?_
      simp [Config.coalAB, mkCfg, Function.update_of_ne hk]
    · simp
  have hMA : ∑ k : Fin K, x * ((((mkCfg i j na nb nc).a k : ℕ) : ℝ) *
        q ((mkCfg i j na nb nc).dropA k) +
      ∑ l : Fin K, (((mkCfg i j na nb nc).c k l : ℕ) : ℝ) *
        q ((mkCfg i j na nb nc).killA k l)) =
      x * ((na : ℝ) * q ((mkCfg i j na nb nc).dropA i) +
        (nc : ℝ) * q ((mkCfg i j na nb nc).killA i j)) := by
    rw [Finset.sum_eq_single i]
    · congr 1; congr 1
      · simp [mkCfg]
      · rw [Finset.sum_eq_single j]
        · simp [mkCfg]
        · intro l _ hl; simp [mkCfg, Function.update_of_ne hl]
        · simp
    · intro k _ hk
      simp [mkCfg, Function.update_of_ne hk]
    · simp
  have hMB : ∑ l : Fin K, x * ((((mkCfg i j na nb nc).b l : ℕ) : ℝ) *
        q ((mkCfg i j na nb nc).dropB l) +
      ∑ k : Fin K, (((mkCfg i j na nb nc).c k l : ℕ) : ℝ) *
        q ((mkCfg i j na nb nc).killB k l)) =
      x * ((nb : ℝ) * q ((mkCfg i j na nb nc).dropB j) +
        (nc : ℝ) * q ((mkCfg i j na nb nc).killB i j)) := by
    rw [Finset.sum_eq_single j]
    · congr 1; congr 1
      · simp [mkCfg]
      · rw [Finset.sum_eq_single i]
        · simp [mkCfg]
        · intro k _ hk; simp [mkCfg, Function.update_of_ne hk]
        · simp
    · intro l _ hl
      have hc0 : ∑ k : Fin K, (((mkCfg i j na nb nc).c k l : ℕ) : ℝ) *
          q ((mkCfg i j na nb nc).killB k l) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          by_cases hk : k = i
          · subst hk; simp [mkCfg, Function.update_of_ne hl]
          · simp [mkCfg, Function.update_of_ne hk]
      rw [hc0]
      simp [mkCfg, Function.update_of_ne hl]
    · simp
  have hS : ∑ k : Fin K, ∑ l : Fin K, (((mkCfg i j na nb nc).c k l : ℕ) : ℝ) *
      q ((mkCfg i j na nb nc).split k l) =
      (nc : ℝ) * q ((mkCfg i j na nb nc).split i j) := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [mkCfg]
      · intro l _ hl; simp [mkCfg, Function.update_of_ne hl]
      · simp
    · intro k _ hk
      refine Finset.sum_eq_zero fun l _ => ?_
      simp [mkCfg, Function.update_of_ne hk]
    · simp
  rw [hA, hB, hC, hAB, hMA, hMB, hS]
  ring

/-- Exact closed form of `q (2 e_C(i, j))` for any solution of the neutral two-locus recursion
at `θ_A = θ_B = 1`, `ρ ≥ 0`, and uniform mutation weights `π_A = π_B = const x`. -/
theorem isSolution_twoC_unit_eq {K : ℕ} {ρ x : ℝ} (hρ : 0 ≤ ρ)
    {q : Config K K → ℝ}
    (hq : IsSolution 1 1 ρ (fun _ : Fin K => x) (fun _ : Fin K => x) q) (i j : Fin K) :
    q (mkCfg i j 0 0 2) =
      x ^ 2 * (4 * (ρ + 20) * (1 + x + x ^ 2) + ρ * (ρ + 16) * (1 + x) ^ 2) /
        (4 * (ρ + 4) * (ρ + 15)) := by
  have heA : q (mkCfg i j 1 0 0) = x := by rw [mkCfg_eA]; exact hq.bdryA i
  have heB : q (mkCfg i j 0 1 0) = x := by rw [mkCfg_eB]; exact hq.bdryB j
  have heC : q (mkCfg i j 0 0 1) = x * x := by rw [mkCfg_eC]; exact hq.bdryC i j
  have h2A : q (mkCfg i j 2 0 0) = x * (x + 1) / 2 := by
    rw [hq.eq_qOne_of_nB one_pos (mkCfg i j 2 0 0) (by simp [mkCfg_nB])]
    rw [qOne, show (∑ k : Fin K, (mkCfg i j 2 0 0).a k) = 2 from mkCfg_sumA i j 2 0 0]
    have hp : (∏ k : Fin K, rising (1 * x) ((mkCfg i j 2 0 0).a k)) = x * (x + 1) := by
      rw [Finset.prod_eq_single i]
      · simp [mkCfg, rising, Finset.prod_range_succ]
      · intro k _ hk; simp [mkCfg, Function.update_of_ne hk, rising]
      · simp
    rw [hp]
    norm_num [rising, Finset.prod_range_succ]
  have h2B : q (mkCfg i j 0 2 0) = x * (x + 1) / 2 := by
    rw [hq.eq_qOne_of_nA one_pos (mkCfg i j 0 2 0) (by simp [mkCfg_nA])]
    rw [qOne, show (∑ l : Fin K, (mkCfg i j 0 2 0).b l) = 2 from mkCfg_sumB i j 0 2 0]
    have hp : (∏ l : Fin K, rising (1 * x) ((mkCfg i j 0 2 0).b l)) = x * (x + 1) := by
      rw [Finset.prod_eq_single j]
      · simp [mkCfg, rising, Finset.prod_range_succ]
      · intro l _ hl; simp [mkCfg, Function.update_of_ne hl, rising]
      · simp
    rw [hp]
    norm_num [rising, Finset.prod_range_succ]
  have hAB : q (mkCfg i j 1 1 0) = x ^ 2 := by
    have hrec := hq.recursion (mkCfg i j 1 1 0) (by simp [mkCfg_n])
    rw [LinearAlgebra.Recursion.diag, mkCfg_n, mkCfg_nA, mkCfg_nB, mkCfg_t, rhs_mkCfg,
      mkCfg_dropA, mkCfg_dropB, mkCfg_mergeAB, heA, heB, heC] at hrec
    norm_num at hrec
    linarith
  have hCB_A2B : q (mkCfg i j 0 1 1) = x ^ 2 * (x + 1) / 2 ∧
      q (mkCfg i j 1 2 0) = x ^ 2 * (x + 1) / 2 := by
    have hr1 := hq.recursion (mkCfg i j 0 1 1) (by simp [mkCfg_n])
    have hr2 := hq.recursion (mkCfg i j 1 2 0) (by simp [mkCfg_n])
    rw [LinearAlgebra.Recursion.diag, mkCfg_n, mkCfg_nA, mkCfg_nB, mkCfg_t, rhs_mkCfg,
      mkCfg_dropB, mkCfg_killA, mkCfg_killB, mkCfg_split, heC, h2B, hAB] at hr1
    rw [LinearAlgebra.Recursion.diag, mkCfg_n, mkCfg_nA, mkCfg_nB, mkCfg_t, rhs_mkCfg,
      mkCfg_dropA, mkCfg_dropB, mkCfg_mergeAB, h2B, hAB] at hr2
    norm_num at hr1 hr2
    have hden : 45 + 5 * ρ ≠ 0 := by linarith
    have hu : q (mkCfg i j 0 1 1) = x ^ 2 * (x + 1) / 2 := by
      apply mul_left_cancel₀ hden
      linear_combination 9 * hr1 + ρ * hr2
    have hv : q (mkCfg i j 1 2 0) = x ^ 2 * (x + 1) / 2 := by
      rw [hu] at hr2
      linarith
    exact ⟨hu, hv⟩
  have hCA_2AB : q (mkCfg i j 1 0 1) = x ^ 2 * (x + 1) / 2 ∧
      q (mkCfg i j 2 1 0) = x ^ 2 * (x + 1) / 2 := by
    have hr1 := hq.recursion (mkCfg i j 1 0 1) (by simp [mkCfg_n])
    have hr2 := hq.recursion (mkCfg i j 2 1 0) (by simp [mkCfg_n])
    rw [LinearAlgebra.Recursion.diag, mkCfg_n, mkCfg_nA, mkCfg_nB, mkCfg_t, rhs_mkCfg,
      mkCfg_dropA, mkCfg_killA, mkCfg_killB, mkCfg_split, heC, h2A, hAB] at hr1
    rw [LinearAlgebra.Recursion.diag, mkCfg_n, mkCfg_nA, mkCfg_nB, mkCfg_t, rhs_mkCfg,
      mkCfg_dropA, mkCfg_dropB, mkCfg_mergeAB, h2A, hAB] at hr2
    norm_num at hr1 hr2
    have hden : 45 + 5 * ρ ≠ 0 := by linarith
    have hu : q (mkCfg i j 1 0 1) = x ^ 2 * (x + 1) / 2 := by
      apply mul_left_cancel₀ hden
      linear_combination 9 * hr1 + ρ * hr2
    have hv : q (mkCfg i j 2 1 0) = x ^ 2 * (x + 1) / 2 := by
      rw [hu] at hr2
      linarith
    exact ⟨hu, hv⟩
  have eqA := hq.recursion (mkCfg i j 0 0 2) (by simp [mkCfg_n])
  have eqB := hq.recursion (mkCfg i j 1 1 1) (by simp [mkCfg_n])
  have eqC := hq.recursion (mkCfg i j 2 2 0) (by simp [mkCfg_n])
  rw [LinearAlgebra.Recursion.diag, mkCfg_n, mkCfg_nA, mkCfg_nB, mkCfg_t, rhs_mkCfg,
    mkCfg_dropC, mkCfg_killA, mkCfg_killB, mkCfg_split, heC, hCB_A2B.1, hCA_2AB.1] at eqA
  rw [LinearAlgebra.Recursion.diag, mkCfg_n, mkCfg_nA, mkCfg_nB, mkCfg_t, rhs_mkCfg,
    mkCfg_dropA, mkCfg_dropB, mkCfg_mergeAB, mkCfg_killA, mkCfg_killB, mkCfg_split,
    hCB_A2B.1, hCB_A2B.2, hCA_2AB.1, hCA_2AB.2] at eqB
  rw [LinearAlgebra.Recursion.diag, mkCfg_n, mkCfg_nA, mkCfg_nB, mkCfg_t, rhs_mkCfg,
    mkCfg_dropA, mkCfg_dropB, mkCfg_mergeAB, hCB_A2B.2, hCA_2AB.2] at eqC
  norm_num at eqA eqB eqC
  have hD : 4 * (ρ + 4) * (ρ + 15) ≠ 0 := by positivity
  rw [eq_div_iff hD]
  linear_combination 2 * (20 + ρ) * eqA + 8 * ρ * eqB + (ρ ^ 2 / 2) * eqC

/-- Exact finite-`K` stationary haplotype pair agreement for the neutral `K × K`-type recombining
Fleming–Viot diffusion at `θ_A = θ_B = 1`, `ρ ≥ 0`. -/
theorem fvTwoLocusHaplotypePair_unit_eq {K : ℕ} (hK : 0 < K) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {ν : Measure (gameteSimplex K K)}
    (hν : IsStationaryLaw 1 1 ρ (uniformMutationPi K) (uniformMutationPi K) ⟨0, hK⟩ 0 ν) :
    fvTwoLocusHaplotypePair ν =
      (4 * (ρ + 20) * (1 + (1 : ℝ) / K + ((1 : ℝ) / K) ^ 2) +
        ρ * (ρ + 16) * (1 + (1 : ℝ) / K) ^ 2) /
      (4 * (ρ + 4) * (ρ + 15)) := by
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hD : 4 * (ρ + 4) * (ρ + 15) ≠ 0 := by positivity
  have hterm : ∀ i j : Fin K,
      (∫ x, (x : Fin K × Fin K → ℝ) (i, j) ^ 2 ∂ν) =
        ((1 : ℝ) / K) ^ 2 *
          (4 * (ρ + 20) * (1 + (1 : ℝ) / K + ((1 : ℝ) / K) ^ 2) +
            ρ * (ρ + 16) * (1 + (1 : ℝ) / K) ^ 2) /
          (4 * (ρ + 4) * (ρ + 15)) := by
    intro i j
    have hmon : ∀ x : gameteSimplex K K,
        (x : Fin K × Fin K → ℝ) (i, j) ^ 2 =
          eval (x : Fin K × Fin K → ℝ) (sampleMonomial (mkCfg i j 0 0 2)) := by
      intro x
      have hA : eval (x : Fin K × Fin K → ℝ) (partA (mkCfg i j 0 0 2)) = 1 := by
        simp [partA, mkCfg]
      have hB : eval (x : Fin K × Fin K → ℝ) (partB (mkCfg i j 0 0 2)) = 1 := by
        simp [partB, mkCfg]
      have hC : eval (x : Fin K × Fin K → ℝ) (partC (mkCfg i j 0 0 2)) =
          (x : Fin K × Fin K → ℝ) (i, j) ^ 2 := by
        simp only [partC, mkCfg, map_prod, map_pow, eval_X]
        rw [Finset.prod_eq_single i]
        · rw [Finset.prod_eq_single j]
          · simp
          · intro l _ hl; simp [Function.update_of_ne hl]
          · simp
        · intro k _ hk
          refine Finset.prod_eq_one fun l _ => ?_
          simp [Function.update_of_ne hk]
        · simp
      rw [sampleMonomial, map_mul, map_mul, hA, hB, hC, one_mul, one_mul]
    have hmom : (∫ x, (x : Fin K × Fin K → ℝ) (i, j) ^ 2 ∂ν) =
        Coalescent.samplingMoment ν (mkCfg i j 0 0 2) := by
      unfold Coalescent.samplingMoment
      exact integral_congr_ae (Filter.Eventually.of_forall hmon)
    rw [hmom, hν.samplingMoment_eq_q one_pos one_pos hρ (sum_uniformMutationPi hK)
      (sum_uniformMutationPi hK)]
    unfold uniformMutationPi
    exact isSolution_twoC_unit_eq hρ (q_isSolution one_pos one_pos hρ) i j
  unfold fvTwoLocusHaplotypePair
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hKr, hD]

/-- Infinite-alleles (`K → ∞`) limit of the stationary two-locus Fleming–Viot haplotype pair
agreement probability at `θ_A = θ_B = 1` equals `(ρ² + 20ρ + 80) / (4(ρ + 4)(ρ + 15))`. -/
theorem tendsto_fvTwoLocusHaplotypePair_unit {ρ : ℝ} (hρ : 0 ≤ ρ)
    (ν : ∀ K : ℕ, 0 < K → Measure (gameteSimplex K K))
    (hν : ∀ (K : ℕ) (hK : 0 < K),
      IsStationaryLaw 1 1 ρ (uniformMutationPi K) (uniformMutationPi K) ⟨0, hK⟩ 0 (ν K hK)) :
    Tendsto (fun K : ℕ => if hK : 0 < K then fvTwoLocusHaplotypePair (ν K hK) else 0)
      atTop (𝓝 (fvTwoLocusHaplotypePairLimit ρ)) := by
  have hinv : Tendsto (fun K : ℕ => (1 : ℝ) / (K : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlim : Tendsto (fun K : ℕ =>
      (4 * (ρ + 20) * (1 + (1 : ℝ) / K + ((1 : ℝ) / K) ^ 2) +
        ρ * (ρ + 16) * (1 + (1 : ℝ) / K) ^ 2) /
      (4 * (ρ + 4) * (ρ + 15)))
      atTop (𝓝 (fvTwoLocusHaplotypePairLimit ρ)) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).add (hinv.pow 2)
    have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).pow 2
    have hnum := (tendsto_const_nhds (x := 4 * (ρ + 20)).mul h1).add
      (tendsto_const_nhds (x := ρ * (ρ + 16)).mul h2)
    convert hnum.div_const (4 * (ρ + 4) * (ρ + 15)) using 2
    unfold fvTwoLocusHaplotypePairLimit
    ring
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hKpos : 0 < K := hK
  rw [dite_eq_left hKpos, fvTwoLocusHaplotypePair_unit_eq hKpos hρ (hν K hKpos)]

/-- Exact defect relative to one-locus `Ewens(θ_A + θ_B) = Ewens(2)` (which predicts `1/3`). -/
theorem fvTwoLocusHaplotypePairLimit_sub_esf {ρ : ℝ} (hρ : 0 ≤ ρ) :
    fvTwoLocusHaplotypePairLimit ρ - 1 / 3 =
      -(ρ * (ρ + 16)) / (12 * (ρ + 4) * (ρ + 15)) := by
  unfold fvTwoLocusHaplotypePairLimit
  have h1 : ρ + 4 ≠ 0 := by linarith
  have h2 : ρ + 15 ≠ 0 := by linarith
  field_simp [h1, h2]
  ring

theorem fvTwoLocusHaplotypePairLimit_lt_esf {ρ : ℝ} (hρ : 0 < ρ) :
    fvTwoLocusHaplotypePairLimit ρ < 1 / 3 := by
  have h := fvTwoLocusHaplotypePairLimit_sub_esf hρ.le
  have hneg : -(ρ * (ρ + 16)) / (12 * (ρ + 4) * (ρ + 15)) < 0 := by
    rw [neg_div]
    exact neg_lt_zero.mpr (by positivity)
  linarith

/-- Exact rational values for `ρ = 0, 1, 2, 3, 4, 5, 6` at `θ_A = θ_B = 1`. -/
theorem fvTwoLocusHaplotypePairLimit_values :
    fvTwoLocusHaplotypePairLimit 0 = 1 / 3 ∧
      fvTwoLocusHaplotypePairLimit 1 = 101 / 320 ∧
      fvTwoLocusHaplotypePairLimit 2 = 31 / 102 ∧
      fvTwoLocusHaplotypePairLimit 3 = 149 / 504 ∧
      fvTwoLocusHaplotypePairLimit 4 = 11 / 38 ∧
      fvTwoLocusHaplotypePairLimit 5 = 41 / 144 ∧
      fvTwoLocusHaplotypePairLimit 6 = 59 / 210 := by
  unfold fvTwoLocusHaplotypePairLimit
  norm_num

/-- **Main refutation theorem (Ewens sampling formula for multilocus Fleming–Viot)**:
For every positive recombination rate `ρ > 0` (and specifically at the witness `ρ = 2`,
where `h_A(2) = 31/102`), there exists a family of stationary continuous-time two-locus
`K × K`-type Fleming–Viot diffusion processes `(ν_K, P_K)` with unique equilibrium laws `ν_K`
whose infinite-alleles (`K → ∞`) haplotype pair agreement probability converges to
`h_A(ρ) = (ρ² + 20ρ + 80) / (4(ρ + 4)(ρ + 15)) < 1/3 = esf (1 + 1) (indiscrete 2)`, refuting
that the joint haplotype partition follows `Ewens(θ_A + θ_B)` — while both one-locus marginals
remain `Ewens(1)` for all `ρ ≥ 0` and all sample sizes `n`. -/
theorem flemingViot_multilocus_ewens_refutation :
    (∀ ρ : ℝ, 0 < ρ →
      ∃ (ν : ∀ K : ℕ, 0 < K → Measure (gameteSimplex K K))
        (P : ∀ K : ℕ, 0 < K → Measure C(ℝ≥0, Fin K × Fin K → ℝ)),
        (∀ (K : ℕ) (hK : 0 < K),
          IsProcessStationary 1 1 ρ (uniformMutationPi K) (uniformMutationPi K) ⟨0, hK⟩ 0
            (ν K hK) (P K hK) ∧
          (∀ ν', IsStationaryLaw 1 1 ρ (uniformMutationPi K) (uniformMutationPi K) ⟨0, hK⟩ 0 ν' →
            ν' = ν K hK)) ∧
        Tendsto (fun K : ℕ => if hK : 0 < K then fvTwoLocusHaplotypePair (ν K hK) else 0)
          atTop (𝓝 (fvTwoLocusHaplotypePairLimit ρ)) ∧
        fvTwoLocusHaplotypePairLimit ρ ≠ esf (1 + 1 : ℝ) (Nat.Partition.indiscrete 2)) ∧
    fvTwoLocusHaplotypePairLimit 2 = 31 / 102 ∧
    esf (1 + 1 : ℝ) (Nat.Partition.indiscrete 2) = 1 / 3 ∧
    (∀ (n : ℕ) (ρ : ℝ), 0 ≤ ρ → ∀ p : Nat.Partition n,
      (∑ ζA : Blocks n, if ζA.val.map Finset.card = p.parts then
          ∑ ζB : Blocks n, esfKernel (1 : ℝ) 1 ρ ζA ζB else 0) = esf 1 p ∧
      (∑ ζB : Blocks n, if ζB.val.map Finset.card = p.parts then
          margB (1 : ℝ) 1 ρ ζB else 0) = esf 1 p) := by
  have hesf2 : esf (1 + 1 : ℝ) (Nat.Partition.indiscrete 2) = 1 / 3 := by
    unfold esf Rhone.Combinatorics.partWeight
    rw [Nat.Partition.indiscrete_parts (by decide)]
    simp only [Multiset.card_singleton, Multiset.prod_singleton, Multiset.toFinset_singleton,
      Finset.prod_singleton, Multiset.count_singleton_self, ascPochhammer_succ_eval,
      ascPochhammer_zero, Polynomial.eval_one]
    norm_num
  refine ⟨fun ρ hρ => ?_, fvTwoLocusHaplotypePairLimit_values.2.2.1, hesf2,
    fun n ρ hρ p => ⟨sum_esfKernel_blockType_eq_esf one_pos one_pos hρ p,
      sum_margB_blockType_eq_esf one_pos one_pos hρ p⟩⟩
  choose ν P hP using fun K hK => existsUnique_fvTwoLocusStationaryLaw hK one_pos one_pos hρ.le
  refine ⟨ν, P, fun K hK => ⟨(hP K hK).1, (hP K hK).2.2⟩,
    tendsto_fvTwoLocusHaplotypePair_unit hρ.le ν (fun K hK => (hP K hK).2.1), ?_⟩
  rw [hesf2]
  exact (fvTwoLocusHaplotypePairLimit_lt_esf hρ).ne

end ExactFiniteKRecursion

end Rhone.Probability.FlemingViotMultilocusEwens
