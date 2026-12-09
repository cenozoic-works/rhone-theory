/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SamplingFormulas.WrightFisherKAlleleEwens
public import Rhone.Coalescent.EsfPair.Final

/-!
# Refutation of joint-haplotype Ewens sampling for the two-locus Wright–Fisher diffusion

For every `K ≥ 1` and recombination rate `ρ ≥ 0`, the neutral two-locus `K × K`-allele
Wright–Fisher diffusion with uniform parent-independent mutation (`θ_A = θ_B = 1`,
`π_A = π_B = 1/K`, pair coalescence rate `1`, per-locus mutation `1/2`, recombination split rate
`ρ/2` on the coalescent clock) admits a stationary continuous-time path process and a unique
stationary probability measure `ν_K` on `gameteSimplex K K`.

From `IsStationaryLaw.samplingMoment_eq_q` and the exact two-locus recursion `IsSolution`, we prove
that the stationary haplotype pair agreement probability `H_K(ρ) = ∑_{i,j} E_{ν_K}[x_{ij}²]` has
the exact finite-`K` closed form
  `H_K(ρ) = (4(ρ + 20)(1 + 1/K + 1/K²) + ρ(ρ + 16)(1 + 1/K)²) / (4(ρ + 4)(ρ + 15))`
and converges as `K → ∞` to
  `h_A(ρ) = (ρ² + 20ρ + 80) / (4(ρ + 4)(ρ + 15))`.
For every `ρ > 0`, `h_A(ρ) - 1/3 = -ρ(ρ + 16) / (12(ρ + 4)(ρ + 15)) < 0`, so the joint haplotype
law strictly disagrees with one-locus `Ewens(θ_A + θ_B) = Ewens(2)` (which predicts `1/3`), even
though each one-locus marginal is exactly `Ewens(1)` for every `ρ ≥ 0`. At the witness
`ρ = 2`, `h_A(2) = 31/102 ≠ 1/3`.

Source: durrett2008, sec. 3.1.1, pp. 83–85; sec. 1.3.1, Thm 1.11, pp. 18–19;
ewens1972, eqs. (29)–(30).
-/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Finset Filter Topology MvPolynomial
open Rhone.LinearAlgebra.Recursion Rhone.Coalescent Rhone.Coalescent.EsfPair
open Rhone.Probability Rhone.Statistics
open scoped NNReal

/-- Stationary haplotype pair agreement probability `∑_{i,j} E_ν[x_{i,j}²]` of a `K × K`-allele
two-locus simplex law `ν`. -/
noncomputable def twoLocusHaplotypePairAgreement {K : ℕ} (ν : Measure (gameteSimplex K K)) : ℝ :=
  ∑ i : Fin K, ∑ j : Fin K, ∫ x, (x : Fin K × Fin K → ℝ) (i, j) ^ 2 ∂ν

/-- Limiting (`K → ∞`) haplotype pair agreement probability at `θ_A = θ_B = 1` as a function of
recombination rate `ρ ≥ 0`: `(ρ² + 20ρ + 80) / (4(ρ + 4)(ρ + 15))`. -/
noncomputable def twoLocusHaplotypePairLimit (ρ : ℝ) : ℝ :=
  (ρ ^ 2 + 20 * ρ + 80) / (4 * (ρ + 4) * (ρ + 15))

/-- Existence of a stationary continuous-time path process and uniqueness of the stationary
probability law for the neutral `K × K`-allele recombining Wright–Fisher diffusion with uniform
PIM at `θ_A > 0, θ_B > 0, ρ ≥ 0`. -/
theorem existsUnique_twoLocusUniformStationaryLaw {K : ℕ} (hK : 0 < K)
    {θA θB ρ : ℝ} (hθA : 0 < θA) (hθB : 0 < θB) (hρ : 0 ≤ ρ) :
    ∃ (ν : Measure (gameteSimplex K K)) (P : Measure C(ℝ≥0, Fin K × Fin K → ℝ)),
      IsProcessStationary θA θB ρ (kAlleleUniformPi K) (kAlleleUniformPi K) ⟨0, hK⟩ 0 ν P ∧
      IsStationaryLaw θA θB ρ (kAlleleUniformPi K) (kAlleleUniformPi K) ⟨0, hK⟩ 0 ν ∧
      ∀ ν', IsStationaryLaw θA θB ρ (kAlleleUniformPi K) (kAlleleUniformPi K) ⟨0, hK⟩ 0 ν' →
        ν' = ν := by
  obtain ⟨ν, P, hP⟩ := Coalescent.exists_isProcessStationary hθA.le hθB.le hρ
    (kAlleleUniformPi_nonneg K) (kAlleleUniformPi_nonneg K)
    (sum_kAlleleUniformPi hK) (sum_kAlleleUniformPi hK) ⟨0, hK⟩ 0
  refine ⟨ν, P, hP, hP.isStationaryLaw, fun ν' hν' => ?_⟩
  exact hν'.eq_of_zero hθA hθB hρ (sum_kAlleleUniformPi hK) (sum_kAlleleUniformPi hK)
    hP.isStationaryLaw

section ExactFiniteKRecursion

private theorem incf_update_zero {α : Type*} [DecidableEq α] (i : α) (n : ℕ) :
    incf (Function.update (fun _ : α => (0 : ℕ)) i n) i =
      Function.update (fun _ => 0) i (n + 1) := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [incf]
  · simp [incf, Function.update_of_ne hk]

private theorem decf_update_zero {α : Type*} [DecidableEq α] (i : α) (n : ℕ) :
    decf (Function.update (fun _ : α => (0 : ℕ)) i n) i =
      Function.update (fun _ => 0) i (n - 1) := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [decf]
  · simp [decf, Function.update_of_ne hk]

private theorem incC_update_zero {K : ℕ} (i j : Fin K) (n : ℕ) :
    Config.incC (Function.update (fun _ _ : Fin K => (0 : ℕ)) i
        (Function.update (fun _ => 0) j n)) i j =
      Function.update (fun _ _ => 0) i (Function.update (fun _ => 0) j (n + 1)) := by
  funext k l
  by_cases hk : k = i
  · subst hk
    by_cases hl : l = j
    · subst hl; simp [Config.incC, incf]
    · simp [Config.incC, incf, Function.update_of_ne hl]
  · simp [Config.incC, Function.update_of_ne hk]

private theorem decC_update_zero {K : ℕ} (i j : Fin K) (n : ℕ) :
    Config.decC (Function.update (fun _ _ : Fin K => (0 : ℕ)) i
        (Function.update (fun _ => 0) j n)) i j =
      Function.update (fun _ _ => 0) i (Function.update (fun _ => 0) j (n - 1)) := by
  funext k l
  by_cases hk : k = i
  · subst hk
    by_cases hl : l = j
    · subst hl; simp [Config.decC, decf]
    · simp [Config.decC, decf, Function.update_of_ne hl]
  · simp [Config.decC, Function.update_of_ne hk]

/-- Single-haplotype two-locus sample configuration with `na` locus-A lineages of type `i`, `nb`
locus-B lineages of type `j`, and `nc` linked lineages of haplotype `(i, j)`. -/
def mkCfg {K : ℕ} (i j : Fin K) (na nb nc : ℕ) : Config K K where
  a := Function.update (fun _ => 0) i na
  b := Function.update (fun _ => 0) j nb
  c := Function.update (fun _ _ => 0) i (Function.update (fun _ => 0) j nc)

private theorem mkCfg_sumA {K : ℕ} (i j : Fin K) (na nb nc : ℕ) :
    (mkCfg i j na nb nc).sumA = na := by
  simp [mkCfg, Config.sumA, sum_update]

private theorem mkCfg_sumB {K : ℕ} (i j : Fin K) (na nb nc : ℕ) :
    (mkCfg i j na nb nc).sumB = nb := by
  simp [mkCfg, Config.sumB, sum_update]

private theorem mkCfg_cRow {K : ℕ} (i j : Fin K) (na nb nc : ℕ) (k : Fin K) :
    (mkCfg i j na nb nc).cRow k = if k = i then nc else 0 := by
  by_cases hk : k = i
  · subst hk; simp [mkCfg, Config.cRow, sum_update]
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
  simp [Config.t_eq_sum_cRow, mkCfg_cRow]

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
  refine Config.ext ?_ ?_ ?_
  · simp [mkCfg, Config.eA, incf]
  · simp [mkCfg, Config.eA]
  · funext k l
    simp [mkCfg, Config.eA]

private theorem mkCfg_eB {K : ℕ} (i j : Fin K) : mkCfg i j 0 1 0 = Config.eB j := by
  refine Config.ext ?_ ?_ ?_
  · simp [mkCfg, Config.eB]
  · simp [mkCfg, Config.eB, incf]
  · funext k l
    simp [mkCfg, Config.eB]

private theorem mkCfg_eC {K : ℕ} (i j : Fin K) : mkCfg i j 0 0 1 = Config.eC i j := by
  refine Config.ext ?_ ?_ ?_
  · simp [mkCfg, Config.eC]
  · simp [mkCfg, Config.eC]
  · funext k l
    by_cases hk : k = i
    · subst hk; simp [mkCfg, Config.eC, Config.incC, incf]
    · simp [mkCfg, Config.eC, Config.incC, Function.update_of_ne hk]

private theorem mkCfg_dropA {K : ℕ} (i j : Fin K) (na nb nc : ℕ) :
    (mkCfg i j na nb nc).dropA i = mkCfg i j (na - 1) nb nc :=
  Config.ext (decf_update_zero i na) rfl rfl

private theorem mkCfg_dropB {K : ℕ} (i j : Fin K) (na nb nc : ℕ) :
    (mkCfg i j na nb nc).dropB j = mkCfg i j na (nb - 1) nc :=
  Config.ext rfl (decf_update_zero j nb) rfl

private theorem mkCfg_dropC {K : ℕ} (i j : Fin K) (na nb nc : ℕ) :
    (mkCfg i j na nb nc).dropC i j = mkCfg i j na nb (nc - 1) :=
  Config.ext rfl rfl (decC_update_zero i j nc)

private theorem mkCfg_mergeAB {K : ℕ} (i j : Fin K) (na nb nc : ℕ) :
    (mkCfg i j na nb nc).mergeAB i j = mkCfg i j (na - 1) (nb - 1) (nc + 1) :=
  Config.ext (decf_update_zero i na) (decf_update_zero j nb) (incC_update_zero i j nc)

private theorem mkCfg_killA {K : ℕ} (i j : Fin K) (na nb nc : ℕ) :
    (mkCfg i j na nb nc).killA i j = mkCfg i j na (nb + 1) (nc - 1) :=
  Config.ext rfl (incf_update_zero j nb) (decC_update_zero i j nc)

private theorem mkCfg_killB {K : ℕ} (i j : Fin K) (na nb nc : ℕ) :
    (mkCfg i j na nb nc).killB i j = mkCfg i j (na + 1) nb (nc - 1) :=
  Config.ext (incf_update_zero i na) rfl (decC_update_zero i j nc)

private theorem mkCfg_split {K : ℕ} (i j : Fin K) (na nb nc : ℕ) :
    (mkCfg i j na nb nc).split i j = mkCfg i j (na + 1) (nb + 1) (nc - 1) :=
  Config.ext (incf_update_zero i na) (incf_update_zero j nb) (decC_update_zero i j nc)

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
    · congr 1
      rw [Config.coalA, mkCfg_cRow]
      simp [mkCfg]
    · intro k _ hk; simp [Config.coalA, mkCfg, Function.update_of_ne hk]
    · simp
  have hB : ∑ l : Fin K, (((mkCfg i j na nb nc).coalB l : ℕ) : ℝ) *
      q ((mkCfg i j na nb nc).dropB l) =
      ((nb * (nb - 1 + 2 * nc) : ℕ) : ℝ) * q ((mkCfg i j na nb nc).dropB j) := by
    rw [Finset.sum_eq_single j]
    · congr 1
      rw [Config.coalB, mkCfg_cCol]
      simp [mkCfg]
    · intro l _ hl; simp [Config.coalB, mkCfg, Function.update_of_ne hl]
    · simp
  have hC : ∑ k : Fin K, ∑ l : Fin K, (((mkCfg i j na nb nc).coalC k l : ℕ) : ℝ) *
      q ((mkCfg i j na nb nc).dropC k l) =
      ((nc * (nc - 1) : ℕ) : ℝ) * q ((mkCfg i j na nb nc).dropC i j) := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · congr 1
        rw [Config.coalC]
        simp [mkCfg]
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
      · congr 1
        rw [Config.coalAB]
        simp [mkCfg]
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
      · congr 1; simp [mkCfg]
      · rw [Finset.sum_eq_single j]
        · congr 1; simp [mkCfg]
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
      · congr 1; simp [mkCfg]
      · rw [Finset.sum_eq_single i]
        · congr 1; simp [mkCfg]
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
      · congr 1; simp [mkCfg]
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
  have hr2 : rising (1 : ℝ) 2 = 2 := by
    rw [rising, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
    norm_num
  have h2A : q (mkCfg i j 2 0 0) = x * (x + 1) / 2 := by
    rw [hq.eq_qOne_of_nB one_pos (mkCfg i j 2 0 0) (by simp [mkCfg_nB])]
    rw [qOne, show (∑ k : Fin K, (mkCfg i j 2 0 0).a k) = 2 from mkCfg_sumA i j 2 0 0]
    have hp : (∏ k : Fin K, rising (1 * x) ((mkCfg i j 2 0 0).a k)) = x * (x + 1) := by
      rw [Finset.prod_eq_single i]
      · simp [mkCfg, rising, Finset.prod_range_succ]
      · intro k _ hk; simp [mkCfg, Function.update_of_ne hk, rising]
      · simp
    rw [hp, hr2]
  have h2B : q (mkCfg i j 0 2 0) = x * (x + 1) / 2 := by
    rw [hq.eq_qOne_of_nA one_pos (mkCfg i j 0 2 0) (by simp [mkCfg_nA])]
    rw [qOne, show (∑ l : Fin K, (mkCfg i j 0 2 0).b l) = 2 from mkCfg_sumB i j 0 2 0]
    have hp : (∏ l : Fin K, rising (1 * x) ((mkCfg i j 0 2 0).b l)) = x * (x + 1) := by
      rw [Finset.prod_eq_single j]
      · simp [mkCfg, rising, Finset.prod_range_succ]
      · intro l _ hl; simp [mkCfg, Function.update_of_ne hl, rising]
      · simp
    rw [hp, hr2]
  -- Step 1: q(eA + eB) = x^2
  have hAB : q (mkCfg i j 1 1 0) = x ^ 2 := by
    have hrec := hq.recursion (mkCfg i j 1 1 0) (by have := mkCfg_n i j 1 1 0; omega)
    rw [LinearAlgebra.Recursion.diag, mkCfg_n, mkCfg_nA, mkCfg_nB, mkCfg_t, rhs_mkCfg,
      mkCfg_dropA, mkCfg_dropB, mkCfg_mergeAB] at hrec
    norm_num at hrec
    rw [heA, heB, heC] at hrec
    linear_combination hrec / 4
  -- Step 2: q(eC + eB) = q(eA + 2 eB) = x^2 * (x + 1) / 2
  have hCB_A2B : q (mkCfg i j 0 1 1) = x ^ 2 * (x + 1) / 2 ∧
      q (mkCfg i j 1 2 0) = x ^ 2 * (x + 1) / 2 := by
    have hr1 := hq.recursion (mkCfg i j 0 1 1) (by have := mkCfg_n i j 0 1 1; omega)
    have hr2' := hq.recursion (mkCfg i j 1 2 0) (by have := mkCfg_n i j 1 2 0; omega)
    rw [LinearAlgebra.Recursion.diag, mkCfg_n, mkCfg_nA, mkCfg_nB, mkCfg_t, rhs_mkCfg,
      mkCfg_dropB, mkCfg_killA, mkCfg_killB, mkCfg_split] at hr1
    rw [LinearAlgebra.Recursion.diag, mkCfg_n, mkCfg_nA, mkCfg_nB, mkCfg_t, rhs_mkCfg,
      mkCfg_dropA, mkCfg_dropB, mkCfg_mergeAB] at hr2'
    norm_num at hr1 hr2'
    rw [heC, h2B, hAB] at hr1
    rw [h2B, hAB] at hr2'
    have hden : 45 + 5 * ρ ≠ 0 := by linarith
    have hu : q (mkCfg i j 0 1 1) = x ^ 2 * (x + 1) / 2 := by
      apply mul_left_cancel₀ hden
      linear_combination 9 * hr1 + ρ * hr2'
    have hv : q (mkCfg i j 1 2 0) = x ^ 2 * (x + 1) / 2 := by
      rw [hu] at hr2'
      linear_combination hr2' / 9
    exact ⟨hu, hv⟩
  -- Step 3: q(eC + eA) = q(2 eA + eB) = x^2 * (x + 1) / 2
  have hCA_2AB : q (mkCfg i j 1 0 1) = x ^ 2 * (x + 1) / 2 ∧
      q (mkCfg i j 2 1 0) = x ^ 2 * (x + 1) / 2 := by
    have hr1 := hq.recursion (mkCfg i j 1 0 1) (by have := mkCfg_n i j 1 0 1; omega)
    have hr2' := hq.recursion (mkCfg i j 2 1 0) (by have := mkCfg_n i j 2 1 0; omega)
    rw [LinearAlgebra.Recursion.diag, mkCfg_n, mkCfg_nA, mkCfg_nB, mkCfg_t, rhs_mkCfg,
      mkCfg_dropA, mkCfg_killA, mkCfg_killB, mkCfg_split] at hr1
    rw [LinearAlgebra.Recursion.diag, mkCfg_n, mkCfg_nA, mkCfg_nB, mkCfg_t, rhs_mkCfg,
      mkCfg_dropA, mkCfg_dropB, mkCfg_mergeAB] at hr2'
    norm_num at hr1 hr2'
    rw [heC, h2A, hAB] at hr1
    rw [h2A, hAB] at hr2'
    have hden : 45 + 5 * ρ ≠ 0 := by linarith
    have hu : q (mkCfg i j 1 0 1) = x ^ 2 * (x + 1) / 2 := by
      apply mul_left_cancel₀ hden
      linear_combination 9 * hr1 + ρ * hr2'
    have hv : q (mkCfg i j 2 1 0) = x ^ 2 * (x + 1) / 2 := by
      rw [hu] at hr2'
      linear_combination hr2' / 9
    exact ⟨hu, hv⟩
  -- Step 4: 3x3 system for (A, B, C) = (q(2 eC), q(eC + eA + eB), q(2 eA + 2 eB))
  have eqA := hq.recursion (mkCfg i j 0 0 2) (by have := mkCfg_n i j 0 0 2; omega)
  have eqB := hq.recursion (mkCfg i j 1 1 1) (by have := mkCfg_n i j 1 1 1; omega)
  have eqC := hq.recursion (mkCfg i j 2 2 0) (by have := mkCfg_n i j 2 2 0; omega)
  rw [LinearAlgebra.Recursion.diag, mkCfg_n, mkCfg_nA, mkCfg_nB, mkCfg_t, rhs_mkCfg,
    mkCfg_dropC, mkCfg_killA, mkCfg_killB, mkCfg_split] at eqA
  rw [LinearAlgebra.Recursion.diag, mkCfg_n, mkCfg_nA, mkCfg_nB, mkCfg_t, rhs_mkCfg,
    mkCfg_dropA, mkCfg_dropB, mkCfg_mergeAB, mkCfg_killA, mkCfg_killB, mkCfg_split] at eqB
  rw [LinearAlgebra.Recursion.diag, mkCfg_n, mkCfg_nA, mkCfg_nB, mkCfg_t, rhs_mkCfg,
    mkCfg_dropA, mkCfg_dropB, mkCfg_mergeAB] at eqC
  norm_num at eqA eqB eqC
  rw [heC, hCB_A2B.1, hCA_2AB.1] at eqA
  rw [hCB_A2B.1, hCB_A2B.2, hCA_2AB.1, hCA_2AB.2] at eqB
  rw [hCB_A2B.2, hCA_2AB.2] at eqC
  have hD : 4 * (ρ + 4) * (ρ + 15) ≠ 0 := by positivity
  rw [eq_div_iff hD]
  linear_combination 2 * (20 + ρ) * eqA + 8 * ρ * eqB + (ρ ^ 2 / 2) * eqC

/-- Exact finite-`K` stationary haplotype pair agreement probability for the neutral `K × K`-allele
recombining Wright–Fisher diffusion at `θ_A = θ_B = 1`, `ρ ≥ 0`. -/
theorem twoLocusHaplotypePairAgreement_unit_eq {K : ℕ} (hK : 0 < K) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {ν : Measure (gameteSimplex K K)}
    (hν : IsStationaryLaw 1 1 ρ (kAlleleUniformPi K) (kAlleleUniformPi K) ⟨0, hK⟩ 0 ν) :
    twoLocusHaplotypePairAgreement ν =
      (4 * (ρ + 20) * (1 + (1 : ℝ) / K + ((1 : ℝ) / K) ^ 2) +
        ρ * (ρ + 16) * (1 + (1 : ℝ) / K) ^ 2) /
      (4 * (ρ + 4) * (ρ + 15)) := by
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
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
    rw [hmom, hν.samplingMoment_eq_q one_pos one_pos hρ (sum_kAlleleUniformPi hK)
      (sum_kAlleleUniformPi hK)]
    exact isSolution_twoC_unit_eq hρ
      (q_isSolution (πA := kAlleleUniformPi K) (πB := kAlleleUniformPi K) one_pos one_pos hρ) i j
  unfold twoLocusHaplotypePairAgreement
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hK2 : (K : ℝ) * ((K : ℝ) * ((1 : ℝ) / (K : ℝ)) ^ 2) = 1 := by
    rw [one_div, inv_pow, ← mul_assoc, ← sq, mul_inv_cancel₀ (pow_ne_zero 2 hKr)]
  calc (K : ℝ) * ((K : ℝ) *
        (((1 : ℝ) / K) ^ 2 *
          (4 * (ρ + 20) * (1 + (1 : ℝ) / K + ((1 : ℝ) / K) ^ 2) +
            ρ * (ρ + 16) * (1 + (1 : ℝ) / K) ^ 2) /
          (4 * (ρ + 4) * (ρ + 15))))
      = ((K : ℝ) * ((K : ℝ) * ((1 : ℝ) / (K : ℝ)) ^ 2)) *
        ((4 * (ρ + 20) * (1 + (1 : ℝ) / K + ((1 : ℝ) / K) ^ 2) +
          ρ * (ρ + 16) * (1 + (1 : ℝ) / K) ^ 2) /
          (4 * (ρ + 4) * (ρ + 15))) := by ring
    _ = _ := by rw [hK2, one_mul]

/-- Infinite-alleles (`K → ∞`) limit of the stationary two-locus Wright–Fisher diffusion's
haplotype pair agreement probability at `θ_A = θ_B = 1` equals
`(ρ² + 20ρ + 80) / (4(ρ + 4)(ρ + 15))` for every `ρ ≥ 0`. -/
theorem tendsto_twoLocusHaplotypePairAgreement_unit {ρ : ℝ} (hρ : 0 ≤ ρ)
    (ν : ∀ K : ℕ, 0 < K → Measure (gameteSimplex K K))
    (hν : ∀ (K : ℕ) (hK : 0 < K),
      IsStationaryLaw 1 1 ρ (kAlleleUniformPi K) (kAlleleUniformPi K) ⟨0, hK⟩ 0 (ν K hK)) :
    Tendsto (fun K : ℕ => if hK : 0 < K then twoLocusHaplotypePairAgreement (ν K hK) else 0)
      atTop (𝓝 (twoLocusHaplotypePairLimit ρ)) := by
  have hinv : Tendsto (fun K : ℕ => (1 : ℝ) / (K : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlim : Tendsto (fun K : ℕ =>
      (4 * (ρ + 20) * (1 + (1 : ℝ) / K + ((1 : ℝ) / K) ^ 2) +
        ρ * (ρ + 16) * (1 + (1 : ℝ) / K) ^ 2) /
      (4 * (ρ + 4) * (ρ + 15)))
      atTop (𝓝 (twoLocusHaplotypePairLimit ρ)) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).add (hinv.pow 2)
    have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).pow 2
    have hnum := (tendsto_const_nhds (x := 4 * (ρ + 20)).mul h1).add
      (tendsto_const_nhds (x := ρ * (ρ + 16)).mul h2)
    have hval :
        (4 * (ρ + 20) * (1 + 0 + 0 ^ 2) + ρ * (ρ + 16) * (1 + 0) ^ 2) /
          (4 * (ρ + 4) * (ρ + 15)) = twoLocusHaplotypePairLimit ρ := by
      unfold twoLocusHaplotypePairLimit
      ring
    rw [← hval]
    exact hnum.div_const (4 * (ρ + 4) * (ρ + 15))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hKpos : 0 < K := hK
  rw [dite_eq_left hKpos, twoLocusHaplotypePairAgreement_unit_eq hKpos hρ (hν K hKpos)]

/-- Exact defect relative to one-locus `Ewens(θ_A + θ_B) = Ewens(2)` (which predicts `1/3`):
strictly negative for every positive recombination rate `ρ > 0`. -/
theorem twoLocusHaplotypePairLimit_sub_esf {ρ : ℝ} (hρ : 0 ≤ ρ) :
    twoLocusHaplotypePairLimit ρ - 1 / 3 =
      -(ρ * (ρ + 16)) / (12 * (ρ + 4) * (ρ + 15)) := by
  unfold twoLocusHaplotypePairLimit
  have h1 : 4 * (ρ + 4) * (ρ + 15) ≠ 0 := by positivity
  have h2 : 12 * (ρ + 4) * (ρ + 15) ≠ 0 := by positivity
  rw [div_sub_div _ _ h1 (by norm_num : (3 : ℝ) ≠ 0),
    div_eq_div_iff (mul_ne_zero h1 (by norm_num)) h2]
  ring

theorem twoLocusHaplotypePairLimit_lt_esf {ρ : ℝ} (hρ : 0 < ρ) :
    twoLocusHaplotypePairLimit ρ < 1 / 3 := by
  have h := twoLocusHaplotypePairLimit_sub_esf hρ.le
  have hneg : -(ρ * (ρ + 16)) / (12 * (ρ + 4) * (ρ + 15)) < 0 := by
    rw [neg_div]
    exact neg_lt_zero.mpr (by positivity)
  linarith

/-- Exact rational values for `ρ = 0, 1, 2, 3, 4, 5, 6` at `θ_A = θ_B = 1`. -/
theorem twoLocusHaplotypePairLimit_values :
    twoLocusHaplotypePairLimit 0 = 1 / 3 ∧
      twoLocusHaplotypePairLimit 1 = 101 / 320 ∧
      twoLocusHaplotypePairLimit 2 = 31 / 102 ∧
      twoLocusHaplotypePairLimit 3 = 149 / 504 ∧
      twoLocusHaplotypePairLimit 4 = 11 / 38 ∧
      twoLocusHaplotypePairLimit 5 = 41 / 144 ∧
      twoLocusHaplotypePairLimit 6 = 59 / 210 := by
  unfold twoLocusHaplotypePairLimit
  norm_num

/-- **Main refutation theorem (Ewens sampling formula for the multilocus Wright–Fisher diffusion)**:
For every positive recombination rate `ρ > 0` (and specifically at the witness `ρ = 2`,
where `h_A(2) = 31/102`), there exists a family of stationary continuous-time two-locus
`K × K`-allele Wright–Fisher diffusion processes `(ν_K, P_K)` with unique equilibrium laws `ν_K`
whose infinite-alleles (`K → ∞`) haplotype pair agreement probability converges to
`h_A(ρ) = (ρ² + 20ρ + 80) / (4(ρ + 4)(ρ + 15)) < 1/3 = esf (1 + 1) (indiscrete 2)`, refuting the
claim that the joint haplotype partition follows `Ewens(θ_A + θ_B)` — while both one-locus
marginals remain exactly `Ewens(1)` for all `ρ ≥ 0` and all sample sizes `n`. -/
theorem wfDiffusion_multilocus_ewens_refutation :
    (∀ ρ : ℝ, 0 < ρ →
      ∃ (ν : ∀ K : ℕ, 0 < K → Measure (gameteSimplex K K))
        (P : ∀ K : ℕ, 0 < K → Measure C(ℝ≥0, Fin K × Fin K → ℝ)),
        (∀ (K : ℕ) (hK : 0 < K),
          IsProcessStationary 1 1 ρ (kAlleleUniformPi K) (kAlleleUniformPi K) ⟨0, hK⟩ 0
            (ν K hK) (P K hK) ∧
          (∀ ν', IsStationaryLaw 1 1 ρ (kAlleleUniformPi K) (kAlleleUniformPi K) ⟨0, hK⟩ 0 ν' →
            ν' = ν K hK)) ∧
        Tendsto (fun K : ℕ => if hK : 0 < K then twoLocusHaplotypePairAgreement (ν K hK) else 0)
          atTop (𝓝 (twoLocusHaplotypePairLimit ρ)) ∧
        twoLocusHaplotypePairLimit ρ ≠ esf (1 + 1 : ℝ) (Nat.Partition.indiscrete 2)) ∧
    twoLocusHaplotypePairLimit 2 = 31 / 102 ∧
    esf (1 + 1 : ℝ) (Nat.Partition.indiscrete 2) = 1 / 3 ∧
    (∀ (n : ℕ) (ρ : ℝ), 0 ≤ ρ → ∀ p : Nat.Partition n,
      (∑ ζA : Blocks n, if ζA.val.map Finset.card = p.parts then
          ∑ ζB : Blocks n, esfKernel (1 : ℝ) 1 ρ ζA ζB else 0) = esf (1 : ℝ) p ∧
      (∑ ζB : Blocks n, if ζB.val.map Finset.card = p.parts then
          EsfPair.margB (1 : ℝ) 1 ρ ζB else 0) = esf (1 : ℝ) p) := by
  have hesf2 : esf (1 + 1 : ℝ) (Nat.Partition.indiscrete 2) = 1 / 3 := by
    have hpoch : (ascPochhammer ℝ 2).eval (1 + 1) = 6 := by
      rw [← rising_eq_ascPochhammer_eval, rising, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_zero]
      norm_num
    have hc1 : ({2} : Multiset ℕ).count 1 = 0 := Multiset.count_eq_zero.2 (by simp)
    have hc2 : ({2} : Multiset ℕ).count 2 = 1 := by
      change (2 ::ₘ (0 : Multiset ℕ)).count 2 = 1
      rw [Multiset.count_cons_self, Multiset.count_zero]
    rw [esf_eq_prod, hpoch, show Finset.Icc 1 (2 : ℕ) = {1, 2} by decide,
      Nat.Partition.indiscrete_parts (by decide : (2 : ℕ) ≠ 0),
      Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), hc1, hc2]
    norm_num [Nat.factorial]
  refine ⟨fun ρ hρ => ?_, twoLocusHaplotypePairLimit_values.2.2.1, hesf2,
    fun n ρ hρ p => ⟨sum_esfKernel_blockType_eq_esf one_pos one_pos hρ p,
      sum_margB_blockType_eq_esf one_pos one_pos hρ p⟩⟩
  choose ν P hP using fun K hK =>
    existsUnique_twoLocusUniformStationaryLaw hK one_pos one_pos hρ.le
  refine ⟨ν, P, fun K hK => ⟨(hP K hK).1, (hP K hK).2.2⟩,
    tendsto_twoLocusHaplotypePairAgreement_unit hρ.le ν (fun K hK => (hP K hK).2.1), ?_⟩
  rw [hesf2]
  exact (twoLocusHaplotypePairLimit_lt_esf hρ).ne

end ExactFiniteKRecursion

end Rhone.Diffusion
