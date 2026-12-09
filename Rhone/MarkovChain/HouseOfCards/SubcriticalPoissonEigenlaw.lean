/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.SamplingLaws.BinomialPoissonFilterLimit
public import Rhone.MarkovChain.JumpProcesses.FiniteFiberKernelLimit
public import Rhone.MarkovChain.HouseOfCards.CountQSDColumns
public import Rhone.MarkovChain.HouseOfCards.CensusQuasiStationaryEffectLimit
public import Rhone.MarkovChain.HouseOfCards.RareOptimumPoisson

/-! # Pointwise subcritical count limits solve the Poisson live eigenlaw -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset Filter
open scoped Topology

variable {A : Type*} [Fintype A] [DecidableEq A]
variable (ν a : A → ℝ) (S u : ℝ)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

local notation "G" => effectFaceMatrix ν a S u

theorem census_subcritical_count_pointwise_limit_is_poisson_eigenlaw
    (hS : 0 < S) (hu : 0 < u) (hu' : u < 1) (hνpos : ∀ i, 0 < ν i)
    (ha : ∀ i, a i ≠ 0) {r : ℝ} {p : A → ℝ}
    (hp : IsPositiveMatrixEigenlaw G r p) (hcr : 1 - u < r)
    (ρ : ℕ → ℝ) (π : ∀ n : ℕ, LiveCensus (n + 1) A → ℝ)
    (hπ : ∀ n, IsPositiveMatrixEigenlaw
      (censusKilledMatrix ν a S u (Nat.zero_lt_succ n) hν₀ hν hu₀ hu₁) (ρ n) (π n))
    (l : Filter ℕ) [l.NeBot] (hl : l ≤ atTop)
    (ζ : ℕ → ℝ)
    (hζ : ∀ j, Tendsto (fun n => censusQSDCountWeight (π n) j) l (𝓝 (ζ j))) :
    let m := (1 - u) / r
    (∀ k, 0 ≤ ζ k) ∧ ζ 0 = 0 ∧ Summable ζ ∧ (∑' k, ζ k) = 1 ∧
      ∀ j, 0 < j → Summable (fun k => ζ k * poissonCountWeight (m * (k : ℝ)) j) ∧
        (∑' k, ζ k * poissonCountWeight (m * (k : ℝ)) j) = m * ζ j := by
  classical
  have hne : (univ : Finset A).Nonempty := by
    by_contra hz
    rw [not_nonempty_iff_eq_empty.mp hz, sum_empty] at hν
    norm_num at hν
  obtain ⟨i₀, _⟩ := hne
  let : Nonempty A := ⟨i₀⟩
  let X (n : ℕ) := LiveCensus (n + 1) A
  let k (n : ℕ) (x : X n) := censusCount x.val none
  let w (n j : ℕ) := censusQSDCountWeight (π n) j
  let row (j n : ℕ) (x : X n) :=
    censusOptimumCountRow ν a S u hν₀ hν hu₀ hu₁ (Nat.zero_lt_succ n) x.val j
  let J (n i j : ℕ) :=
    censusQSDCountJoint ν a S u hν₀ hν hu₀ hu₁ (Nat.zero_lt_succ n) (π n) i j
  let m := (1 - u) / r
  let P (i j : ℕ) := poissonCountWeight (m * (i : ℝ)) j
  have hw (n j : ℕ) : 0 ≤ w n j := sum_nonneg fun x _ => ((hπ n).2.1 x).le
  have hw0 (n : ℕ) : w n 0 = 0 := censusQSDCountWeight_zero (π n)
  have hnorm (n : ℕ) : (∑' j, w n j) = 1 := by
    have hh := censusQSDCountWeight_tsum_pow (π n) 0
    simpa only [w, pow_zero, mul_one, (hπ n).2.2.1] using hh
  obtain ⟨B, hB⟩ := exists_subcritical_census_quasiStationary_optimum_count_sq_bound
    ν a S u hν₀ hν hu₀ hu₁ hS hu hu' hνpos ha hp hcr ρ π hπ
  obtain ⟨d, hdsum, hd⟩ := exists_count_mass_summable_domination w hw
    (fun n => (hw0 n).trans_le (by norm_num)) B
    (fun n => summable_of_ne_finset_zero (s := range (n + 2)) fun j hj => by
      have hj' : n + 1 < j := by
        simp only [mem_range, not_lt] at hj
        omega
      rw [show w n j = 0 from censusQSDCountWeight_eq_zero (π n) hj', zero_mul])
    (fun n => (censusQSDCountWeight_tsum_pow (π n) 2).trans_le (hB n))
  have hρ := (census_subcritical_survival_envelope_and_limit ν a S u hν₀ hν hu₀ hu₁
    hS hu hu' hνpos ha hp hcr ρ π hπ).2.mono_left hl
  have hα := (effectFace_rate_ge_optimum_iff ν a S u hS hu hu' hν hνpos ha hp).1 hcr.le
  obtain ⟨r', p', hp', htracking⟩ := tendsto_census_quasiStationary_effect_frequency
    ν a S u hν₀ hν hu₀ hu₁ hS hu hu' hνpos ha hα ρ π hπ
  obtain ⟨hr', hp'⟩ := isPositiveMatrixEigenlaw_unique
    (effectFaceMatrix_pos ν a S u hu hu₁ hνpos) hp' hp
  subst r' p'
  let f (n : ℕ) (x : X n) := ∑ i, censusFrequency x.val i * fitness a S i
  let D (n : ℕ) (x : X n) := |f n x - r|
  have hr : r = ∑ i, (Option.elim' 0 p) i * fitness a S i := by
    rw [Fintype.sum_option, Option.elim'_none, zero_mul, zero_add]
    calc
      _ = ∑ j, r * p j := by rw [← mul_sum, hp.2.2.1, mul_one]
      _ = ∑ j, ∑ i, p i * G i j :=
        sum_congr rfl fun j _ => (hp.2.2.2 j).symm
      _ = _ := by
        rw [sum_comm]
        simp_rw [← mul_sum, effectFaceMatrix_sum_row ν a S u hν₀ hν hu₀ hu₁,
          Option.elim'_some]
  have hD (n : ℕ) (x : X n) :
      D n x ≤ finiteArrayL1 (censusFrequency x.val) (Option.elim' 0 p) := by
    unfold D f finiteArrayL1
    rw [hr, ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [← sub_mul, abs_mul, abs_of_pos (fitness_pos a S i)]
    exact mul_le_of_le_one_right (abs_nonneg _) (fitness_le_one a S hS i)
  have hDlim : Tendsto (fun n => ∑ x, π n x * D n x) l (𝓝 0) := by
    apply squeeze_zero
    · exact fun n => sum_nonneg fun x _ => mul_nonneg ((hπ n).2.1 x).le (abs_nonneg _)
    · exact fun n => sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hD n x) ((hπ n).2.1 x).le
    · exact htracking.mono_left hl
  have hrow (j n : ℕ) (x : X n) : 0 ≤ row j n x ∧ row j n x ≤ 1 :=
    censusOptimumCountRow_bounds ν a S u hν₀ hν hu₀ hu₁ (Nat.zero_lt_succ n) x.val j
  have hloc (i j : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ᶠ n in l, ∀ x : X n,
      k n x = i → D n x < δ → |row j n x - P i j| ≤ ε := by
    let z := m * (i : ℝ)
    obtain ⟨η, hη, hηrow⟩ := eventually_binomRow_close_of_intensity z j hε
    have ht : Tendsto (fun y : ℝ => (1 - u) * (i : ℝ) / y) (𝓝 r) (𝓝 z) := by
      have hh := (tendsto_const_nhds (x := (1 - u) * (i : ℝ))).div tendsto_id hp.1.ne'
      rw [show z = (1 - u) * (i : ℝ) / r by unfold z m; ring]
      exact hh.congr (fun _ => rfl)
    have ht' := Metric.tendsto_nhds.mp ht η hη
    obtain ⟨δ, hδ, hδloc⟩ := Metric.eventually_nhds_iff.mp ht'
    refine ⟨δ, hδ, (hηrow.filter_mono hl).mono fun n hn x hx hDx => ?_⟩
    let q := mutationSelection ν a S u (censusFrequency x.val) none
    let y := (1 - u) * (i : ℝ) / f n x
    have hy : |y - z| < η := by
      have hdist : dist (f n x) r < δ := by rwa [Real.dist_eq]
      simpa only [Real.dist_eq] using hδloc hdist
    have hq : y / ((n + 1 : ℕ) : ℝ) = q := by
      have hh := census_optimumCount_child_intensity ν a S u (Nat.zero_lt_succ n) x.val
      change ((n + 1 : ℕ) : ℝ) * q =
        ((1 - u) * (censusCount x.val none : ℝ)) / f n x at hh
      change censusCount x.val none = i at hx
      rw [hx] at hh
      unfold y
      rw [← hh]
      exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    have he : row j n x = binomRow (n + 1) q j :=
      censusCount_row_eq_binom ν a S u (Nat.zero_lt_succ n) hν₀ hν hu₀ hu₁ x.val none j
    rw [he, ← hq]
    exact hn y hy
  have hJlim (i j : ℕ) (_ : 0 < j) : Tendsto (fun n => J n i j) l (𝓝 (ζ i * P i j)) := by
    apply tendsto_finite_weighted_fiber_row π k i (row j) D (ζ i) (P i j) (1 + |P i j|)
      (by positivity) (fun n x => ((hπ n).2.1 x).le) (fun n => (hπ n).2.2.1)
      (fun _ _ => abs_nonneg _)
    · intro n x
      have habs : |row j n x| ≤ 1 := by
        rw [abs_of_nonneg (hrow j n x).1]
        exact (hrow j n x).2
      exact (abs_sub (row j n x) (P i j)).trans (add_le_add habs le_rfl)
    · exact hDlim
    · exact hζ i
    · exact hloc i j
  exact discrete_count_qsd_limit w J ρ ζ P m d hdsum (fun n j => ⟨hw n j, hd n j⟩)
    hw0 hnorm (fun n i j => censusQSDCountJoint_bounds ν a S u hν₀ hν hu₀ hu₁
      (Nat.zero_lt_succ n) (fun x => ((hπ n).2.1 x).le) i j)
    (fun n j hj => censusQSDCountJoint_tsum_eq ν a S u hν₀ hν hu₀ hu₁
      (Nat.zero_lt_succ n) (hπ n) hj) hζ hJlim hρ

end Rhone.MarkovChain.HouseOfCards
