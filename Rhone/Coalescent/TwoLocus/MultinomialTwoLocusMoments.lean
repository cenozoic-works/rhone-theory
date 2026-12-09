/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.DurrettFourGameteClock
public import Rhone.Coalescent.TwoLocus.HaploidRecombinationClockCounterexample
public import Rhone.MarkovChain.WFMutationRecombination

/-!
# Exact multinomial moments and Durrett generator limit for two-locus Wright–Fisher chains

Computes exact first, second, covariance, and fourth central moments of the four-gamete
multinomial sampling kernel `samplingKernel M g`, verifies the recombination drift identity for
`ldWFChain M hM r 0`, and proves uniform convergence of the rescaled polynomial generator
`M * (P f - f)` to Durrett's four-gamete generator `durrettFourGameteGeneratorAt R f` whenever
`M → ∞` and `M * r → R`.

Source: durrett2008, sec. 8.2, Theorem 8.6, pp. 322–323; ewens2004, sec. 3.1.
-/

@[expose] public section
noncomputable section

namespace Rhone.Diffusion

open Filter Finset MvPolynomial Topology
open Rhone.MarkovChain Rhone.MarkovChain.WFAllocationLD Rhone.Coalescent

local notation "G2" => Fin 2 × Fin 2

/-- Bijection between two-locus biallelic gametes `Fin 2 × Fin 2` and `Fin 4` in
`(AB, Ab, aB, ab)` order. -/
def gameteEquiv : G2 ≃ Fin 4 where
  toFun g := ⟨2 * g.1.val + g.2.val, by omega⟩
  invFun i := (firstIndex i, secondIndex i)
  left_inv g := by
    obtain ⟨a, b⟩ := g
    fin_cases a <;> fin_cases b <;> rfl
  right_inv i := by
    fin_cases i <;> rfl

/-- Four-gamete frequency vector `Fin 2 × Fin 2 → ℝ` attached to `AlleleCounts M 4`. -/
def countGameteFreq (M : ℕ) (a : AlleleCounts M 4) : G2 → ℝ :=
  fun g => ((a.val (gameteEquiv g) : ℕ) : ℝ) / M

theorem countGameteFreq_mem_gameteSimplex {M : ℕ} (hM : 0 < M) (a : AlleleCounts M 4) :
    countGameteFreq M a ∈ gameteSimplex 2 2 := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  refine ⟨fun g => div_nonneg (Nat.cast_nonneg _) hMr.le, ?_⟩
  unfold countGameteFreq
  rw [← Finset.sum_div, gameteEquiv.sum_comp (fun i => ((a.val i : ℕ) : ℝ)), ← Nat.cast_sum,
    a.sum, div_self hMr.ne']

/-- Recombination with zero mutation shifts each gamete frequency by `-η_g r D(z)`. -/
theorem forcedGametes_zero_vector {M : ℕ} (hM : 0 < M) (r : ℝ) (a : AlleleCounts M 4) (g : G2) :
    Dynamics.TwoLocusSelection.vector (forcedGametes r 0 (countGametes M a)) (gameteEquiv g) =
      countGameteFreq M a g -
        durrettRecombinationSign g * r * durrettFourGameteLD (countGameteFreq M a) := by
  have hsum : ∑ h : G2, countGameteFreq M a h = 1 :=
    (countGameteFreq_mem_gameteSimplex hM a).2
  have h11 : countGameteFreq M a (1, 1) =
      1 - countGameteFreq M a (0, 0) - countGameteFreq M a (0, 1) -
        countGameteFreq M a (1, 0) := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at hsum
    linarith
  obtain ⟨u, v⟩ := g
  fin_cases u <;> fin_cases v <;>
    simp only [forcedGametes, independentMutation, Dynamics.TwoLocusSelection.fromVector,
      Dynamics.TwoLocusSelection.vector, Dynamics.Gametes.recombine, Dynamics.Gametes.pA,
      Dynamics.Gametes.pB, Dynamics.Gametes.pA', Dynamics.Gametes.pB', countGametes,
      gameteEquiv, firstIndex, secondIndex, Fin.sum_univ_four,
      Rhone.Dynamics.MutationModels.pimTransition, durrettRecombinationSign,
      durrettFourGameteLD, countGameteFreq, Equiv.coe_fn_mk] <;>
    norm_num <;>
    (have h00 : ((a.val 3 : ℕ) : ℝ) / M =
        1 - ((a.val 0 : ℕ) : ℝ) / M - ((a.val 1 : ℕ) : ℝ) / M - ((a.val 2 : ℕ) : ℝ) / M := by
      simpa [countGameteFreq, gameteEquiv] using h11
     rw [h00]; ring)

/-- Factorization of product expectations over independent gamete allocations. -/
theorem allocation_expect_prod (M : ℕ) (g : Dynamics.Gametes ℝ) (φ : Fin M → Fin 4 → ℝ) :
    ∑ ω : Fin M → Fin 4, allocationWeight M g ω * (∏ t : Fin M, φ t (ω t)) =
      ∏ t : Fin M, ∑ i : Fin 4, Dynamics.TwoLocusSelection.vector g i * φ t i := by
  unfold allocationWeight
  have hmul : ∀ ω : Fin M → Fin 4,
      (∏ t : Fin M, Dynamics.TwoLocusSelection.vector g (ω t)) * (∏ t : Fin M, φ t (ω t)) =
        ∏ t : Fin M, (Dynamics.TwoLocusSelection.vector g (ω t) * φ t (ω t)) :=
    fun ω => (Finset.prod_mul_distrib).symm
  simp_rw [hmul]
  exact (Fintype.prod_sum fun t i => Dynamics.TwoLocusSelection.vector g i * φ t i).symm

/-- Centered indicator for gamete type `i` at offspring slot `t`. -/
private def centeredInd {M : ℕ} (p : Fin 4 → ℝ) (i : Fin 4) (t : Fin M)
    (ω : Fin M → Fin 4) : ℝ :=
  (if ω t = i then 1 else 0) - p i

private theorem centeredInd_mean_zero (g : Dynamics.Gametes ℝ) (ht : g.total = 1) (i : Fin 4) :
    ∑ j : Fin 4, Dynamics.TwoLocusSelection.vector g j *
        ((if j = i then (1 : ℝ) else 0) - Dynamics.TwoLocusSelection.vector g i) = 0 := by
  have hv : ∑ j : Fin 4, Dynamics.TwoLocusSelection.vector g j = 1 := by
    simpa [Dynamics.TwoLocusSelection.vector, Fin.sum_univ_succ, Dynamics.Gametes.total,
      add_assoc] using ht
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, hv, one_mul, sub_self]

private theorem centeredInd_cov_single (g : Dynamics.Gametes ℝ) (ht : g.total = 1)
    (i k : Fin 4) :
    ∑ j : Fin 4, Dynamics.TwoLocusSelection.vector g j *
        (((if j = i then (1 : ℝ) else 0) - Dynamics.TwoLocusSelection.vector g i) *
          ((if j = k then (1 : ℝ) else 0) - Dynamics.TwoLocusSelection.vector g k)) =
      Dynamics.TwoLocusSelection.vector g i *
        ((if i = k then (1 : ℝ) else 0) - Dynamics.TwoLocusSelection.vector g k) := by
  have hv : ∑ j : Fin 4, Dynamics.TwoLocusSelection.vector g j = 1 := by
    simpa [Dynamics.TwoLocusSelection.vector, Fin.sum_univ_succ, Dynamics.Gametes.total,
      add_assoc] using ht
  have h1 : ∀ j : Fin 4,
      Dynamics.TwoLocusSelection.vector g j *
        (((if j = i then (1 : ℝ) else 0) - Dynamics.TwoLocusSelection.vector g i) *
          ((if j = k then (1 : ℝ) else 0) - Dynamics.TwoLocusSelection.vector g k)) =
      (if j = i then (if j = k then Dynamics.TwoLocusSelection.vector g j else 0) else 0) -
        Dynamics.TwoLocusSelection.vector g k *
          (if j = i then Dynamics.TwoLocusSelection.vector g j else 0) -
        Dynamics.TwoLocusSelection.vector g i *
          (if j = k then Dynamics.TwoLocusSelection.vector g j else 0) +
        Dynamics.TwoLocusSelection.vector g j *
          (Dynamics.TwoLocusSelection.vector g i * Dynamics.TwoLocusSelection.vector g k) := by
    intro j
    by_cases hji : j = i
    · subst hji
      by_cases hik : j = k
      · subst hik; simp; ring
      · simp [hik]; ring
    · by_cases hjk : j = k
      · subst hjk; simp [hji]; ring
      · simp [hji, hjk]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hv, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hik : i = k
  · subst hik; simp; ring
  · simp [hik]; ring

private theorem count_sub_mean_eq_sum (M : ℕ) (p : Fin 4 → ℝ) (i : Fin 4)
    (ω : Fin M → Fin 4) :
    ((wfAlleleAllocationCounts M 4 ω).val i : ℝ) - (M : ℝ) * p i =
      ∑ t : Fin M, centeredInd p i t ω := by
  have hc : ((wfAlleleAllocationCounts M 4 ω).val i : ℝ) =
      ∑ t : Fin M, if ω t = i then (1 : ℝ) else 0 := by
    have hn : (wfAlleleAllocationCounts M 4 ω).val i =
        ∑ t : Fin M, if ω t = i then 1 else 0 := by
      rw [wfAlleleAllocationCounts_apply, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact_mod_cast hn
  unfold centeredInd
  rw [Finset.sum_sub_distrib, ← hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- Exact first central moment of multinomial gamete frequencies: `E[Y'_i - p_i] = 0`. -/
theorem samplingExpectation_sub_eq_zero {M : ℕ} (hM : 0 < M) (g : Dynamics.Gametes ℝ)
    (ht : g.total = 1) (i : Fin 4) :
    samplingExpectation M g
        (fun b => ((b.val i : ℕ) : ℝ) / M - Dynamics.TwoLocusSelection.vector g i) = 0 := by
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [sampling_expectation_allocation]
  have hrew : ∀ ω : Fin M → Fin 4,
      (((wfAlleleAllocationCounts M 4 ω).val i : ℕ) : ℝ) / M -
          Dynamics.TwoLocusSelection.vector g i =
        (∑ t : Fin M, centeredInd (Dynamics.TwoLocusSelection.vector g) i t ω) / M := by
    intro ω
    rw [← count_sub_mean_eq_sum]
    field_simp
  simp_rw [hrew, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hzero : ∀ t : Fin M,
      ∑ ω : Fin M → Fin 4, allocationWeight M g ω *
        centeredInd (Dynamics.TwoLocusSelection.vector g) i t ω = 0 := by
    intro t
    let φ : Fin M → Fin 4 → ℝ := fun s j =>
      if s = t then (if j = i then 1 else 0) - Dynamics.TwoLocusSelection.vector g i else 1
    have hprod : ∀ ω : Fin M → Fin 4,
        centeredInd (Dynamics.TwoLocusSelection.vector g) i t ω = ∏ s : Fin M, φ s (ω s) := by
      intro ω
      rw [Finset.prod_eq_single t]
      · simp [φ, centeredInd]
      · intro s _ hst
        simp [φ, hst]
      · simp
    simp_rw [hprod]
    rw [allocation_expect_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
    simpa [φ] using centeredInd_mean_zero g ht i
  simp [hzero]

/-- Exact covariance of multinomial gamete frequencies:
`E[(Y'_i - p_i)(Y'_k - p_k)] = p_i (δ_{ik} - p_k) / M`. -/
theorem samplingExpectation_cov {M : ℕ} (hM : 0 < M) (g : Dynamics.Gametes ℝ)
    (ht : g.total = 1) (i k : Fin 4) :
    samplingExpectation M g
        (fun b => (((b.val i : ℕ) : ℝ) / M - Dynamics.TwoLocusSelection.vector g i) *
          (((b.val k : ℕ) : ℝ) / M - Dynamics.TwoLocusSelection.vector g k)) =
      Dynamics.TwoLocusSelection.vector g i *
        ((if i = k then (1 : ℝ) else 0) - Dynamics.TwoLocusSelection.vector g k) / M := by
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hv : ∑ j : Fin 4, Dynamics.TwoLocusSelection.vector g j = 1 := by
    simpa [Dynamics.TwoLocusSelection.vector, Fin.sum_univ_succ, Dynamics.Gametes.total,
      add_assoc] using ht
  rw [sampling_expectation_allocation]
  have hrew : ∀ ω : Fin M → Fin 4,
      ((((wfAlleleAllocationCounts M 4 ω).val i : ℕ) : ℝ) / M -
          Dynamics.TwoLocusSelection.vector g i) *
        ((((wfAlleleAllocationCounts M 4 ω).val k : ℕ) : ℝ) / M -
          Dynamics.TwoLocusSelection.vector g k) =
      (∑ s : Fin M, ∑ t : Fin M,
        centeredInd (Dynamics.TwoLocusSelection.vector g) i s ω *
          centeredInd (Dynamics.TwoLocusSelection.vector g) k t ω) / (M : ℝ) ^ 2 := by
    intro ω
    have hi : (((wfAlleleAllocationCounts M 4 ω).val i : ℕ) : ℝ) / M -
          Dynamics.TwoLocusSelection.vector g i =
        (∑ s : Fin M, centeredInd (Dynamics.TwoLocusSelection.vector g) i s ω) / M := by
      rw [← count_sub_mean_eq_sum]; field_simp
    have hk : (((wfAlleleAllocationCounts M 4 ω).val k : ℕ) : ℝ) / M -
          Dynamics.TwoLocusSelection.vector g k =
        (∑ t : Fin M, centeredInd (Dynamics.TwoLocusSelection.vector g) k t ω) / M := by
      rw [← count_sub_mean_eq_sum]; field_simp
    rw [hi, hk, div_mul_div_comm, ← sq, Finset.sum_mul_sum]
  simp_rw [hrew, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hpair : ∀ s t : Fin M,
      ∑ ω : Fin M → Fin 4, allocationWeight M g ω *
        (centeredInd (Dynamics.TwoLocusSelection.vector g) i s ω *
          centeredInd (Dynamics.TwoLocusSelection.vector g) k t ω) =
      if s = t then
        Dynamics.TwoLocusSelection.vector g i *
          ((if i = k then (1 : ℝ) else 0) - Dynamics.TwoLocusSelection.vector g k)
      else 0 := by
    intro s t
    by_cases hst : s = t
    · subst hst
      let φ : Fin M → Fin 4 → ℝ := fun u j =>
        if u = s then
          ((if j = i then 1 else 0) - Dynamics.TwoLocusSelection.vector g i) *
            ((if j = k then 1 else 0) - Dynamics.TwoLocusSelection.vector g k)
        else 1
      have hprod : ∀ ω : Fin M → Fin 4,
          centeredInd (Dynamics.TwoLocusSelection.vector g) i s ω *
            centeredInd (Dynamics.TwoLocusSelection.vector g) k s ω =
          ∏ u : Fin M, φ u (ω u) := by
        intro ω
        rw [Finset.prod_eq_single s]
        · simp [φ, centeredInd]
        · intro u _ hus; simp [φ, hus]
        · simp
      simp_rw [hprod]
      rw [allocation_expect_prod, Finset.prod_eq_single s]
      · simpa [φ] using centeredInd_cov_single g ht i k
      · intro u _ hus
        simp [φ, hus, hv]
      · simp
    · let φ : Fin M → Fin 4 → ℝ := fun u j =>
        if u = s then (if j = i then 1 else 0) - Dynamics.TwoLocusSelection.vector g i
        else if u = t then (if j = k then 1 else 0) - Dynamics.TwoLocusSelection.vector g k
        else 1
      have hprod : ∀ ω : Fin M → Fin 4,
          centeredInd (Dynamics.TwoLocusSelection.vector g) i s ω *
            centeredInd (Dynamics.TwoLocusSelection.vector g) k t ω =
          ∏ u : Fin M, φ u (ω u) := by
        intro ω
        have h1 : ∏ u : Fin M, φ u (ω u) = φ s (ω s) * φ t (ω t) := by
          rw [← Finset.prod_subset (s₁ := {s, t}) (Finset.subset_univ _)]
          · rw [Finset.prod_pair hst]
          · intro u _ hu
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
            simp [φ, hu.1, hu.2]
        rw [h1]
        simp [φ, centeredInd, Ne.symm hst]
      simp_rw [hprod]
      rw [allocation_expect_prod, ite_eq_right hst]
      refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
      simpa [φ] using centeredInd_mean_zero g ht i
  have hinner : ∀ s : Fin M,
      ∑ ω : Fin M → Fin 4, ∑ t : Fin M, allocationWeight M g ω *
        (centeredInd (Dynamics.TwoLocusSelection.vector g) i s ω *
          centeredInd (Dynamics.TwoLocusSelection.vector g) k t ω) =
      Dynamics.TwoLocusSelection.vector g i *
        ((if i = k then (1 : ℝ) else 0) - Dynamics.TwoLocusSelection.vector g k) := by
    intro s
    rw [Finset.sum_comm]
    simp_rw [hpair s]
    simp
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Fourth central moment bound for multinomial gamete frequencies:
`E[(Y'_i - p_i)^4] ≤ 3 / M^2`. -/
theorem samplingExpectation_fourth_le {M : ℕ} (hM : 0 < M) (g : Dynamics.Gametes ℝ)
    (hg : ∀ i, 0 ≤ Dynamics.TwoLocusSelection.vector g i) (ht : g.total = 1) (i : Fin 4) :
    samplingExpectation M g
        (fun b => (((b.val i : ℕ) : ℝ) / M - Dynamics.TwoLocusSelection.vector g i) ^ 4) ≤
      3 / (M : ℝ) ^ 2 := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hv : ∑ j : Fin 4, Dynamics.TwoLocusSelection.vector g j = 1 := by
    simpa [Dynamics.TwoLocusSelection.vector, Fin.sum_univ_succ, Dynamics.Gametes.total,
      add_assoc] using ht
  have hp_le : Dynamics.TwoLocusSelection.vector g i ≤ 1 := by
    rw [← hv]
    exact Finset.single_le_sum (fun j _ => hg j) (Finset.mem_univ i)
  have habs : ∀ t : Fin M, ∀ ω : Fin M → Fin 4,
      |centeredInd (Dynamics.TwoLocusSelection.vector g) i t ω| ≤ 1 := by
    intro t ω
    unfold centeredInd
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hg i, hp_le]
  let X := centeredInd (M := M) (Dynamics.TwoLocusSelection.vector g) i
  have hsingle_zero : ∀ a b c d : Fin M,
      (a ≠ b ∧ a ≠ c ∧ a ≠ d) →
      ∑ ω : Fin M → Fin 4, allocationWeight M g ω * (X a ω * X b ω * X c ω * X d ω) = 0 := by
    intro a b c d ⟨hab, hac, had⟩
    let p_i := Dynamics.TwoLocusSelection.vector g i
    let φ : Fin M → Fin 4 → ℝ := fun u j =>
      if u = a then (if j = i then 1 else 0) - p_i
      else ((if u = b then (if j = i then 1 else 0) - p_i else 1) *
        (if u = c then (if j = i then 1 else 0) - p_i else 1) *
        (if u = d then (if j = i then 1 else 0) - p_i else 1))
    have hprod : ∀ ω : Fin M → Fin 4,
        X a ω * X b ω * X c ω * X d ω = ∏ u : Fin M, φ u (ω u) := by
      intro ω
      have hfactor : ∀ u : Fin M, φ u (ω u) =
          (if u = a then X a ω else 1) * (if u = b then X b ω else 1) *
            (if u = c then X c ω else 1) * (if u = d then X d ω else 1) := by
        intro u
        by_cases hua : u = a
        · subst hua
          simp [φ, X, centeredInd, p_i, hab, hac, had]
        · dsimp only [φ]
          rw [ite_eq_right hua, ite_eq_right hua, one_mul]
          congr 1
          · congr 1
            · by_cases hub : u = b
              · subst hub; simp [X, centeredInd, p_i]
              · simp [hub]
            · by_cases huc : u = c
              · subst huc; simp [X, centeredInd, p_i]
              · simp [huc]
          · by_cases hud : u = d
            · subst hud; simp [X, centeredInd, p_i]
            · simp [hud]
      simp only [hfactor, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hprod]
    rw [allocation_expect_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    simpa [φ, p_i] using centeredInd_mean_zero g ht i
  have hterm_bound : ∀ t : Fin M × Fin M × Fin M × Fin M,
      ∑ ω : Fin M → Fin 4, allocationWeight M g ω *
        (X t.1 ω * X t.2.1 ω * X t.2.2.1 ω * X t.2.2.2 ω) ≤
      if (t.1 = t.2.1 ∧ t.2.2.1 = t.2.2.2) ∨ (t.1 = t.2.2.1 ∧ t.2.1 = t.2.2.2) ∨
          (t.1 = t.2.2.2 ∧ t.2.1 = t.2.2.1) then (1 : ℝ) else 0 := by
    rintro ⟨a, b, c, d⟩
    by_cases hp : (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c)
    · rw [ite_eq_left hp]
      have hsumW : ∑ ω : Fin M → Fin 4, allocationWeight M g ω = 1 := by
        simpa [hv] using allocation_expect_prod M g (fun _ _ => 1)
      rw [← hsumW]
      refine Finset.sum_le_sum fun ω _ => ?_
      have hw : 0 ≤ allocationWeight M g ω := Finset.prod_nonneg fun s _ => hg (ω s)
      have hle : X a ω * X b ω * X c ω * X d ω ≤ 1 := by
        refine (le_abs_self _).trans ?_
        simp only [abs_mul]
        calc |X a ω| * |X b ω| * |X c ω| * |X d ω|
            ≤ 1 * 1 * 1 * 1 := by
              gcongr
              · exact habs a ω
              · exact habs b ω
              · exact habs c ω
              · exact habs d ω
          _ = 1 := by ring
      exact mul_le_of_le_one_right hw hle
    · rw [ite_eq_right hp]
      simp only [not_or, not_and] at hp
      rcases hp with ⟨h1, h2, h3⟩
      by_cases hab : a = b
      · have hcd : c ≠ d := h1 hab
        by_cases hca : c = a
        · have hda : d ≠ a := fun h => hcd (hca.trans h.symm)
          have hdb : d ≠ b := fun h => hda (h.trans hab.symm)
          have h0 := hsingle_zero d a b c ⟨hda, hdb, hcd.symm⟩
          have heq : ∀ ω, X a ω * X b ω * X c ω * X d ω = X d ω * X a ω * X b ω * X c ω :=
            fun ω => by ring
          simp_rw [heq]
          exact h0.le
        · have hcb : c ≠ b := fun h => hca (h.trans hab.symm)
          have h0 := hsingle_zero c a b d ⟨hca, hcb, hcd⟩
          have heq : ∀ ω, X a ω * X b ω * X c ω * X d ω = X c ω * X a ω * X b ω * X d ω :=
            fun ω => by ring
          simp_rw [heq]
          exact h0.le
      · by_cases hac : a = c
        · have hbd : b ≠ d := h2 hac
          have hba : b ≠ a := Ne.symm hab
          have hbc : b ≠ c := fun h => hba (h.trans hac.symm)
          have h0 := hsingle_zero b a c d ⟨hba, hbc, hbd⟩
          have heq : ∀ ω, X a ω * X b ω * X c ω * X d ω = X b ω * X a ω * X c ω * X d ω :=
            fun ω => by ring
          simp_rw [heq]
          exact h0.le
        · by_cases had : a = d
          · have hbc : b ≠ c := h3 had
            have hba : b ≠ a := Ne.symm hab
            have hbd : b ≠ d := fun h => hba (h.trans had.symm)
            have h0 := hsingle_zero b a c d ⟨hba, hbc, hbd⟩
            have heq : ∀ ω, X a ω * X b ω * X c ω * X d ω = X b ω * X a ω * X c ω * X d ω :=
              fun ω => by ring
            simp_rw [heq]
            exact h0.le
          · exact (hsingle_zero a b c d ⟨hab, hac, had⟩).le
  rw [sampling_expectation_allocation]
  have hpow4 : ∀ ω : Fin M → Fin 4,
      ((((wfAlleleAllocationCounts M 4 ω).val i : ℕ) : ℝ) / M -
          Dynamics.TwoLocusSelection.vector g i) ^ 4 =
      (∑ t : Fin M × Fin M × Fin M × Fin M,
        X t.1 ω * X t.2.1 ω * X t.2.2.1 ω * X t.2.2.2 ω) / (M : ℝ) ^ 4 := by
    intro ω
    have hi : (((wfAlleleAllocationCounts M 4 ω).val i : ℕ) : ℝ) / M -
          Dynamics.TwoLocusSelection.vector g i = (∑ t : Fin M, X t ω) / M := by
      rw [← count_sub_mean_eq_sum]; field_simp
    rw [hi, div_pow]
    congr 1
    have h4 : (∑ t : Fin M, X t ω) ^ 4 =
        ∑ a : Fin M, ∑ b : Fin M, ∑ c : Fin M, ∑ d : Fin M,
          X a ω * X b ω * X c ω * X d ω := by
      rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq]
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    rw [h4]
    simp only [Fintype.sum_prod_type]
  simp_rw [hpow4, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcount :
      ∑ t : Fin M × Fin M × Fin M × Fin M,
        (if (t.1 = t.2.1 ∧ t.2.2.1 = t.2.2.2) ∨ (t.1 = t.2.2.1 ∧ t.2.1 = t.2.2.2) ∨
            (t.1 = t.2.2.2 ∧ t.2.1 = t.2.2.1) then (1 : ℝ) else 0) ≤
      3 * (M : ℝ) ^ 2 := by
    have hle : ∀ t : Fin M × Fin M × Fin M × Fin M,
        (if (t.1 = t.2.1 ∧ t.2.2.1 = t.2.2.2) ∨ (t.1 = t.2.2.1 ∧ t.2.1 = t.2.2.2) ∨
            (t.1 = t.2.2.2 ∧ t.2.1 = t.2.2.1) then (1 : ℝ) else 0) ≤
        (if t.1 = t.2.1 ∧ t.2.2.1 = t.2.2.2 then (1 : ℝ) else 0) +
        (if t.1 = t.2.2.1 ∧ t.2.1 = t.2.2.2 then (1 : ℝ) else 0) +
        (if t.1 = t.2.2.2 ∧ t.2.1 = t.2.2.1 then (1 : ℝ) else 0) := by
      intro t
      have ha : 0 ≤ (if t.1 = t.2.1 ∧ t.2.2.1 = t.2.2.2 then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      have hb : 0 ≤ (if t.1 = t.2.2.1 ∧ t.2.1 = t.2.2.2 then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      have hc : 0 ≤ (if t.1 = t.2.2.2 ∧ t.2.1 = t.2.2.1 then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      by_cases h1 : t.1 = t.2.1 ∧ t.2.2.1 = t.2.2.2
      · rw [ite_eq_left (Or.inl h1), ite_eq_left h1]; linarith
      · by_cases h2 : t.1 = t.2.2.1 ∧ t.2.1 = t.2.2.2
        · rw [ite_eq_left (Or.inr (Or.inl h2)), ite_eq_left h2]; linarith
        · by_cases h3 : t.1 = t.2.2.2 ∧ t.2.1 = t.2.2.1
          · rw [ite_eq_left (Or.inr (Or.inr h3)), ite_eq_left h3]; linarith
          · rw [ite_eq_right (by tauto)]; linarith
    refine (Finset.sum_le_sum fun t _ => hle t).trans ?_
    simp only [Finset.sum_add_distrib, Fintype.sum_prod_type]
    have hs1 : ∑ a : Fin M, ∑ b : Fin M, ∑ c : Fin M, ∑ d : Fin M,
        (if a = b ∧ c = d then (1 : ℝ) else 0) = (M : ℝ) ^ 2 := by
      have h : ∀ a b c d : Fin M, (if a = b ∧ c = d then (1 : ℝ) else 0) =
          (if a = b then 1 else 0) * (if c = d then 1 else 0) := by
        intro a b c d; by_cases h1 : a = b <;> by_cases h2 : c = d <;> simp [h1, h2]
      simp only [h, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq]
    have hs2 : ∑ a : Fin M, ∑ b : Fin M, ∑ c : Fin M, ∑ d : Fin M,
        (if a = c ∧ b = d then (1 : ℝ) else 0) = (M : ℝ) ^ 2 := by
      have h : ∀ a b c d : Fin M, (if a = c ∧ b = d then (1 : ℝ) else 0) =
          (if a = c then 1 else 0) * (if b = d then 1 else 0) := by
        intro a b c d; by_cases h1 : a = c <;> by_cases h2 : b = d <;> simp [h1, h2]
      simp only [h, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq]
    have hs3 : ∑ a : Fin M, ∑ b : Fin M, ∑ c : Fin M, ∑ d : Fin M,
        (if a = d ∧ b = c then (1 : ℝ) else 0) = (M : ℝ) ^ 2 := by
      have h : ∀ a b c d : Fin M, (if a = d ∧ b = c then (1 : ℝ) else 0) =
          (if b = c then 1 else 0) * (if a = d then 1 else 0) := by
        intro a b c d; by_cases h1 : a = d <;> by_cases h2 : b = c <;> simp [h1, h2]
      simp only [h, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq]
    rw [hs1, hs2, hs3]
    linarith
  have hnum : (∑ t : Fin M × Fin M × Fin M × Fin M,
      ∑ ω : Fin M → Fin 4, allocationWeight M g ω *
        (X t.1 ω * X t.2.1 ω * X t.2.2.1 ω * X t.2.2.2 ω)) ≤ 3 * (M : ℝ) ^ 2 :=
    (Finset.sum_le_sum fun t _ => hterm_bound t).trans hcount
  calc _ ≤ 3 * (M : ℝ) ^ 2 / (M : ℝ) ^ 4 := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 3 / (M : ℝ) ^ 2 := by field_simp

private theorem samplingExpectation_freq_sub_eq_zero {M : ℕ} (hM : 0 < M)
    (g : Dynamics.Gametes ℝ) (ht : g.total = 1) (h : G2) :
    samplingExpectation M g
        (fun b => countGameteFreq M b h - Dynamics.TwoLocusSelection.vector g (gameteEquiv h)) =
      0 :=
  samplingExpectation_sub_eq_zero hM g ht (gameteEquiv h)

private theorem samplingExpectation_freq_cov {M : ℕ} (hM : 0 < M)
    (g : Dynamics.Gametes ℝ) (ht : g.total = 1) (h₁ h₂ : G2) :
    samplingExpectation M g
        (fun b =>
          (countGameteFreq M b h₁ - Dynamics.TwoLocusSelection.vector g (gameteEquiv h₁)) *
          (countGameteFreq M b h₂ - Dynamics.TwoLocusSelection.vector g (gameteEquiv h₂))) =
      Dynamics.TwoLocusSelection.vector g (gameteEquiv h₁) *
        ((if h₂ = h₁ then (1 : ℝ) else 0) -
          Dynamics.TwoLocusSelection.vector g (gameteEquiv h₂)) / M := by
  have hite : (if gameteEquiv h₁ = gameteEquiv h₂ then (1 : ℝ) else 0) =
      if h₂ = h₁ then 1 else 0 := by
    by_cases h12 : h₂ = h₁
    · subst h12; simp
    · have hne : gameteEquiv h₁ ≠ gameteEquiv h₂ :=
        fun e => h12 (gameteEquiv.injective e).symm
      simp [h12, hne]
  unfold countGameteFreq
  simpa only [hite] using samplingExpectation_cov hM g ht (gameteEquiv h₁) (gameteEquiv h₂)

private theorem samplingExpectation_freq_fourth_le {M : ℕ} (hM : 0 < M)
    (g : Dynamics.Gametes ℝ) (hg : ∀ i, 0 ≤ Dynamics.TwoLocusSelection.vector g i)
    (ht : g.total = 1) (h : G2) :
    samplingExpectation M g
        (fun b =>
          (countGameteFreq M b h - Dynamics.TwoLocusSelection.vector g (gameteEquiv h)) ^ 4) ≤
      3 / (M : ℝ) ^ 2 :=
  samplingExpectation_fourth_le hM g hg ht (gameteEquiv h)

/-- Elementary cubic domination without square roots: for any `δ > 0`, `|u|^3 ≤ δ u^2 + u^4 / δ`. -/
theorem abs_cube_le_quad_plus_fourth {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    |u| ^ 3 ≤ δ * u ^ 2 + u ^ 4 / δ := by
  by_cases h : |u| ≤ δ
  · have h1 : |u| ^ 3 = |u| * u ^ 2 := by rw [pow_succ', sq_abs]
    have h2 : |u| * u ^ 2 ≤ δ * u ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg u)
    have h4 : 0 ≤ u ^ 4 / δ := div_nonneg (by positivity) hδ.le
    linarith
  · have hgt : δ < |u| := lt_of_not_ge h
    have h1 : |u| ^ 3 * δ ≤ |u| ^ 4 := by
      have : |u| ^ 4 = |u| ^ 3 * |u| := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hgt.le (by positivity)
    have h4 : |u| ^ 4 = u ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    rw [h4] at h1
    have h2 : |u| ^ 3 ≤ u ^ 4 / δ := (le_div_iff₀ hδ).2 h1
    have hq : 0 ≤ δ * u ^ 2 := mul_nonneg hδ.le (sq_nonneg u)
    linarith

/-- Second-order Taylor bound for any multivariate polynomial on `gameteSimplex 2 2`. -/
theorem abs_eval_simplex_taylor_le (f : MvPolynomial G2 ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ gameteSimplex 2 2, ∀ y ∈ gameteSimplex 2 2,
      |eval y f -
        (eval x f + ∑ g : G2, (y g - x g) * eval x (pderiv g f) +
          (1 / 2 : ℝ) * ∑ g : G2, ∑ h : G2, (y g - x g) * (y h - x h) *
            eval x (pderiv g (pderiv h f)))| ≤ K * ∑ g : G2, |y g - x g| ^ 3 := by
  obtain ⟨M3, hM3, hM3b⟩ := exists_nonneg_bound_of_forall
    (S := gameteSimplex 2 2)
    (F := fun p : G2 × G2 × G2 => fun z => eval z (pderiv p.1 (pderiv p.2.1 (pderiv p.2.2 f))))
    (fun p => exists_bound_eval_of_isCompact isCompact_gameteSimplex _)
  refine ⟨64 * M3, by positivity, fun x hx y hy => ?_⟩
  let v : G2 → ℝ := y - x
  have hv_apply : ∀ g : G2, v g = y g - x g := fun _ => rfl
  have hlin : ∀ (a : G2) (c : ℝ) (q : MvPolynomial G2 ℝ),
      pderiv a (C c * q) = C c * pderiv a q := fun a c q => by
    rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul]
  have hp1 : ∀ q : MvPolynomial G2 ℝ, ∀ a : G2,
      pderiv a (dirDeriv v q) = ∑ b : G2, C (v b) * pderiv a (pderiv b q) := by
    intro q a
    unfold dirDeriv
    rw [map_sum]
    exact Finset.sum_congr rfl fun b _ => hlin a (v b) (pderiv b q)
  have h1 : eval x (dirDeriv v f) = ∑ g : G2, (y g - x g) * eval x (pderiv g f) := by
    simp [dirDeriv, hv_apply]
  have h2 : eval x (dirDeriv v (dirDeriv v f)) =
      ∑ g : G2, ∑ h : G2, (y g - x g) * (y h - x h) * eval x (pderiv g (pderiv h f)) := by
    have hstep : ∀ q : MvPolynomial G2 ℝ,
        eval x (dirDeriv v q) = ∑ g : G2, v g * eval x (pderiv g q) := fun q => by
      simp [dirDeriv]
    rw [hstep]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hp1 f g, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [map_mul, eval_C, hv_apply]
    ring
  have h3_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(Polynomial.derivative (Polynomial.derivative (Polynomial.derivative
          (linePoly x v f)))).eval t| ≤ 64 * M3 * ∑ g : G2, |v g| ^ 3 := by
    intro t ht
    rw [derivative_linePoly, derivative_linePoly, derivative_linePoly, linePoly_eval]
    have hmem : x + t • v ∈ gameteSimplex 2 2 := by
      have he : x + t • v = (1 - t) • x + t • y := by
        ext g
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv_apply]
        ring
      rw [he]
      exact convex_gameteSimplex hx hy (sub_nonneg.2 ht.2) ht.1 (by ring)
    have hexp : ∀ z : G2 → ℝ, eval z (dirDeriv v (dirDeriv v (dirDeriv v f))) =
        ∑ a : G2, ∑ b : G2, ∑ c : G2,
          v a * v b * v c * eval z (pderiv a (pderiv b (pderiv c f))) := by
      intro z
      have hstep : eval z (dirDeriv v (dirDeriv v (dirDeriv v f))) =
          ∑ a : G2, v a * eval z (pderiv a (dirDeriv v (dirDeriv v f))) := by
        simp [dirDeriv]
      rw [hstep]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hp1, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, eval_C, hp1, map_sum]
      simp_rw [hlin]
      rw [map_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [map_mul, eval_C]
      ring
    rw [hexp]
    have htri : |∑ a : G2, ∑ b : G2, ∑ c : G2,
          v a * v b * v c * eval (x + t • v) (pderiv a (pderiv b (pderiv c f)))| ≤
        M3 * ∑ a : G2, ∑ b : G2, ∑ c : G2, |v a| * |v b| * |v c| := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
      rw [abs_mul, abs_mul, abs_mul, mul_comm M3]
      exact mul_le_mul_of_nonneg_left (hM3b (a, b, c) _ hmem) (by positivity)
    have ham : ∀ a b c : G2, |v a| * |v b| * |v c| ≤ |v a| ^ 3 + |v b| ^ 3 + |v c| ^ 3 := by
      intro a b c
      have ha : 0 ≤ |v a| := abs_nonneg _
      have hb : 0 ≤ |v b| := abs_nonneg _
      have hc : 0 ≤ |v c| := abs_nonneg _
      have hmax : |v a| * |v b| * |v c| ≤ max (|v a|) (max (|v b|) (|v c|)) ^ 3 := by
        have h1 : |v a| ≤ max (|v a|) (max (|v b|) (|v c|)) := le_max_left _ _
        have h2 : |v b| ≤ max (|v a|) (max (|v b|) (|v c|)) :=
          (le_max_left _ _).trans (le_max_right _ _)
        have h3 : |v c| ≤ max (|v a|) (max (|v b|) (|v c|)) :=
          (le_max_right _ _).trans (le_max_right _ _)
        rw [pow_three, ← mul_assoc]
        exact mul_le_mul (mul_le_mul h1 h2 hb (ha.trans h1)) h3 hc (by positivity)
      refine hmax.trans ?_
      rcases le_total (|v a|) (max (|v b|) (|v c|)) with h1 | h1
      · rw [max_eq_right h1]
        rcases le_total (|v b|) (|v c|) with h2 | h2
        · rw [max_eq_right h2]; linarith [pow_nonneg ha 3, pow_nonneg hb 3]
        · rw [max_eq_left h2]; linarith [pow_nonneg ha 3, pow_nonneg hc 3]
      · rw [max_eq_left h1]; linarith [pow_nonneg hb 3, pow_nonneg hc 3]
    have hcard : (Fintype.card G2 : ℝ) = 4 := by norm_num
    have hsum_am : ∑ a : G2, ∑ b : G2, ∑ c : G2, |v a| * |v b| * |v c| ≤
        64 * ∑ g : G2, |v g| ^ 3 := by
      calc ∑ a : G2, ∑ b : G2, ∑ c : G2, |v a| * |v b| * |v c|
          ≤ ∑ a : G2, ∑ b : G2, ∑ c : G2, (|v a| ^ 3 + |v b| ^ 3 + |v c| ^ 3) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
              Finset.sum_le_sum fun c _ => ham a b c
        _ = 48 * ∑ g : G2, |v g| ^ 3 := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              hcard, ← Finset.mul_sum]
            ring
        _ ≤ 64 * ∑ g : G2, |v g| ^ 3 := by
            have hnn : 0 ≤ ∑ g : G2, |v g| ^ 3 := Finset.sum_nonneg fun g _ => by positivity
            linarith
    calc _ ≤ M3 * (64 * ∑ g : G2, |v g| ^ 3) := htri.trans (mul_le_mul_of_nonneg_left hsum_am hM3)
      _ = 64 * M3 * ∑ g : G2, |v g| ^ 3 := by ring
  have ht := abs_polynomial_taylor_two_le (linePoly x v f) (by positivity) zero_le_one h3_bound
  rw [linePoly_eval, one_smul, show x + v = y by ext g; simp [v],
    linePoly_eval_zero, derivative_linePoly_eval_zero,
    derivative_derivative_linePoly_eval_zero, h1, h2] at ht
  simp only [one_pow, one_mul, mul_one] at ht
  have hL : eval y f - (eval x f + ∑ g : G2, (y g - x g) * eval x (pderiv g f) +
      (1 / 2 : ℝ) * ∑ g : G2, ∑ h : G2, (y g - x g) * (y h - x h) *
        eval x (pderiv g (pderiv h f))) =
      eval y f - eval x f - ∑ g : G2, (y g - x g) * eval x (pderiv g f) -
        (1 / 2 : ℝ) * ∑ g : G2, ∑ h : G2, (y g - x g) * (y h - x h) *
          eval x (pderiv g (pderiv h f)) := by ring
  rw [hL]
  simpa only [hv_apply] using ht

private theorem ldWFChain_expect_eq {M : ℕ} (hM : 0 < M) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (a : AlleleCounts M 4) (F : AlleleCounts M 4 → ℝ) :
    (ldWFChain M hM r 0 hr0 hr1 le_rfl (by norm_num)).expect F a =
      samplingExpectation M (forcedGametes r 0 (countGametes M a)) F := rfl

private theorem ldWFChain_P_eq {M : ℕ} (hM : 0 < M) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (a b : AlleleCounts M 4) :
    (ldWFChain M hM r 0 hr0 hr1 le_rfl (by norm_num)).P a b =
      samplingKernel M (forcedGametes r 0 (countGametes M a)) b := rfl

private theorem forcedGametes_zero_dist {M : ℕ} (hM : 0 < M) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (a : AlleleCounts M 4) :
    (∀ i, 0 ≤ Dynamics.TwoLocusSelection.vector (forcedGametes r 0 (countGametes M a)) i) ∧
      (forcedGametes r 0 (countGametes M a)).total = 1 := by
  have hcg_nn : ∀ i, 0 ≤ Dynamics.TwoLocusSelection.vector (countGametes M a) i := by
    intro i; fin_cases i <;> change 0 ≤ (_ : ℝ) / M <;> positivity
  exact forced_gametes_distribution r 0 (countGametes M a) hr0 hr1 le_rfl (by norm_num)
    hcg_nn (count_gametes_total M hM a)

private theorem abs_durrettFourGameteLD_le_one {z : G2 → ℝ} (hz : z ∈ gameteSimplex 2 2) :
    |durrettFourGameteLD z| ≤ 1 := by
  unfold durrettFourGameteLD
  have hb : ∀ g : G2, 0 ≤ z g ∧ z g ≤ 1 := fun g =>
    ⟨hz.1 g, (Finset.single_le_sum (fun h _ => hz.1 h) (Finset.mem_univ g)).trans_eq hz.2⟩
  have h00 := hb (0, 0)
  have h01 := hb (0, 1)
  have h10 := hb (1, 0)
  have h11 := hb (1, 1)
  rw [abs_le]
  constructor <;> nlinarith

private theorem abs_forcedGametes_sub_le {M : ℕ} (hM : 0 < M) {r : ℝ} (hr0 : 0 ≤ r)
    (a : AlleleCounts M 4) (g : G2) :
    |Dynamics.TwoLocusSelection.vector (forcedGametes r 0 (countGametes M a)) (gameteEquiv g) -
        countGameteFreq M a g| ≤ r := by
  rw [forcedGametes_zero_vector hM r a g]
  have hsub : countGameteFreq M a g -
        durrettRecombinationSign g * r * durrettFourGameteLD (countGameteFreq M a) -
        countGameteFreq M a g =
      -durrettRecombinationSign g * r * durrettFourGameteLD (countGameteFreq M a) := by ring
  have hsign : |durrettRecombinationSign g| = 1 := by
    unfold durrettRecombinationSign; split_ifs <;> norm_num
  rw [hsub, abs_mul, abs_mul, abs_neg, hsign, one_mul, abs_of_nonneg hr0]
  exact mul_le_of_le_one_right hr0
    (abs_durrettFourGameteLD_le_one (countGameteFreq_mem_gameteSimplex hM a))

/-- Exact one-step increment expectation for `ldWFChain M hM r 0`. -/
theorem ldWFChain_expect_sub_eq {M : ℕ} (hM : 0 < M) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (a : AlleleCounts M 4) (g : G2) :
    (ldWFChain M hM r 0 hr0 hr1 le_rfl (by norm_num)).expect
        (fun b => countGameteFreq M b g - countGameteFreq M a g) a =
      Dynamics.TwoLocusSelection.vector (forcedGametes r 0 (countGametes M a)) (gameteEquiv g) -
        countGameteFreq M a g := by
  let gf := forcedGametes r 0 (countGametes M a)
  let q := Dynamics.TwoLocusSelection.vector gf (gameteEquiv g)
  let z := countGameteFreq M a g
  have hgf := forcedGametes_zero_dist hM hr0 hr1 a
  have h0 : samplingExpectation M gf (fun b => countGameteFreq M b g - q) = 0 :=
    samplingExpectation_freq_sub_eq_zero hM gf hgf.2 g
  have hsumS : ∑ b, samplingKernel M gf b = 1 :=
    (ldWFChain M hM r 0 hr0 hr1 le_rfl (by norm_num)).row_sum a
  rw [ldWFChain_expect_eq]
  have hrew : ∀ b : AlleleCounts M 4,
      countGameteFreq M b g - z = (countGameteFreq M b g - q) + (q - z) := fun _ => by ring
  change samplingExpectation M gf (fun b => countGameteFreq M b g - z) = q - z
  simp_rw [hrew]
  unfold samplingExpectation
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  change samplingExpectation M gf (fun b => countGameteFreq M b g - q) +
    (∑ b, samplingKernel M gf b) * (q - z) = q - z
  rw [h0, hsumS, zero_add, one_mul]

/-- Exact one-step increment covariance for `ldWFChain M hM r 0`. -/
theorem ldWFChain_expect_cov_eq {M : ℕ} (hM : 0 < M) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (a : AlleleCounts M 4) (g h : G2) :
    (ldWFChain M hM r 0 hr0 hr1 le_rfl (by norm_num)).expect
        (fun b => (countGameteFreq M b g - countGameteFreq M a g) *
          (countGameteFreq M b h - countGameteFreq M a h)) a =
      Dynamics.TwoLocusSelection.vector (forcedGametes r 0 (countGametes M a)) (gameteEquiv g) *
        ((if h = g then (1 : ℝ) else 0) -
          Dynamics.TwoLocusSelection.vector (forcedGametes r 0 (countGametes M a))
            (gameteEquiv h)) / M +
      (Dynamics.TwoLocusSelection.vector (forcedGametes r 0 (countGametes M a)) (gameteEquiv g) -
          countGameteFreq M a g) *
        (Dynamics.TwoLocusSelection.vector (forcedGametes r 0 (countGametes M a)) (gameteEquiv h) -
          countGameteFreq M a h) := by
  let gf := forcedGametes r 0 (countGametes M a)
  let qg := Dynamics.TwoLocusSelection.vector gf (gameteEquiv g)
  let qh := Dynamics.TwoLocusSelection.vector gf (gameteEquiv h)
  let zg := countGameteFreq M a g
  let zh := countGameteFreq M a h
  have hgf := forcedGametes_zero_dist hM hr0 hr1 a
  have hcov : samplingExpectation M gf
      (fun b => (countGameteFreq M b g - qg) * (countGameteFreq M b h - qh)) =
      qg * ((if h = g then (1 : ℝ) else 0) - qh) / M :=
    samplingExpectation_freq_cov hM gf hgf.2 g h
  have h0g : samplingExpectation M gf (fun b => countGameteFreq M b g - qg) = 0 :=
    samplingExpectation_freq_sub_eq_zero hM gf hgf.2 g
  have h0h : samplingExpectation M gf (fun b => countGameteFreq M b h - qh) = 0 :=
    samplingExpectation_freq_sub_eq_zero hM gf hgf.2 h
  have hsumS : ∑ b, samplingKernel M gf b = 1 :=
    (ldWFChain M hM r 0 hr0 hr1 le_rfl (by norm_num)).row_sum a
  rw [ldWFChain_expect_eq]
  change samplingExpectation M gf
    (fun b => (countGameteFreq M b g - zg) * (countGameteFreq M b h - zh)) = _
  have hrew : ∀ b : AlleleCounts M 4,
      (countGameteFreq M b g - zg) * (countGameteFreq M b h - zh) =
      (countGameteFreq M b g - qg) * (countGameteFreq M b h - qh) +
        (qh - zh) * (countGameteFreq M b g - qg) +
        (qg - zg) * (countGameteFreq M b h - qh) +
        (qg - zg) * (qh - zh) := fun _ => by ring
  simp_rw [hrew]
  unfold samplingExpectation
  simp only [mul_add, Finset.sum_add_distrib]
  have hlin1 : ∑ b, samplingKernel M gf b * ((qh - zh) * (countGameteFreq M b g - qg)) = 0 := by
    have : ∀ b, samplingKernel M gf b * ((qh - zh) * (countGameteFreq M b g - qg)) =
        (qh - zh) * (samplingKernel M gf b * (countGameteFreq M b g - qg)) := fun _ => by ring
    simp_rw [this, ← Finset.mul_sum]
    change (qh - zh) * samplingExpectation M gf (fun b => countGameteFreq M b g - qg) = 0
    rw [h0g, mul_zero]
  have hlin2 : ∑ b, samplingKernel M gf b * ((qg - zg) * (countGameteFreq M b h - qh)) = 0 := by
    have : ∀ b, samplingKernel M gf b * ((qg - zg) * (countGameteFreq M b h - qh)) =
        (qg - zg) * (samplingKernel M gf b * (countGameteFreq M b h - qh)) := fun _ => by ring
    simp_rw [this, ← Finset.mul_sum]
    change (qg - zg) * samplingExpectation M gf (fun b => countGameteFreq M b h - qh) = 0
    rw [h0h, mul_zero]
  have hconst : ∑ b, samplingKernel M gf b * ((qg - zg) * (qh - zh)) = (qg - zg) * (qh - zh) := by
    rw [← Finset.sum_mul, hsumS, one_mul]
  rw [hlin1, hlin2, hconst, add_zero, add_zero]
  change samplingExpectation M gf
    (fun b => (countGameteFreq M b g - qg) * (countGameteFreq M b h - qh)) + _ = _
  rw [hcov]

/-- One-step drift bound for `ldWFChain M hM r 0` on each gamete coordinate. -/
theorem ldWFChain_drift_le {M : ℕ} (hM : 0 < M) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (a : AlleleCounts M 4) (g : G2) :
    |(ldWFChain M hM r 0 hr0 hr1 le_rfl (by norm_num)).expect
        (fun b => countGameteFreq M b g) a - countGameteFreq M a g| ≤ r := by
  let Cch := ldWFChain M hM r 0 hr0 hr1 le_rfl (by norm_num)
  have hsub : Cch.expect (fun b => countGameteFreq M b g) a - countGameteFreq M a g =
      Cch.expect (fun b => countGameteFreq M b g - countGameteFreq M a g) a := by
    rw [FinChain.expect_apply, FinChain.expect_apply]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Cch.row_sum a, one_mul]
  change |Cch.expect (fun b => countGameteFreq M b g) a - countGameteFreq M a g| ≤ r
  rw [hsub, ldWFChain_expect_sub_eq hM hr0 hr1 a g]
  exact abs_forcedGametes_sub_le hM hr0 a g

/-- One-step second central moment bound for `ldWFChain M hM r 0`. -/
theorem ldWFChain_secondMoment_le {M : ℕ} (hM : 0 < M) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (a : AlleleCounts M 4) (g : G2) :
    (ldWFChain M hM r 0 hr0 hr1 le_rfl (by norm_num)).expect
        (fun b => (countGameteFreq M b g - countGameteFreq M a g) ^ 2) a ≤
      1 / (M : ℝ) + r ^ 2 := by
  let gf := forcedGametes r 0 (countGametes M a)
  let q := Dynamics.TwoLocusSelection.vector gf (gameteEquiv g)
  let z := countGameteFreq M a g
  have hgf := forcedGametes_zero_dist hM hr0 hr1 a
  have hcov := ldWFChain_expect_cov_eq hM hr0 hr1 a g g
  have hsq_fn : (fun b => (countGameteFreq M b g - z) ^ 2) =
      (fun b => (countGameteFreq M b g - z) * (countGameteFreq M b g - z)) :=
    funext fun _ => sq _
  change (ldWFChain M hM r 0 hr0 hr1 le_rfl (by norm_num)).expect
      (fun b => (countGameteFreq M b g - z) ^ 2) a ≤ _
  rw [hsq_fn, hcov]
  simp only [↓reduceIte, ← sq]
  have hq0 : 0 ≤ q := hgf.1 (gameteEquiv g)
  have hq1 : q ≤ 1 := by
    have hv1 : ∑ i : Fin 4, Dynamics.TwoLocusSelection.vector gf i = 1 := by
      simpa [Dynamics.TwoLocusSelection.vector, Fin.sum_univ_succ, Dynamics.Gametes.total,
        add_assoc] using hgf.2
    rw [← hv1]
    exact Finset.single_le_sum (fun j _ => hgf.1 j) (Finset.mem_univ _)
  have hqz : |q - z| ≤ r := abs_forcedGametes_sub_le hM hr0 a g
  have hsq : (q - z) ^ 2 ≤ r ^ 2 := by
    rw [← sq_abs (q - z)]
    exact pow_le_pow_left₀ (abs_nonneg _) hqz 2
  have hvar : q * (1 - q) / M ≤ 1 / M :=
    div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg M)
  linarith

/-- One-step fourth central moment bound for `ldWFChain M hM r 0`. -/
theorem ldWFChain_fourthMoment_le {M : ℕ} (hM : 0 < M) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (a : AlleleCounts M 4) (g : G2) :
    (ldWFChain M hM r 0 hr0 hr1 le_rfl (by norm_num)).expect
        (fun b => (countGameteFreq M b g - countGameteFreq M a g) ^ 4) a ≤
      24 / (M : ℝ) ^ 2 + 8 * r ^ 4 := by
  let Cch := ldWFChain M hM r 0 hr0 hr1 le_rfl (by norm_num)
  let gf := forcedGametes r 0 (countGametes M a)
  let q := Dynamics.TwoLocusSelection.vector gf (gameteEquiv g)
  let z := countGameteFreq M a g
  have hgf := forcedGametes_zero_dist hM hr0 hr1 a
  have h4c : samplingExpectation M gf (fun b => (countGameteFreq M b g - q) ^ 4) ≤
      3 / (M : ℝ) ^ 2 :=
    samplingExpectation_freq_fourth_le hM gf hgf.1 hgf.2 g
  have hpow : ∀ b : AlleleCounts M 4,
      (countGameteFreq M b g - z) ^ 4 ≤
        8 * (countGameteFreq M b g - q) ^ 4 + 8 * (q - z) ^ 4 := by
    intro b
    have hsplit : countGameteFreq M b g - z = (countGameteFreq M b g - q) + (q - z) := by ring
    rw [hsplit]
    set u := countGameteFreq M b g - q
    set v := q - z
    have h1 : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u - v)]
    have h2 : (u + v) ^ 4 ≤ 4 * (u ^ 2 + v ^ 2) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
      calc ((u + v) ^ 2) ^ 2 ≤ (2 * (u ^ 2 + v ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) h1 2
        _ = 4 * (u ^ 2 + v ^ 2) ^ 2 := by ring
    have h3 : (u ^ 2 + v ^ 2) ^ 2 ≤ 2 * (u ^ 4 + v ^ 4) := by nlinarith [sq_nonneg (u ^ 2 - v ^ 2)]
    linarith
  have hmono : Cch.expect (fun b => (countGameteFreq M b g - z) ^ 4) a ≤
      8 * samplingExpectation M gf (fun b => (countGameteFreq M b g - q) ^ 4) +
      8 * (q - z) ^ 4 := by
    rw [FinChain.expect_apply]
    have hle : ∑ b, Cch.P a b * (countGameteFreq M b g - z) ^ 4 ≤
        ∑ b, Cch.P a b * (8 * (countGameteFreq M b g - q) ^ 4 + 8 * (q - z) ^ 4) :=
      Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hpow b) (Cch.nonneg a b)
    refine hle.trans_eq ?_
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Cch.row_sum a, one_mul]
    congr 1
    unfold samplingExpectation
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ldWFChain_P_eq]
    ring
  have hqz : |q - z| ≤ r := abs_forcedGametes_sub_le hM hr0 a g
  have hqz4 : (q - z) ^ 4 ≤ r ^ 4 := by
    have hab4 : |q - z| ^ 4 = (q - z) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    rw [← hab4]
    exact pow_le_pow_left₀ (abs_nonneg _) hqz 4
  have h8c := mul_le_mul_of_nonneg_left h4c (by norm_num : (0 : ℝ) ≤ 8)
  have h8r := mul_le_mul_of_nonneg_left hqz4 (by norm_num : (0 : ℝ) ≤ 8)
  have h24 : 8 * (3 / (M : ℝ) ^ 2) = 24 / (M : ℝ) ^ 2 := by ring
  change Cch.expect (fun b => (countGameteFreq M b g - z) ^ 4) a ≤ _
  linarith

private theorem ldWFChain_generator_drift_err_le
    {M : ℕ} (hM : 0 < M) {r R : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {f : MvPolynomial G2 ℝ} {B1 : ℝ}
    (hB1b : ∀ g : G2, ∀ y ∈ gameteSimplex 2 2, |eval y (pderiv g f)| ≤ B1)
    (a : AlleleCounts M 4) :
    |(M : ℝ) *
        (ldWFChain M hM r 0 hr0 hr1 le_rfl (by norm_num)).expect
          (fun b => ∑ g : G2, (countGameteFreq M b g - countGameteFreq M a g) *
            eval (countGameteFreq M a) (pderiv g f)) a -
      ∑ g : G2, (-durrettRecombinationSign g * R * durrettFourGameteLD (countGameteFreq M a)) *
        eval (countGameteFreq M a) (pderiv g f)| ≤
      4 * B1 * |(M : ℝ) * r - R| := by
  let Cch := ldWFChain M hM r 0 hr0 hr1 le_rfl (by norm_num)
  let z : G2 → ℝ := countGameteFreq M a
  have hz : z ∈ gameteSimplex 2 2 := countGameteFreq_mem_gameteSimplex hM a
  have hD_le : |durrettFourGameteLD z| ≤ 1 := abs_durrettFourGameteLD_le_one hz
  have hsign : ∀ g : G2, |durrettRecombinationSign g| = 1 := by
    intro g; unfold durrettRecombinationSign; split_ifs <;> norm_num
  have hEL1 : (M : ℝ) * Cch.expect
      (fun b => ∑ g : G2, (countGameteFreq M b g - z g) * eval z (pderiv g f)) a =
      ∑ g : G2, (-durrettRecombinationSign g * ((M : ℝ) * r) * durrettFourGameteLD z) *
        eval z (pderiv g f) := by
    rw [FinChain.expect_apply]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hfac : ∑ b, (M : ℝ) * (Cch.P a b * ((countGameteFreq M b g - z g) *
        eval z (pderiv g f))) =
        (M : ℝ) * (Cch.expect (fun b => countGameteFreq M b g - z g) a) *
          eval z (pderiv g f) := by
      rw [FinChain.expect_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hfac, ldWFChain_expect_sub_eq hM hr0 hr1 a g, forcedGametes_zero_vector hM r a g]
    ring
  change |(M : ℝ) * Cch.expect
      (fun b => ∑ g : G2, (countGameteFreq M b g - z g) * eval z (pderiv g f)) a - _| ≤ _
  rw [hEL1, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ g : G2, |(-durrettRecombinationSign g * ((M : ℝ) * r) * durrettFourGameteLD z) *
            eval z (pderiv g f) -
          (-durrettRecombinationSign g * R * durrettFourGameteLD z) * eval z (pderiv g f)|
      ≤ ∑ _g : G2, B1 * |(M : ℝ) * r - R| := by
        refine Finset.sum_le_sum fun g _ => ?_
        have hfac : (-durrettRecombinationSign g * ((M : ℝ) * r) * durrettFourGameteLD z) *
              eval z (pderiv g f) -
            (-durrettRecombinationSign g * R * durrettFourGameteLD z) * eval z (pderiv g f) =
            (-durrettRecombinationSign g) * durrettFourGameteLD z *
              eval z (pderiv g f) * ((M : ℝ) * r - R) := by ring
        rw [hfac, abs_mul, abs_mul, abs_mul, abs_neg, hsign g, one_mul]
        calc |durrettFourGameteLD z| * |eval z (pderiv g f)| * |(M : ℝ) * r - R|
            ≤ 1 * B1 * |(M : ℝ) * r - R| := by gcongr; exact hB1b g z hz
          _ = B1 * |(M : ℝ) * r - R| := by ring
    _ = 4 * B1 * |(M : ℝ) * r - R| := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have : (Fintype.card G2 : ℝ) = 4 := by norm_num
        rw [this]; ring

private theorem ldWFChain_generator_cov_err_le
    {M : ℕ} (hM : 0 < M) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {f : MvPolynomial G2 ℝ} {B2 : ℝ}
    (hB2b : ∀ p : G2 × G2, ∀ y ∈ gameteSimplex 2 2, |eval y (pderiv p.1 (pderiv p.2 f))| ≤ B2)
    (a : AlleleCounts M 4) :
    |(M : ℝ) *
        (ldWFChain M hM r 0 hr0 hr1 le_rfl (by norm_num)).expect
          (fun b => (1 / 2 : ℝ) * ∑ g : G2, ∑ h : G2,
            (countGameteFreq M b g - countGameteFreq M a g) *
            (countGameteFreq M b h - countGameteFreq M a h) *
            eval (countGameteFreq M a) (pderiv g (pderiv h f))) a -
      (1 / 2 : ℝ) * ∑ g : G2, ∑ h : G2,
        countGameteFreq M a g * ((if h = g then (1 : ℝ) else 0) - countGameteFreq M a h) *
        eval (countGameteFreq M a) (pderiv g (pderiv h f))| ≤
      8 * B2 * (3 * r + (M : ℝ) * r ^ 2) := by
  let Cch := ldWFChain M hM r 0 hr0 hr1 le_rfl (by norm_num)
  let z : G2 → ℝ := countGameteFreq M a
  have hz : z ∈ gameteSimplex 2 2 := countGameteFreq_mem_gameteSimplex hM a
  let gf : Dynamics.Gametes ℝ := forcedGametes r 0 (countGametes M a)
  have hgf := forcedGametes_zero_dist hM hr0 hr1 a
  let q : G2 → ℝ := fun g => Dynamics.TwoLocusSelection.vector gf (gameteEquiv g)
  have hqz_abs : ∀ g : G2, |q g - z g| ≤ r := fun g => abs_forcedGametes_sub_le hM hr0 a g
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hEL2 : (M : ℝ) * Cch.expect
      (fun b => (1 / 2 : ℝ) * ∑ g : G2, ∑ h : G2,
        (countGameteFreq M b g - z g) * (countGameteFreq M b h - z h) *
          eval z (pderiv g (pderiv h f))) a =
      (1 / 2 : ℝ) * ∑ g : G2, ∑ h : G2,
        (q g * ((if h = g then (1 : ℝ) else 0) - q h) + (M : ℝ) * ((q g - z g) * (q h - z h))) *
        eval z (pderiv g (pderiv h f)) := by
    rw [FinChain.expect_apply]
    have hpull : ∀ b, Cch.P a b * ((1 / 2 : ℝ) * ∑ g : G2, ∑ h : G2,
          (countGameteFreq M b g - z g) * (countGameteFreq M b h - z h) *
            eval z (pderiv g (pderiv h f))) =
        (1 / 2 : ℝ) * ∑ g : G2, ∑ h : G2,
          Cch.P a b * ((countGameteFreq M b g - z g) * (countGameteFreq M b h - z h)) *
            eval z (pderiv g (pderiv h f)) := by
      intro b; rw [← mul_assoc, mul_comm (Cch.P a b), mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => by ring
    simp_rw [hpull]
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (M : ℝ), mul_assoc]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hfac : (M : ℝ) * ∑ b, Cch.P a b * ((countGameteFreq M b g - z g) *
          (countGameteFreq M b h - z h)) * eval z (pderiv g (pderiv h f)) =
        (M : ℝ) * (Cch.expect (fun b => (countGameteFreq M b g - z g) *
          (countGameteFreq M b h - z h)) a) * eval z (pderiv g (pderiv h f)) := by
      rw [FinChain.expect_apply, ← Finset.sum_mul, mul_assoc]
    rw [hfac, ldWFChain_expect_cov_eq hM hr0 hr1 a g h]
    change (M : ℝ) * (q g * ((if h = g then 1 else 0) - q h) / M + (q g - z g) * (q h - z h)) *
      eval z (pderiv g (pderiv h f)) = _
    have hne : (M : ℝ) ≠ 0 := hMpos.ne'
    field_simp
  change |(M : ℝ) * Cch.expect _ a - _| ≤ _
  rw [hEL2, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    ← Finset.sum_sub_distrib]
  have hinner : ∀ g h : G2,
      |(q g * ((if h = g then (1 : ℝ) else 0) - q h) +
          (M : ℝ) * ((q g - z g) * (q h - z h))) -
        z g * ((if h = g then (1 : ℝ) else 0) - z h)| ≤ 3 * r + (M : ℝ) * r ^ 2 := by
    intro g h
    have hq0 : 0 ≤ q g := hgf.1 (gameteEquiv g)
    have hq1 : q g ≤ 1 := by
      have hv1 : ∑ i : Fin 4, Dynamics.TwoLocusSelection.vector gf i = 1 := by
        simpa [Dynamics.TwoLocusSelection.vector, Fin.sum_univ_succ, Dynamics.Gametes.total,
          add_assoc] using hgf.2
      rw [← hv1]
      exact Finset.single_le_sum (fun j _ => hgf.1 j) (Finset.mem_univ _)
    have hz0 : 0 ≤ z h := hz.1 h
    have hz1 : z h ≤ 1 :=
      (Finset.single_le_sum (fun j _ => hz.1 j) (Finset.mem_univ h)).trans_eq hz.2
    have hsplit : q g * ((if h = g then (1 : ℝ) else 0) - q h) -
          z g * ((if h = g then (1 : ℝ) else 0) - z h) =
        (q g - z g) * (if h = g then 1 else 0) - (q g - z g) * z h - q g * (q h - z h) := by ring
    have hd1 : |(q g - z g) * (if h = g then (1 : ℝ) else 0)| ≤ r := by
      rw [abs_mul]
      have hite : |(if h = g then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
      calc |q g - z g| * |(if h = g then (1 : ℝ) else 0)| ≤ r * 1 :=
            mul_le_mul (hqz_abs g) hite (abs_nonneg _) hr0
        _ = r := mul_one _
    have hd2 : |(q g - z g) * z h| ≤ r := by
      rw [abs_mul, abs_of_nonneg hz0]
      calc |q g - z g| * z h ≤ r * 1 := mul_le_mul (hqz_abs g) hz1 hz0 hr0
        _ = r := mul_one _
    have hd3 : |q g * (q h - z h)| ≤ r := by
      rw [abs_mul, abs_of_nonneg hq0]
      calc q g * |q h - z h| ≤ 1 * r := mul_le_mul hq1 (hqz_abs h) (abs_nonneg _) zero_le_one
        _ = r := one_mul _
    have hd4 : |(M : ℝ) * ((q g - z g) * (q h - z h))| ≤ (M : ℝ) * r ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hMpos, sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hqz_abs g) (hqz_abs h) (abs_nonneg _) hr0) hMpos.le
    have hrew : (q g * ((if h = g then (1 : ℝ) else 0) - q h) +
          (M : ℝ) * ((q g - z g) * (q h - z h))) -
        z g * ((if h = g then (1 : ℝ) else 0) - z h) =
        ((q g - z g) * (if h = g then 1 else 0) - (q g - z g) * z h - q g * (q h - z h)) +
        (M : ℝ) * ((q g - z g) * (q h - z h)) := by linarith [hsplit]
    rw [hrew]
    have ha1 := abs_add_le
      ((q g - z g) * (if h = g then (1 : ℝ) else 0) - (q g - z g) * z h - q g * (q h - z h))
      ((M : ℝ) * ((q g - z g) * (q h - z h)))
    have ha2 := abs_sub ((q g - z g) * (if h = g then (1 : ℝ) else 0) - (q g - z g) * z h)
      (q g * (q h - z h))
    have ha3 := abs_sub ((q g - z g) * (if h = g then (1 : ℝ) else 0)) ((q g - z g) * z h)
    linarith
  have hsum_le : |∑ g : G2, (∑ h : G2,
        (q g * ((if h = g then (1 : ℝ) else 0) - q h) +
          (M : ℝ) * ((q g - z g) * (q h - z h))) * eval z (pderiv g (pderiv h f)) -
        ∑ h : G2, z g * ((if h = g then (1 : ℝ) else 0) - z h) *
          eval z (pderiv g (pderiv h f)))| ≤
      16 * B2 * (3 * r + (M : ℝ) * r ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ g : G2, |∑ h : G2, _ - ∑ h : G2, _|
        ≤ ∑ _g : G2, ∑ _h : G2, (3 * r + (M : ℝ) * r ^ 2) * B2 := by
          refine Finset.sum_le_sum fun g _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ => ?_)
          rw [← sub_mul, abs_mul]
          exact mul_le_mul (hinner g h) (hB2b (g, h) z hz) (abs_nonneg _) (by positivity)
      _ = 16 * B2 * (3 * r + (M : ℝ) * r ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have : (Fintype.card G2 : ℝ) = 4 := by norm_num
          rw [this]; ring
  calc (1 / 2 : ℝ) * _ ≤ (1 / 2 : ℝ) * (16 * B2 * (3 * r + (M : ℝ) * r ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_le (by norm_num)
    _ = 8 * B2 * (3 * r + (M : ℝ) * r ^ 2) := by ring

private theorem ldWFChain_generator_rem_err_le
    {M : ℕ} (hM : 0 < M) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {f : MvPolynomial G2 ℝ} {K δ : ℝ} (hK0 : 0 ≤ K) (hδ : 0 < δ)
    (hTaylor : ∀ x ∈ gameteSimplex 2 2, ∀ y ∈ gameteSimplex 2 2,
      |eval y f -
        (eval x f + ∑ g : G2, (y g - x g) * eval x (pderiv g f) +
          (1 / 2 : ℝ) * ∑ g : G2, ∑ h : G2, (y g - x g) * (y h - x h) *
            eval x (pderiv g (pderiv h f)))| ≤ K * ∑ g : G2, |y g - x g| ^ 3)
    (a : AlleleCounts M 4) :
    |(M : ℝ) *
        (ldWFChain M hM r 0 hr0 hr1 le_rfl (by norm_num)).expect
          (fun b => eval (countGameteFreq M b) f -
            (eval (countGameteFreq M a) f +
              (∑ g : G2, (countGameteFreq M b g - countGameteFreq M a g) *
                eval (countGameteFreq M a) (pderiv g f)) +
              (1 / 2 : ℝ) * ∑ g : G2, ∑ h : G2,
                (countGameteFreq M b g - countGameteFreq M a g) *
                (countGameteFreq M b h - countGameteFreq M a h) *
                eval (countGameteFreq M a) (pderiv g (pderiv h f)))) a| ≤
      4 * K * (δ * (1 + (M : ℝ) * r ^ 2) + (24 + 8 * (M : ℝ) ^ 2 * r ^ 4) / (δ * (M : ℝ))) := by
  let Cch := ldWFChain M hM r 0 hr0 hr1 le_rfl (by norm_num)
  let z : G2 → ℝ := countGameteFreq M a
  have hz : z ∈ gameteSimplex 2 2 := countGameteFreq_mem_gameteSimplex hM a
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  let Rem : AlleleCounts M 4 → ℝ := fun b =>
    eval (countGameteFreq M b) f -
      (eval z f + (∑ g : G2, (countGameteFreq M b g - z g) * eval z (pderiv g f)) +
        (1 / 2 : ℝ) * ∑ g : G2, ∑ h : G2,
          (countGameteFreq M b g - z g) * (countGameteFreq M b h - z h) *
            eval z (pderiv g (pderiv h f)))
  change |(M : ℝ) * Cch.expect Rem a| ≤ _
  rw [abs_mul, abs_of_pos hMpos]
  have hrem : |Cch.expect Rem a| ≤
      K * ∑ g : G2, Cch.expect (fun b => |countGameteFreq M b g - z g| ^ 3) a := by
    rw [FinChain.expect_apply]
    simp_rw [FinChain.expect_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ b, |Cch.P a b * Rem b|
        ≤ ∑ b, Cch.P a b * (K * ∑ g : G2, |countGameteFreq M b g - z g| ^ 3) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul, abs_of_nonneg (Cch.nonneg a b)]
          exact mul_le_mul_of_nonneg_left
            (hTaylor z hz (countGameteFreq M b) (countGameteFreq_mem_gameteSimplex hM b))
            (Cch.nonneg a b)
      _ = ∑ b, K * ∑ g : G2, Cch.P a b * |countGameteFreq M b g - z g| ^ 3 :=
          Finset.sum_congr rfl fun b _ => by
            rw [← mul_assoc, mul_comm (Cch.P a b) K, mul_assoc, Finset.mul_sum]
      _ = K * ∑ b, ∑ g : G2, Cch.P a b * |countGameteFreq M b g - z g| ^ 3 :=
          (Finset.mul_sum _ _ _).symm
      _ = K * ∑ g : G2, ∑ b, Cch.P a b * |countGameteFreq M b g - z g| ^ 3 := by
          rw [Finset.sum_comm]
  have hcub : ∀ g : G2,
      (M : ℝ) * Cch.expect (fun b => |countGameteFreq M b g - z g| ^ 3) a ≤
      δ * (1 + (M : ℝ) * r ^ 2) + (24 + 8 * (M : ℝ) ^ 2 * r ^ 4) / (δ * (M : ℝ)) := by
    intro g
    have hmono : Cch.expect (fun b => |countGameteFreq M b g - z g| ^ 3) a ≤
        δ * Cch.expect (fun b => (countGameteFreq M b g - z g) ^ 2) a +
        Cch.expect (fun b => (countGameteFreq M b g - z g) ^ 4) a / δ := by
      rw [FinChain.expect_apply, FinChain.expect_apply, FinChain.expect_apply]
      have hle : ∑ b, Cch.P a b * |countGameteFreq M b g - z g| ^ 3 ≤
          ∑ b, Cch.P a b * (δ * (countGameteFreq M b g - z g) ^ 2 +
            (countGameteFreq M b g - z g) ^ 4 / δ) :=
        Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (abs_cube_le_quad_plus_fourth hδ _) (Cch.nonneg a b)
      refine hle.trans_eq ?_
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      · rw [Finset.sum_div]; refine Finset.sum_congr rfl fun b _ => by ring
    have h2g := ldWFChain_secondMoment_le hM hr0 hr1 a g
    have h4g := ldWFChain_fourthMoment_le hM hr0 hr1 a g
    have hne : (M : ℝ) ≠ 0 := hMpos.ne'
    have hδne : δ ≠ 0 := hδ.ne'
    calc (M : ℝ) * Cch.expect (fun b => |countGameteFreq M b g - z g| ^ 3) a
        ≤ (M : ℝ) * (δ * (1 / (M : ℝ) + r ^ 2) + (24 / (M : ℝ) ^ 2 + 8 * r ^ 4) / δ) := by
          refine mul_le_mul_of_nonneg_left (hmono.trans ?_) hMpos.le
          exact add_le_add (mul_le_mul_of_nonneg_left h2g hδ.le)
            (div_le_div_of_nonneg_right h4g hδ.le)
      _ = δ * (1 + (M : ℝ) * r ^ 2) + (24 + 8 * (M : ℝ) ^ 2 * r ^ 4) / (δ * (M : ℝ)) := by
          field_simp
  calc (M : ℝ) * |Cch.expect Rem a|
      ≤ (M : ℝ) * (K * ∑ g : G2,
          Cch.expect (fun b => |countGameteFreq M b g - z g| ^ 3) a) :=
        mul_le_mul_of_nonneg_left hrem hMpos.le
    _ = K * ∑ g : G2, (M : ℝ) *
          Cch.expect (fun b => |countGameteFreq M b g - z g| ^ 3) a := by
        rw [← mul_assoc, mul_comm (M : ℝ) K, mul_assoc, Finset.mul_sum]
    _ ≤ K * ∑ _g : G2, (δ * (1 + (M : ℝ) * r ^ 2) +
          (24 + 8 * (M : ℝ) ^ 2 * r ^ 4) / (δ * (M : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => hcub g) hK0
    _ = 4 * K * (δ * (1 + (M : ℝ) * r ^ 2) +
          (24 + 8 * (M : ℝ) ^ 2 * r ^ 4) / (δ * (M : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have : (Fintype.card G2 : ℝ) = 4 := by norm_num
        rw [this]; ring

private theorem ldWFChain_durrett_generator_pointwise_le
    {M : ℕ} (hM : 0 < M) {r R : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {f : MvPolynomial G2 ℝ} {K B1 B2 δ : ℝ} (hK0 : 0 ≤ K) (hδ : 0 < δ)
    (hTaylor : ∀ x ∈ gameteSimplex 2 2, ∀ y ∈ gameteSimplex 2 2,
      |eval y f -
        (eval x f + ∑ g : G2, (y g - x g) * eval x (pderiv g f) +
          (1 / 2 : ℝ) * ∑ g : G2, ∑ h : G2, (y g - x g) * (y h - x h) *
            eval x (pderiv g (pderiv h f)))| ≤ K * ∑ g : G2, |y g - x g| ^ 3)
    (hB1b : ∀ g : G2, ∀ y ∈ gameteSimplex 2 2, |eval y (pderiv g f)| ≤ B1)
    (hB2b : ∀ p : G2 × G2, ∀ y ∈ gameteSimplex 2 2, |eval y (pderiv p.1 (pderiv p.2 f))| ≤ B2)
    (a : AlleleCounts M 4) :
    |(M : ℝ) *
        ((ldWFChain M hM r 0 hr0 hr1 le_rfl (by norm_num)).expect
            (fun b => eval (countGameteFreq M b) f) a -
          eval (countGameteFreq M a) f) -
        durrettFourGameteGeneratorAt R f (countGameteFreq M a)| ≤
      4 * B1 * |(M : ℝ) * r - R| +
      8 * B2 * (3 * r + (M : ℝ) * r ^ 2) +
      4 * K * (δ * (1 + (M : ℝ) * r ^ 2) + (24 + 8 * (M : ℝ) ^ 2 * r ^ 4) / (δ * (M : ℝ))) := by
  let Cch := ldWFChain M hM r 0 hr0 hr1 le_rfl (by norm_num)
  let z : G2 → ℝ := countGameteFreq M a
  let L1 : AlleleCounts M 4 → ℝ := fun b =>
    ∑ g : G2, (countGameteFreq M b g - z g) * eval z (pderiv g f)
  let L2 : AlleleCounts M 4 → ℝ := fun b =>
    (1 / 2 : ℝ) * ∑ g : G2, ∑ h : G2,
      (countGameteFreq M b g - z g) * (countGameteFreq M b h - z h) *
        eval z (pderiv g (pderiv h f))
  let Rem : AlleleCounts M 4 → ℝ := fun b =>
    eval (countGameteFreq M b) f - (eval z f + L1 b + L2 b)
  have hdecomp : Cch.expect (fun b => eval (countGameteFreq M b) f) a - eval z f =
      Cch.expect L1 a + Cch.expect L2 a + Cch.expect Rem a := by
    rw [FinChain.expect_apply, FinChain.expect_apply, FinChain.expect_apply, FinChain.expect_apply]
    have hrew : ∀ b, Cch.P a b * eval (countGameteFreq M b) f =
        Cch.P a b * eval z f + Cch.P a b * L1 b + Cch.P a b * L2 b + Cch.P a b * Rem b :=
      fun b => by dsimp [Rem]; ring
    simp_rw [hrew, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, Cch.row_sum a, one_mul]
    ring
  have hE1 := ldWFChain_generator_drift_err_le hM hr0 hr1 (R := R) hB1b a
  have hE2 := ldWFChain_generator_cov_err_le hM hr0 hr1 hB2b a
  have hE3 := ldWFChain_generator_rem_err_le hM hr0 hr1 hK0 hδ hTaylor a
  change |(M : ℝ) * (Cch.expect (fun b => eval (countGameteFreq M b) f) a - eval z f) - _| ≤ _
  rw [hdecomp, mul_add, mul_add]
  unfold durrettFourGameteGeneratorAt
  have hsplit : (M : ℝ) * Cch.expect L1 a + (M : ℝ) * Cch.expect L2 a +
        (M : ℝ) * Cch.expect Rem a -
      ((∑ g : G2, (-durrettRecombinationSign g * R * durrettFourGameteLD z) *
          eval z (pderiv g f)) +
        (1 / 2 : ℝ) * ∑ g : G2, ∑ h : G2, z g * ((if h = g then (1 : ℝ) else 0) - z h) *
          eval z (pderiv g (pderiv h f))) =
      ((M : ℝ) * Cch.expect L1 a -
        ∑ g : G2, (-durrettRecombinationSign g * R * durrettFourGameteLD z) *
          eval z (pderiv g f)) +
      ((M : ℝ) * Cch.expect L2 a -
        (1 / 2 : ℝ) * ∑ g : G2, ∑ h : G2, z g * ((if h = g then (1 : ℝ) else 0) - z h) *
          eval z (pderiv g (pderiv h f))) +
      (M : ℝ) * Cch.expect Rem a := by ring
  rw [hsplit]
  have htri := abs_add_three
    ((M : ℝ) * Cch.expect L1 a -
      ∑ g : G2, (-durrettRecombinationSign g * R * durrettFourGameteLD z) * eval z (pderiv g f))
    ((M : ℝ) * Cch.expect L2 a -
      (1 / 2 : ℝ) * ∑ g : G2, ∑ h : G2, z g * ((if h = g then (1 : ℝ) else 0) - z h) *
        eval z (pderiv g (pderiv h f)))
    ((M : ℝ) * Cch.expect Rem a)
  linarith

/-- Uniform polynomial generator convergence for the two-locus Wright–Fisher recombination chain
`ldWFChain (M N) _ (r N) 0` on `M N` gene copies with `(M N : ℝ) * r N → R`.

Source: durrett2008, sec. 8.2, Theorem 8.6, pp. 322–323. -/
theorem ldWFChain_durrett_generatorLimit
    (M : ℕ → ℕ) (hM : ∀ N, 0 < M N) (hMdiv : Tendsto (fun N => (M N : ℝ)) atTop atTop)
    (r : ℕ → ℝ) (hr0 : ∀ N, 0 ≤ r N) (hr1 : ∀ N, r N ≤ 1) {R : ℝ}
    (hR : Tendsto (fun N => (M N : ℝ) * r N) atTop (𝓝 R))
    (f : MvPolynomial G2 ℝ) :
    ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ a : AlleleCounts (M N) 4,
      |(M N : ℝ) *
          ((ldWFChain (M N) (hM N) (r N) 0 (hr0 N) (hr1 N) le_rfl (by norm_num)).expect
              (fun b => eval (countGameteFreq (M N) b) f) a -
            eval (countGameteFreq (M N) a) f) -
          durrettFourGameteGeneratorAt R f (countGameteFreq (M N) a)| ≤ ε := by
  obtain ⟨K, hK0, hTaylor⟩ := abs_eval_simplex_taylor_le f
  obtain ⟨B1, _, hB1b⟩ := exists_nonneg_bound_of_forall (S := gameteSimplex 2 2)
    (F := fun g : G2 => fun z => eval z (pderiv g f))
    (fun g => exists_bound_eval_of_isCompact isCompact_gameteSimplex _)
  obtain ⟨B2, _, hB2b⟩ := exists_nonneg_bound_of_forall (S := gameteSimplex 2 2)
    (F := fun p : G2 × G2 => fun z => eval z (pderiv p.1 (pderiv p.2 f)))
    (fun p => exists_bound_eval_of_isCompact isCompact_gameteSimplex _)
  intro ε hε
  let C : ℝ := |R| + 1
  let C2 : ℝ := 1 + C ^ 2
  let C4 : ℝ := 24 + 8 * C ^ 4
  have hC2 : 0 ≤ C2 := by dsimp [C2]; positivity
  let δ : ℝ := ε / (16 * (K * C2 + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hRbd : ∀ᶠ N in atTop, (M N : ℝ) * r N ≤ C :=
    hR.eventually (ge_mem_nhds (by dsimp [C]; linarith [le_abs_self R]))
  have hr_zero : Tendsto r atTop (𝓝 0) := by
    have h := hR.div_atTop hMdiv
    refine h.congr' ?_
    filter_upwards [hMdiv.eventually_gt_atTop 0] with N hNp
    have hne : (M N : ℝ) ≠ 0 := hNp.ne'
    field_simp
  have hT1 : Tendsto (fun N => 4 * B1 * |(M N : ℝ) * r N - R|) atTop (𝓝 0) := by
    simpa using (tendsto_sub_nhds_zero_iff.2 hR).abs.const_mul (4 * B1)
  have hT2 : Tendsto (fun N => 8 * B2 * (3 * r N + (M N : ℝ) * r N ^ 2)) atTop (𝓝 0) := by
    have hr2 : Tendsto (fun N => (M N : ℝ) * r N ^ 2) atTop (𝓝 0) := by
      simpa only [mul_zero, sq, mul_assoc] using hR.mul hr_zero
    simpa using ((hr_zero.const_mul 3).add hr2).const_mul (8 * B2)
  have hT3 : Tendsto (fun N => 4 * K * (C4 / (δ * (M N : ℝ)))) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun N => C4 / δ / (M N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hMdiv
    have hmul : Tendsto (fun N => 4 * K * (C4 / δ / (M N : ℝ))) atTop (𝓝 0) := by
      simpa using hdiv.const_mul (4 * K)
    exact hmul.congr fun N => by rw [div_div]
  have hδbound : 4 * K * (δ * C2) ≤ ε / 4 := by
    dsimp [δ]
    have hden : 0 < 16 * (K * C2 + 1) := by positivity
    have hrew : 4 * K * (ε / (16 * (K * C2 + 1)) * C2) =
        (4 * (K * C2)) / (16 * (K * C2 + 1)) * ε := by ring
    rw [hrew]
    have hfrac : (4 * (K * C2)) / (16 * (K * C2 + 1)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
      linarith
    calc _ ≤ (1 / 4) * ε := mul_le_mul_of_nonneg_right hfrac hε.le
      _ = ε / 4 := by ring
  filter_upwards [hMdiv.eventually_ge_atTop 1, hRbd,
    hT1.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)),
    hT2.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)),
    hT3.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))]
    with N hM1 hMR h1 h2 h3 a
  have hpt := ldWFChain_durrett_generator_pointwise_le (hM N) (hr0 N) (hr1 N) (R := R)
    hK0 hδ hTaylor hB1b hB2b a
  have hMp : (0 : ℝ) < M N := by linarith
  have hMr2 : (M N : ℝ) * r N ^ 2 ≤ C ^ 2 := by
    have hsq : ((M N : ℝ) * r N) ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hMp.le (hr0 N)) hMR 2
    have hle : (M N : ℝ) * r N ^ 2 ≤ ((M N : ℝ) * r N) ^ 2 := by
      have : ((M N : ℝ) * r N) ^ 2 = (M N : ℝ) * ((M N : ℝ) * r N ^ 2) := by ring
      rw [this]
      exact le_mul_of_one_le_left (mul_nonneg hMp.le (sq_nonneg _)) hM1
    exact hle.trans hsq
  have hMr4 : (M N : ℝ) ^ 2 * r N ^ 4 ≤ C ^ 4 := by
    have h4 : ((M N : ℝ) * r N) ^ 4 ≤ C ^ 4 :=
      pow_le_pow_left₀ (mul_nonneg hMp.le (hr0 N)) hMR 4
    have hM2ge1 : (1 : ℝ) ≤ (M N : ℝ) ^ 2 := by nlinarith
    have hle : (M N : ℝ) ^ 2 * r N ^ 4 ≤ ((M N : ℝ) * r N) ^ 4 := by
      have : ((M N : ℝ) * r N) ^ 4 = (M N : ℝ) ^ 2 * ((M N : ℝ) ^ 2 * r N ^ 4) := by ring
      rw [this]
      exact le_mul_of_one_le_left (by positivity) hM2ge1
    exact hle.trans h4
  have hrem_le : 4 * K * (δ * (1 + (M N : ℝ) * r N ^ 2) +
        (24 + 8 * (M N : ℝ) ^ 2 * r N ^ 4) / (δ * (M N : ℝ))) ≤
      4 * K * (δ * C2) + 4 * K * (C4 / (δ * (M N : ℝ))) := by
    have hstep : δ * (1 + (M N : ℝ) * r N ^ 2) +
          (24 + 8 * (M N : ℝ) ^ 2 * r N ^ 4) / (δ * (M N : ℝ)) ≤
        δ * C2 + C4 / (δ * (M N : ℝ)) := by
      dsimp only [C2, C4]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (by linarith) hδ.le)
        (div_le_div_of_nonneg_right (by linarith) (by positivity))
    calc _ ≤ 4 * K * (δ * C2 + C4 / (δ * (M N : ℝ))) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 4 * K * (δ * C2) + 4 * K * (C4 / (δ * (M N : ℝ))) := by ring
  linarith

end Rhone.Diffusion
