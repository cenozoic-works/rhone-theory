/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoLocus.DurrettTwoLocusLaw
public import Rhone.MarkovChain.WFMutationRecombination

/-!
# Durrett's four-haplotype diffusion limit for the two-locus Wright–Fisher chain

Proves Theorem 8.6 of Durrett (2008, sec. 8.2, pp. 322–323) for the random-mating two-locus
Wright–Fisher chain `ldWFChain (M n) (hM n) (r n) 0` on `M n` gene copies with `M n → ∞` and
`M n * r n → R` (`R ≥ 0`):
1. Exact 1st, 2nd, and 4th central moments of the 4-type multinomial sampling kernel.
2. Pure algebraic second-order Taylor remainder bound for every
   `f : MvPolynomial (Fin 2 × Fin 2) ℝ`.
3. Uniform convergence of the rescaled polynomial generator to `durrettFourGameteGeneratorAt R f`.
4. Vector 4th-moment martingale-test convergence and full weak convergence in
   `C(ℝ≥0, Fin 2 × Fin 2 → ℝ)` to the unique `IsDurrettFourGameteProcessLaw R x0 Q`.
5. Diploid specialization at `M n = 2 * n` copies and `2 * n * r n → R`.
-/

@[expose] public section
noncomputable section

namespace Rhone.Diffusion.DurrettTwoLocusWFLimit

open Finset Filter MeasureTheory MvPolynomial Topology Set
open Rhone.MarkovChain Rhone.MarkovChain.WFAllocationLD Rhone.Coalescent Rhone.Diffusion
open Rhone.Diffusion.DurrettTwoLocusLaw
open scoped NNReal BoundedContinuousFunction

local notation "G" => Fin 2 × Fin 2
local notation "GametePath" => C(ℝ≥0, Fin 2 × Fin 2 → ℝ)

/-- Canonical bijection between two-locus biallelic gametes `Fin 2 × Fin 2` and `Fin 4`
in the ordering `AB = (0,0) ↔ 0`, `Ab = (0,1) ↔ 1`, `aB = (1,0) ↔ 2`, `ab = (1,1) ↔ 3`. -/
def gameteEquiv : G ≃ Fin 4 where
  toFun
    | (0, 0) => 0
    | (0, 1) => 1
    | (1, 0) => 2
    | (1, 1) => 3
  invFun
    | 0 => (0, 0)
    | 1 => (0, 1)
    | 2 => (1, 0)
    | 3 => (1, 1)
  left_inv g := by obtain ⟨a, b⟩ := g; fin_cases a <;> fin_cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Haplotype frequency vector in `Fin 2 × Fin 2 → ℝ` for an `M`-copy count state. -/
def wfGameteFreq (M : ℕ) (a : AlleleCounts M 4) (g : G) : ℝ :=
  ((a.val (gameteEquiv g) : ℕ) : ℝ) / M

theorem wfGameteFreq_mem_simplex {M : ℕ} (hM : 0 < M) (a : AlleleCounts M 4) :
    wfGameteFreq M a ∈ gameteSimplex 2 2 := by
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine ⟨fun g => div_nonneg (Nat.cast_nonneg _) hMp.le, ?_⟩
  unfold wfGameteFreq
  rw [← Finset.sum_div, gameteEquiv.sum_comp (fun i : Fin 4 => ((a.val i : ℕ) : ℝ))]
  have hsum : (∑ i : Fin 4, ((a.val i : ℕ) : ℝ)) = M := a.sum_real
  rw [hsum, div_self hMp.ne']

theorem wfGameteFreq_mem_cube {M : ℕ} (hM : 0 < M) (a : AlleleCounts M 4) :
    wfGameteFreq M a ∈ cube G := by
  have hs := wfGameteFreq_mem_simplex hM a
  intro g _
  exact ⟨hs.1 g, (Finset.single_le_sum (fun h _ => hs.1 h) (Finset.mem_univ g)).trans_eq hs.2⟩

theorem forcedGametes_zero_mut (r : ℝ) (g : Dynamics.Gametes ℝ) :
    forcedGametes r 0 g = g.recombine r := by
  have h0 : ∀ h : Dynamics.Gametes ℝ, independentMutation 0 h = h := by
    intro h
    cases h with
    | mk a b c d =>
      simp [independentMutation, Dynamics.TwoLocusSelection.fromVector,
        Dynamics.TwoLocusSelection.vector, Fin.sum_univ_four, firstIndex, secondIndex,
        Rhone.Dynamics.MutationModels.pimTransition]
  exact h0 (g.recombine r)

theorem recombine_vector_eq {M : ℕ} (hM : 0 < M) (r : ℝ) (a : AlleleCounts M 4) (g : G) :
    Dynamics.TwoLocusSelection.vector (forcedGametes r 0 (countGametes M a)) (gameteEquiv g) =
      wfGameteFreq M a g -
        durrettRecombinationSign g * r * durrettFourGameteLD (wfGameteFreq M a) := by
  rw [forcedGametes_zero_mut]
  have htot : (wfGameteFreq M a (0, 0) + wfGameteFreq M a (0, 1) +
      wfGameteFreq M a (1, 0) + wfGameteFreq M a (1, 1)) = 1 := by
    have hs := (wfGameteFreq_mem_simplex hM a).2
    simpa [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc] using hs
  have h11 : wfGameteFreq M a (1, 1) =
      1 - wfGameteFreq M a (0, 0) - wfGameteFreq M a (0, 1) - wfGameteFreq M a (1, 0) := by
    linarith
  have ha3 : ((a.val 3 : ℕ) : ℝ) / M =
      1 - ((a.val 0 : ℕ) : ℝ) / M - ((a.val 1 : ℕ) : ℝ) / M - ((a.val 2 : ℕ) : ℝ) / M := by
    simpa [wfGameteFreq, gameteEquiv] using h11
  obtain ⟨u, v⟩ := g
  fin_cases u <;> fin_cases v
  · simp only [gameteEquiv, Equiv.coe_fn_mk, Dynamics.TwoLocusSelection.vector,
      Dynamics.Gametes.recombine, countGametes, Dynamics.TwoLocusSelection.fromVector,
      Dynamics.Gametes.pA, Dynamics.Gametes.pB, durrettRecombinationSign, durrettFourGameteLD,
      wfGameteFreq, Fin.isValue]
    norm_num
    rw [ha3]
    ring
  · simp only [gameteEquiv, Equiv.coe_fn_mk, Dynamics.TwoLocusSelection.vector,
      Dynamics.Gametes.recombine, countGametes, Dynamics.TwoLocusSelection.fromVector,
      Dynamics.Gametes.pA, Dynamics.Gametes.pB', durrettRecombinationSign, durrettFourGameteLD,
      wfGameteFreq, Fin.isValue]
    norm_num
    rw [ha3]
    ring
  · simp only [gameteEquiv, Equiv.coe_fn_mk, Dynamics.TwoLocusSelection.vector,
      Dynamics.Gametes.recombine, countGametes, Dynamics.TwoLocusSelection.fromVector,
      Dynamics.Gametes.pA', Dynamics.Gametes.pB, durrettRecombinationSign, durrettFourGameteLD,
      wfGameteFreq, Fin.isValue]
    norm_num
    rw [ha3]
    ring
  · simp only [gameteEquiv, Equiv.coe_fn_mk, Dynamics.TwoLocusSelection.vector,
      Dynamics.Gametes.recombine, countGametes, Dynamics.TwoLocusSelection.fromVector,
      Dynamics.Gametes.pA', Dynamics.Gametes.pB', durrettRecombinationSign, durrettFourGameteLD,
      wfGameteFreq, Fin.isValue]
    norm_num
    rw [ha3]
    ring

theorem abs_durrettFourGameteLD_le_one {z : G → ℝ} (hz : z ∈ cube G) :
    |durrettFourGameteLD z| ≤ 1 := by
  have h00 := hz (0, 0) (mem_univ _)
  have h01 := hz (0, 1) (mem_univ _)
  have h10 := hz (1, 0) (mem_univ _)
  have h11 := hz (1, 1) (mem_univ _)
  unfold durrettFourGameteLD
  rw [abs_le]
  constructor <;> nlinarith [h00.1, h00.2, h01.1, h01.2, h10.1, h10.2, h11.1, h11.2]

/-! ### Exact multinomial central moments via independent coordinate factorization -/

private theorem allocation_sum_prod (M : ℕ) (q : Dynamics.Gametes ℝ) (F : Fin M → Fin 4 → ℝ) :
    (∑ ω : Fin M → Fin 4, allocationWeight M q ω * ∏ t : Fin M, F t (ω t)) =
      ∏ t : Fin M, ∑ i : Fin 4, Dynamics.TwoLocusSelection.vector q i * F t i := by
  unfold allocationWeight
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun t i => Dynamics.TwoLocusSelection.vector q i * F t i).symm

private def centeredInd (q : Dynamics.Gametes ℝ) (i a : Fin 4) : ℝ :=
  (if a = i then (1 : ℝ) else 0) - Dynamics.TwoLocusSelection.vector q i

private theorem sum_vector_eq_one {q : Dynamics.Gametes ℝ} (ht : q.total = 1) :
    ∑ i : Fin 4, Dynamics.TwoLocusSelection.vector q i = 1 := by
  simpa [Dynamics.TwoLocusSelection.vector, Fin.sum_univ_four, Dynamics.Gametes.total,
    add_assoc] using ht

private theorem sum_centeredInd_zero {q : Dynamics.Gametes ℝ} (ht : q.total = 1) (i : Fin 4) :
    ∑ a : Fin 4, Dynamics.TwoLocusSelection.vector q a * centeredInd q i a = 0 := by
  unfold centeredInd
  simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul,
    sum_vector_eq_one ht, one_mul, sub_self]

private theorem sum_centeredInd_mul {q : Dynamics.Gametes ℝ} (ht : q.total = 1) (i j : Fin 4) :
    ∑ a : Fin 4, Dynamics.TwoLocusSelection.vector q a *
        (centeredInd q i a * centeredInd q j a) =
      Dynamics.TwoLocusSelection.vector q i *
        ((if j = i then (1 : ℝ) else 0) - Dynamics.TwoLocusSelection.vector q j) := by
  let p := Dynamics.TwoLocusSelection.vector q
  have hsum : ∑ a : Fin 4, p a = 1 := sum_vector_eq_one ht
  have hexp : ∀ a : Fin 4, p a * (centeredInd q i a * centeredInd q j a) =
      (if a = i ∧ a = j then p a else 0) - (if a = i then p a * p j else 0) -
        (if a = j then p a * p i else 0) + p a * (p i * p j) := by
    intro a
    unfold centeredInd
    by_cases hi : a = i
    · subst hi
      by_cases hj : a = j
      · subst hj; simp [p]; ring
      · simp [p, hj]; ring
    · by_cases hj : a = j
      · subst hj; simp [p, hi]; ring
      · simp [p, hi, hj]
  change ∑ a : Fin 4, p a * (centeredInd q i a * centeredInd q j a) = _
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ a : Fin 4, if a = i ∧ a = j then p a else 0) = if j = i then p i else 0 := by
    by_cases hji : j = i
    · subst hji; simp
    · rw [ite_eq_right hji]
      refine Finset.sum_eq_zero fun a _ => ite_eq_right ?_
      rintro ⟨rfl, rfl⟩
      exact hji rfl
  have h2 : (∑ a : Fin 4, if a = i then p a * p j else 0) = p i * p j := by simp
  have h3 : (∑ a : Fin 4, if a = j then p a * p i else 0) = p j * p i := by simp
  have h4 : (∑ a : Fin 4, p a * (p i * p j)) = p i * p j := by
    rw [← Finset.sum_mul, hsum, one_mul]
  rw [h1, h2, h3, h4]
  by_cases hji : j = i <;> simp [hji] <;> ring

private theorem allocation_count_sub_mean (M : ℕ) (hM : 0 < M) (q : Dynamics.Gametes ℝ)
    (ω : Fin M → Fin 4) (i : Fin 4) :
    ((wfAlleleAllocationCounts M 4 ω).val i : ℝ) / M -
        Dynamics.TwoLocusSelection.vector q i =
      (∑ t : Fin M, centeredInd q i (ω t)) / M := by
  have hMp : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hcnt : ((wfAlleleAllocationCounts M 4 ω).val i : ℝ) =
      ∑ t : Fin M, if ω t = i then (1 : ℝ) else 0 := by
    have hn : (wfAlleleAllocationCounts M 4 ω).val i =
        ∑ t : Fin M, if ω t = i then 1 else 0 := by
      rw [wfAlleleAllocationCounts_apply, card_eq_sum_ones, sum_filter]
    exact_mod_cast hn
  unfold centeredInd
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    sub_div, mul_div_cancel_left₀ _ hMp, hcnt]

theorem sampling_expect_centered_zero {M : ℕ} (hM : 0 < M) (q : Dynamics.Gametes ℝ)
    (ht : q.total = 1) (i : Fin 4) :
    samplingExpectation M q
        (fun b => ((b.val i : ℕ) : ℝ) / M - Dynamics.TwoLocusSelection.vector q i) = 0 := by
  rw [sampling_expectation_allocation]
  simp_rw [allocation_count_sub_mean M hM q, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm (t : Fin M) :
      (∑ ω : Fin M → Fin 4, allocationWeight M q ω * centeredInd q i (ω t)) = 0 := by
    have hprod := allocation_sum_prod M q
      (fun s a => if s = t then centeredInd q i a else 1)
    have hlhs : ∀ ω : Fin M → Fin 4,
        (∏ s : Fin M, if s = t then centeredInd q i (ω s) else 1) = centeredInd q i (ω t) := by
      intro ω; simp
    simp_rw [hlhs] at hprod
    rw [hprod]
    refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
    simp [sum_centeredInd_zero ht i]
  simp [hterm]

theorem sampling_expect_centered_mul {M : ℕ} (hM : 0 < M) (q : Dynamics.Gametes ℝ)
    (ht : q.total = 1) (i j : Fin 4) :
    samplingExpectation M q
        (fun b => (((b.val i : ℕ) : ℝ) / M - Dynamics.TwoLocusSelection.vector q i) *
          (((b.val j : ℕ) : ℝ) / M - Dynamics.TwoLocusSelection.vector q j)) =
      Dynamics.TwoLocusSelection.vector q i *
        ((if j = i then (1 : ℝ) else 0) - Dynamics.TwoLocusSelection.vector q j) / M := by
  have hMp : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [sampling_expectation_allocation]
  simp_rw [allocation_count_sub_mean M hM q, div_mul_div_comm, ← mul_div_assoc, ← Finset.sum_div,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner (s : Fin M) :
      (∑ ω : Fin M → Fin 4, ∑ t : Fin M,
        allocationWeight M q ω * (centeredInd q i (ω s) * centeredInd q j (ω t))) =
      Dynamics.TwoLocusSelection.vector q i *
        ((if j = i then (1 : ℝ) else 0) - Dynamics.TwoLocusSelection.vector q j) := by
    rw [Finset.sum_comm]
    have hpair (t : Fin M) :
        (∑ ω : Fin M → Fin 4,
          allocationWeight M q ω * (centeredInd q i (ω s) * centeredInd q j (ω t))) =
        if t = s then Dynamics.TwoLocusSelection.vector q i *
          ((if j = i then (1 : ℝ) else 0) - Dynamics.TwoLocusSelection.vector q j) else 0 := by
      by_cases hts : t = s
      · subst hts
        rw [ite_eq_left rfl]
        have hprod := allocation_sum_prod M q
          (fun u a => if u = t then centeredInd q i a * centeredInd q j a else 1)
        have hlhs : ∀ ω : Fin M → Fin 4,
            (∏ u : Fin M, if u = t then centeredInd q i (ω u) * centeredInd q j (ω u) else 1) =
              centeredInd q i (ω t) * centeredInd q j (ω t) := fun ω => by simp
        simp_rw [hlhs] at hprod
        rw [hprod]
        have h1 : ∀ u ∈ (Finset.univ : Finset (Fin M)), u ≠ t →
            (∑ a : Fin 4, Dynamics.TwoLocusSelection.vector q a *
              (if u = t then centeredInd q i a * centeredInd q j a else 1)) = 1 := by
          intro u _ hut
          simp [hut, sum_vector_eq_one ht]
        rw [Finset.prod_eq_single t h1 (fun h => (h (Finset.mem_univ t)).elim)]
        simp [sum_centeredInd_mul ht i j]
      · rw [ite_eq_right hts]
        have hprod := allocation_sum_prod M q
          (fun u a => if u = s then centeredInd q i a else if u = t then centeredInd q j a else 1)
        have hlhs : ∀ ω : Fin M → Fin 4,
            (∏ u : Fin M, if u = s then centeredInd q i (ω u)
              else if u = t then centeredInd q j (ω u) else 1) =
              centeredInd q i (ω s) * centeredInd q j (ω t) := by
          intro ω
          rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ s)]
          simp only [↓reduceIte]
          congr 1
          refine (Finset.prod_eq_single t ?_ ?_).trans (by simp [hts])
          · intro u hu hut
            have hus : u ≠ s := by simpa using (Finset.mem_sdiff.mp hu).2
            simp [hus, hut]
          · intro ht'
            exact (ht' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, by simpa using hts⟩)).elim
        simp_rw [hlhs] at hprod
        rw [hprod]
        refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
        simp [sum_centeredInd_zero ht i]
    simp [hpair]
  have hsum : (∑ s : Fin M, ∑ ω : Fin M → Fin 4, ∑ t : Fin M,
      allocationWeight M q ω * (centeredInd q i (ω s) * centeredInd q j (ω t))) =
      (M : ℝ) * (Dynamics.TwoLocusSelection.vector q i *
        ((if j = i then (1 : ℝ) else 0) - Dynamics.TwoLocusSelection.vector q j)) := by
    simp [hinner]
  rw [hsum]
  exact mul_div_mul_left _ _ hMp

private theorem abs_centeredInd_le_one {q : Dynamics.Gametes ℝ}
    (hq : ∀ i, 0 ≤ Dynamics.TwoLocusSelection.vector q i) (ht : q.total = 1) (i a : Fin 4) :
    |centeredInd q i a| ≤ 1 := by
  have hp0 : 0 ≤ Dynamics.TwoLocusSelection.vector q i := hq i
  have hp1 : Dynamics.TwoLocusSelection.vector q i ≤ 1 :=
    (Finset.single_le_sum (fun j _ => hq j) (Finset.mem_univ i)).trans_eq (sum_vector_eq_one ht)
  unfold centeredInd
  by_cases h : a = i <;> simp [h, abs_le] <;> constructor <;> linarith

private theorem allocation_four_term_zero_of_unique {M : ℕ} (q : Dynamics.Gametes ℝ)
    (ht : q.total = 1) (i : Fin 4) {t₁ t₂ t₃ t₄ : Fin M}
    (huniq : ∃ s : Fin M,
      (if t₁ = s then 1 else 0) + (if t₂ = s then 1 else 0) +
      (if t₃ = s then 1 else 0) + (if t₄ = s then 1 else 0) = 1) :
    (∑ ω : Fin M → Fin 4, allocationWeight M q ω *
      (centeredInd q i (ω t₁) * centeredInd q i (ω t₂) *
       centeredInd q i (ω t₃) * centeredInd q i (ω t₄))) = 0 := by
  obtain ⟨s, hcnt⟩ := huniq
  let m (u : Fin M) : ℕ :=
    (if t₁ = u then 1 else 0) + (if t₂ = u then 1 else 0) +
    (if t₃ = u then 1 else 0) + (if t₄ = u then 1 else 0)
  have hprod := allocation_sum_prod M q (fun u a => centeredInd q i a ^ m u)
  have hlhs : ∀ ω : Fin M → Fin 4,
      (∏ u : Fin M, centeredInd q i (ω u) ^ m u) =
        centeredInd q i (ω t₁) * centeredInd q i (ω t₂) *
        centeredInd q i (ω t₃) * centeredInd q i (ω t₄) := by
    intro ω
    have hpow : ∀ u : Fin M, centeredInd q i (ω u) ^ m u =
        (if t₁ = u then centeredInd q i (ω u) else 1) *
        (if t₂ = u then centeredInd q i (ω u) else 1) *
        (if t₃ = u then centeredInd q i (ω u) else 1) *
        (if t₄ = u then centeredInd q i (ω u) else 1) := by
      intro u
      dsimp [m]
      simp only [pow_add]
      split_ifs <;> simp
    simp_rw [hpow, Finset.prod_mul_distrib]
    simp
  simp_rw [hlhs] at hprod
  rw [hprod]
  refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
  have hms : m s = 1 := hcnt
  simp [hms, sum_centeredInd_zero ht i]

private theorem allocation_four_term_le_one {M : ℕ} (q : Dynamics.Gametes ℝ)
    (hq : ∀ i, 0 ≤ Dynamics.TwoLocusSelection.vector q i) (ht : q.total = 1) (i : Fin 4)
    (t₁ t₂ t₃ t₄ : Fin M) :
    (∑ ω : Fin M → Fin 4, allocationWeight M q ω *
      (centeredInd q i (ω t₁) * centeredInd q i (ω t₂) *
       centeredInd q i (ω t₃) * centeredInd q i (ω t₄))) ≤ 1 := by
  have hw0 : ∀ ω : Fin M → Fin 4, 0 ≤ allocationWeight M q ω :=
    fun ω => Finset.prod_nonneg fun t _ => hq (ω t)
  have hwsum : ∑ ω : Fin M → Fin 4, allocationWeight M q ω = 1 := by
    have h := allocation_sum_prod M q (fun _ _ => (1 : ℝ))
    simpa [sum_vector_eq_one ht] using h
  have hbd : ∀ ω : Fin M → Fin 4,
      centeredInd q i (ω t₁) * centeredInd q i (ω t₂) *
      centeredInd q i (ω t₃) * centeredInd q i (ω t₄) ≤ 1 := by
    intro ω
    have h1 := abs_centeredInd_le_one hq ht i (ω t₁)
    have h2 := abs_centeredInd_le_one hq ht i (ω t₂)
    have h3 := abs_centeredInd_le_one hq ht i (ω t₃)
    have h4 := abs_centeredInd_le_one hq ht i (ω t₄)
    refine (le_abs_self _).trans ?_
    simp only [abs_mul]
    have h12 : |centeredInd q i (ω t₁)| * |centeredInd q i (ω t₂)| ≤ 1 :=
      (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have h123 : |centeredInd q i (ω t₁)| * |centeredInd q i (ω t₂)| *
        |centeredInd q i (ω t₃)| ≤ 1 :=
      (mul_le_mul h12 h3 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact (mul_le_mul h123 h4 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  calc
    _ ≤ ∑ ω : Fin M → Fin 4, allocationWeight M q ω * 1 :=
      Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hbd ω) (hw0 ω)
    _ = 1 := by simp [hwsum]

theorem sampling_expect_centered_pow_four_le {M : ℕ} (hM : 0 < M) (q : Dynamics.Gametes ℝ)
    (hq : ∀ i, 0 ≤ Dynamics.TwoLocusSelection.vector q i) (ht : q.total = 1) (i : Fin 4) :
    samplingExpectation M q
        (fun b => (((b.val i : ℕ) : ℝ) / M - Dynamics.TwoLocusSelection.vector q i) ^ 4) ≤
      3 / (M : ℝ) ^ 2 := by
  classical
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [sampling_expectation_allocation]
  let T (t₁ t₂ t₃ t₄ : Fin M) : ℝ :=
    ∑ ω : Fin M → Fin 4, allocationWeight M q ω *
      (centeredInd q i (ω t₁) * centeredInd q i (ω t₂) *
       centeredInd q i (ω t₃) * centeredInd q i (ω t₄))
  have hexpand : (∑ ω : Fin M → Fin 4, allocationWeight M q ω *
      (((wfAlleleAllocationCounts M 4 ω).val i : ℝ) / M -
        Dynamics.TwoLocusSelection.vector q i) ^ 4) =
      (∑ t₁ : Fin M, ∑ t₂ : Fin M, ∑ t₃ : Fin M, ∑ t₄ : Fin M, T t₁ t₂ t₃ t₄) / (M : ℝ) ^ 4 := by
    simp_rw [allocation_count_sub_mean M hM q, div_pow, ← mul_div_assoc, ← Finset.sum_div]
    congr 1
    have h4 (ω : Fin M → Fin 4) :
        (∑ t : Fin M, centeredInd q i (ω t)) ^ 4 =
          ∑ t₁ : Fin M, ∑ t₂ : Fin M, ∑ t₃ : Fin M, ∑ t₄ : Fin M,
            centeredInd q i (ω t₁) * centeredInd q i (ω t₂) *
            centeredInd q i (ω t₃) * centeredInd q i (ω t₄) := by
      let c (t : Fin M) := centeredInd q i (ω t)
      have hsq : (∑ t : Fin M, c t) ^ 2 = ∑ t₁ : Fin M, ∑ t₂ : Fin M, c t₁ * c t₂ := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t₁ _ => Finset.mul_sum ..
      calc (∑ t : Fin M, c t) ^ 4
          = ((∑ t : Fin M, c t) ^ 2) * ((∑ t : Fin M, c t) ^ 2) := by ring
        _ = (∑ t₁ : Fin M, ∑ t₂ : Fin M, c t₁ * c t₂) *
              (∑ t₃ : Fin M, ∑ t₄ : Fin M, c t₃ * c t₄) := by rw [hsq]
        _ = ∑ t₁ : Fin M, ∑ t₂ : Fin M, ∑ t₃ : Fin M, ∑ t₄ : Fin M,
              c t₁ * c t₂ * c t₃ * c t₄ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun t₁ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun t₂ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t₃ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t₄ _ => by ring
    simp_rw [h4, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t₃ _ => ?_
    rw [Finset.sum_comm]
  rw [hexpand, div_le_div_iff₀ (pow_pos hMp 4) (sq_pos_of_pos hMp)]
  let paired (p : (Fin M × Fin M) × (Fin M × Fin M)) : Prop :=
    (p.1.1 = p.1.2 ∧ p.2.1 = p.2.2) ∨
    (p.1.1 = p.2.1 ∧ p.1.2 = p.2.2) ∨
    (p.1.1 = p.2.2 ∧ p.1.2 = p.2.1)
  have hzero : ∀ t₁ t₂ t₃ t₄ : Fin M, ¬ paired ((t₁, t₂), (t₃, t₄)) → T t₁ t₂ t₃ t₄ = 0 := by
    intro t₁ t₂ t₃ t₄ hnp
    apply allocation_four_term_zero_of_unique q ht i
    by_cases h12 : t₁ = t₂
    · have h34 : t₃ ≠ t₄ := fun h => hnp (Or.inl ⟨h12, h⟩)
      by_cases h31 : t₃ = t₁
      · refine ⟨t₄, ?_⟩
        rw [ite_eq_right (by rintro rfl; exact h34 h31),
          ite_eq_right (by rintro rfl; exact h34 (h31.trans h12)),
          ite_eq_right h34, ite_eq_left rfl]
      · refine ⟨t₃, ?_⟩
        rw [ite_eq_right (Ne.symm h31), ite_eq_right (by rintro rfl; exact h31 h12.symm),
          ite_eq_left rfl, ite_eq_right h34.symm]
    · by_cases h13 : t₁ = t₃
      · have h24 : t₂ ≠ t₄ := fun h => hnp (Or.inr (Or.inl ⟨h13, h⟩))
        refine ⟨t₂, ?_⟩
        rw [ite_eq_right h12, ite_eq_left rfl,
          ite_eq_right (by rintro rfl; exact h12 h13), ite_eq_right h24.symm]
      · by_cases h14 : t₁ = t₄
        · have h23 : t₂ ≠ t₃ := fun h => hnp (Or.inr (Or.inr ⟨h14, h⟩))
          refine ⟨t₃, ?_⟩
          rw [ite_eq_right h13, ite_eq_right h23, ite_eq_left rfl,
            ite_eq_right (by rintro rfl; exact h13 h14)]
        · refine ⟨t₁, ?_⟩
          rw [ite_eq_left rfl, ite_eq_right (Ne.symm h12),
            ite_eq_right (Ne.symm h13), ite_eq_right (Ne.symm h14)]
  have hsum_le : (∑ t₁ : Fin M, ∑ t₂ : Fin M, ∑ t₃ : Fin M, ∑ t₄ : Fin M, T t₁ t₂ t₃ t₄) ≤
      3 * (M : ℝ) ^ 2 := by
    have hpt (t₁ t₂ t₃ t₄ : Fin M) : T t₁ t₂ t₃ t₄ ≤
        (if t₁ = t₂ ∧ t₃ = t₄ then (1 : ℝ) else 0) +
        (if t₁ = t₃ ∧ t₂ = t₄ then (1 : ℝ) else 0) +
        (if t₁ = t₄ ∧ t₂ = t₃ then (1 : ℝ) else 0) := by
      by_cases hp : paired ((t₁, t₂), (t₃, t₄))
      · have hle := allocation_four_term_le_one q hq ht i t₁ t₂ t₃ t₄
        rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hnn : 0 ≤ (if t₁ = t₃ ∧ t₂ = t₄ then (1 : ℝ) else 0) +
              (if t₁ = t₄ ∧ t₂ = t₃ then (1 : ℝ) else 0) := by
            apply add_nonneg <;> split_ifs <;> norm_num
          have h1' : (if t₁ = t₂ ∧ t₃ = t₄ then (1 : ℝ) else 0) = 1 := ite_eq_left ⟨h1, h2⟩
          rw [h1']; linarith
        · have hnn : 0 ≤ (if t₁ = t₂ ∧ t₃ = t₄ then (1 : ℝ) else 0) +
              (if t₁ = t₄ ∧ t₂ = t₃ then (1 : ℝ) else 0) := by
            apply add_nonneg <;> split_ifs <;> norm_num
          have h1' : (if t₁ = t₃ ∧ t₂ = t₄ then (1 : ℝ) else 0) = 1 := ite_eq_left ⟨h1, h2⟩
          rw [h1']; linarith
        · have hnn : 0 ≤ (if t₁ = t₂ ∧ t₃ = t₄ then (1 : ℝ) else 0) +
              (if t₁ = t₃ ∧ t₂ = t₄ then (1 : ℝ) else 0) := by
            apply add_nonneg <;> split_ifs <;> norm_num
          have h1' : (if t₁ = t₄ ∧ t₂ = t₃ then (1 : ℝ) else 0) = 1 := ite_eq_left ⟨h1, h2⟩
          rw [h1']; linarith
      · rw [hzero t₁ t₂ t₃ t₄ hp]
        apply add_nonneg (add_nonneg _ _) _ <;> split_ifs <;> norm_num
    have hite_and (P Q : Prop) [Decidable P] [Decidable Q] :
        (if P ∧ Q then (1 : ℝ) else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := by
      by_cases hP : P
      · by_cases hQ : Q <;> simp [hP, hQ]
      · simp [hP]
    have hdiag : (∑ x : Fin M, ∑ y : Fin M, if x = y then (1 : ℝ) else 0) = M := by simp
    calc
      _ ≤ ∑ t₁ : Fin M, ∑ t₂ : Fin M, ∑ t₃ : Fin M, ∑ t₄ : Fin M,
            ((if t₁ = t₂ ∧ t₃ = t₄ then (1 : ℝ) else 0) +
             (if t₁ = t₃ ∧ t₂ = t₄ then (1 : ℝ) else 0) +
             (if t₁ = t₄ ∧ t₂ = t₃ then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun t₁ _ => Finset.sum_le_sum fun t₂ _ =>
            Finset.sum_le_sum fun t₃ _ => Finset.sum_le_sum fun t₄ _ => hpt t₁ t₂ t₃ t₄
      _ = 3 * (M : ℝ) ^ 2 := by
          simp_rw [Finset.sum_add_distrib]
          have hA : (∑ t₁ : Fin M, ∑ t₂ : Fin M, ∑ t₃ : Fin M, ∑ t₄ : Fin M,
              if t₁ = t₂ ∧ t₃ = t₄ then (1 : ℝ) else 0) = (M : ℝ) ^ 2 := by
            simp_rw [hite_and, ← Finset.mul_sum, ← Finset.sum_mul, hdiag, sq]
          have hB : (∑ t₁ : Fin M, ∑ t₂ : Fin M, ∑ t₃ : Fin M, ∑ t₄ : Fin M,
              if t₁ = t₃ ∧ t₂ = t₄ then (1 : ℝ) else 0) = (M : ℝ) ^ 2 := by
            have hsw : ∀ t₁ : Fin M, (∑ t₂ : Fin M, ∑ t₃ : Fin M, ∑ t₄ : Fin M,
                if t₁ = t₃ ∧ t₂ = t₄ then (1 : ℝ) else 0) =
                ∑ t₃ : Fin M, ∑ t₂ : Fin M, ∑ t₄ : Fin M,
                  if t₁ = t₃ ∧ t₂ = t₄ then (1 : ℝ) else 0 := fun _ => Finset.sum_comm
            simp_rw [hsw]
            exact hA
          have hC : (∑ t₁ : Fin M, ∑ t₂ : Fin M, ∑ t₃ : Fin M, ∑ t₄ : Fin M,
              if t₁ = t₄ ∧ t₂ = t₃ then (1 : ℝ) else 0) = (M : ℝ) ^ 2 := by
            have hsw1 : ∀ t₁ t₂ : Fin M, (∑ t₃ : Fin M, ∑ t₄ : Fin M,
                if t₁ = t₄ ∧ t₂ = t₃ then (1 : ℝ) else 0) =
                ∑ t₄ : Fin M, ∑ t₃ : Fin M, if t₁ = t₄ ∧ t₂ = t₃ then (1 : ℝ) else 0 :=
              fun _ _ => Finset.sum_comm
            have hsw2 : ∀ t₁ : Fin M, (∑ t₂ : Fin M, ∑ t₄ : Fin M, ∑ t₃ : Fin M,
                if t₁ = t₄ ∧ t₂ = t₃ then (1 : ℝ) else 0) =
                ∑ t₄ : Fin M, ∑ t₂ : Fin M, ∑ t₃ : Fin M,
                  if t₁ = t₄ ∧ t₂ = t₃ then (1 : ℝ) else 0 := fun _ => Finset.sum_comm
            simp_rw [hsw1, hsw2]
            exact hA
          rw [hA, hB, hC]; ring
  nlinarith [sq_nonneg (M : ℝ)]

/-! ### Pure algebraic second-order Taylor remainder for multivariate polynomials -/

/-- Second-order Taylor remainder of `f : MvPolynomial G ℝ` at `q` with increment `Δ`. -/
def polyTaylorRem (f : MvPolynomial G ℝ) (q Δ : G → ℝ) : ℝ :=
  eval (q + Δ) f - eval q f - (∑ g, eval q (pderiv g f) * Δ g) -
    (1 / 2 : ℝ) * ∑ g, ∑ h, eval q (pderiv g (pderiv h f)) * Δ g * Δ h

private theorem triple_prod_le_sum_cube {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  have h1 : a * b * c ≤ max a (max b c) ^ 3 := by
    have hm1 : a ≤ max a (max b c) := le_max_left _ _
    have hm2 : b ≤ max a (max b c) := (le_max_left _ _).trans (le_max_right _ _)
    have hm3 : c ≤ max a (max b c) := (le_max_right _ _).trans (le_max_right _ _)
    have hm0 : 0 ≤ max a (max b c) := ha.trans hm1
    calc
      a * b * c ≤ max a (max b c) * max a (max b c) * max a (max b c) :=
        mul_le_mul (mul_le_mul hm1 hm2 hb hm0) hm3 hc (mul_nonneg hm0 hm0)
      _ = max a (max b c) ^ 3 := by ring
  have h2 : max a (max b c) ^ 3 ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
    rcases le_total b c with hbc | hcb
    · rw [max_eq_right hbc]
      rcases le_total a c with hac | hca
      · rw [max_eq_right hac]; nlinarith [pow_nonneg ha 3, pow_nonneg hb 3]
      · rw [max_eq_left hca]; nlinarith [pow_nonneg hb 3, pow_nonneg hc 3]
    · rw [max_eq_left hcb]
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab]; nlinarith [pow_nonneg ha 3, pow_nonneg hc 3]
      · rw [max_eq_left hba]; nlinarith [pow_nonneg hb 3, pow_nonneg hc 3]
  exact h1.trans h2

private theorem polyTaylorRem_mul_X (f : MvPolynomial G ℝ) (k : G) (q Δ : G → ℝ) :
    polyTaylorRem (f * X k) q Δ =
      polyTaylorRem f q Δ * (q k + Δ k) +
      ((1 / 2 : ℝ) * ∑ g, ∑ h, eval q (pderiv g (pderiv h f)) * Δ g * Δ h) * Δ k := by
  unfold polyTaylorRem
  have hev : eval (q + Δ) (f * X k) = eval (q + Δ) f * (q k + Δ k) := by simp
  have hev0 : eval q (f * X k) = eval q f * q k := by simp
  have hd1 (g : G) : eval q (pderiv g (f * X k)) =
      eval q (pderiv g f) * q k + eval q f * (if k = g then (1 : ℝ) else 0) := by
    rw [pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul, map_mul, eval_X,
      apply_ite (eval q), map_one, map_zero]
  have hd2 (g h : G) : eval q (pderiv g (pderiv h (f * X k))) =
      eval q (pderiv g (pderiv h f)) * q k +
      eval q (pderiv g f) * (if k = h then (1 : ℝ) else 0) +
      eval q (pderiv h f) * (if k = g then (1 : ℝ) else 0) := by
    rw [pderiv_mul, pderiv_X, Pi.single_apply, map_add, pderiv_mul, pderiv_mul, pderiv_X,
      Pi.single_apply]
    have hite : pderiv g (if k = h then (1 : MvPolynomial G ℝ) else 0) = 0 := by
      split_ifs
      · exact pderiv_one
      · exact map_zero _
    rw [hite]
    simp only [map_add, map_mul, eval_X, apply_ite (eval q), map_one, map_zero]
    ring
  have hsum1 : (∑ g, eval q (pderiv g (f * X k)) * Δ g) =
      (∑ g, eval q (pderiv g f) * Δ g) * q k + eval q f * Δ k := by
    simp_rw [hd1, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun g _ => by ring
    · rw [Finset.sum_eq_single k]
      · simp
      · intro g _ hgk; simp [Ne.symm hgk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hsum2 : (∑ g, ∑ h, eval q (pderiv g (pderiv h (f * X k))) * Δ g * Δ h) =
      (∑ g, ∑ h, eval q (pderiv g (pderiv h f)) * Δ g * Δ h) * q k +
      2 * (∑ g, eval q (pderiv g f) * Δ g) * Δ k := by
    simp_rw [hd2, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    have hA : (∑ g, ∑ h, eval q (pderiv g (pderiv h f)) * q k * Δ g * Δ h) =
        ∑ g, ∑ h, eval q (pderiv g (pderiv h f)) * Δ g * Δ h * q k :=
      Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => by ring
    have hB : (∑ g, ∑ h, eval q (pderiv g f) * (if k = h then (1 : ℝ) else 0) * Δ g * Δ h) =
        (∑ g, eval q (pderiv g f) * Δ g) * Δ k := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro h _ hhk; simp [Ne.symm hhk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have hC : (∑ g, ∑ h, eval q (pderiv h f) * (if k = g then (1 : ℝ) else 0) * Δ g * Δ h) =
        (∑ h, eval q (pderiv h f) * Δ h) * Δ k := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_eq_single k]
      · simp; ring
      · intro g _ hgk; simp [Ne.symm hgk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rw [hA, hB, hC]
    ring
  rw [hev, hev0, hsum1, hsum2]
  ring

theorem exists_polyTaylorRem (f : MvPolynomial G ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ cube G, ∀ Δ : G → ℝ, (∀ g, |Δ g| ≤ 1) →
      |polyTaylorRem f q Δ| ≤ C * ∑ g, |Δ g| ^ 3 := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, le_rfl, fun q _ Δ _ => ?_⟩
    have h0 : ∀ g : G, pderiv g (C a) = 0 := fun _ => pderiv_C
    simp only [polyTaylorRem, eval_C, h0, map_zero, zero_mul, Finset.sum_const_zero, mul_zero,
      sub_self, abs_zero, le_rfl]
  | add f₁ f₂ ih₁ ih₂ =>
    obtain ⟨C₁, hC₁, hb₁⟩ := ih₁
    obtain ⟨C₂, hC₂, hb₂⟩ := ih₂
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun q hq Δ hΔ => ?_⟩
    have hadd : polyTaylorRem (f₁ + f₂) q Δ = polyTaylorRem f₁ q Δ + polyTaylorRem f₂ q Δ := by
      unfold polyTaylorRem
      simp only [map_add, add_mul, Finset.sum_add_distrib, mul_add]
      ring
    rw [hadd, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hb₁ q hq Δ hΔ) (hb₂ q hq Δ hΔ))
  | mul_X f k ih =>
    obtain ⟨C, hC, hb⟩ := ih
    have hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ g h : G, ∀ q ∈ cube G, |eval q (pderiv g (pderiv h f))| ≤ B := by
      have hpair : ∀ p : G × G, ∃ B : ℝ, ∀ q ∈ cube G,
          |eval q (pderiv p.1 (pderiv p.2 f))| ≤ B := fun p => by
        obtain ⟨B, hB⟩ := isCompact_cube.exists_bound_of_continuousOn
          ((MvPolynomial.continuous_eval (pderiv p.1 (pderiv p.2 f))).continuousOn (s := cube G))
        exact ⟨B, fun q hq => by simpa [Real.norm_eq_abs] using hB q hq⟩
      choose B hB using hpair
      refine ⟨max 0 (Finset.univ.sup' Finset.univ_nonempty B), le_max_left _ _, fun g h q hq => ?_⟩
      exact (hB (g, h) q hq).trans
        ((Finset.le_sup' B (Finset.mem_univ (g, h))).trans (le_max_right _ _))
    obtain ⟨B, hB0, hB⟩ := hB
    refine ⟨2 * C + (1 / 2 : ℝ) * B * (3 * (Fintype.card G : ℝ) ^ 2), by positivity,
      fun q hq Δ hΔ => ?_⟩
    rw [polyTaylorRem_mul_X]
    have hqk : |q k + Δ k| ≤ 2 := by
      have hq1 := hq k (Set.mem_univ _)
      have hdk := hΔ k
      rw [abs_le] at hdk ⊢
      constructor <;> linarith [hq1.1, hq1.2]
    have h1 : |polyTaylorRem f q Δ * (q k + Δ k)| ≤ (2 * C) * ∑ g, |Δ g| ^ 3 := by
      rw [abs_mul]
      calc
        |polyTaylorRem f q Δ| * |q k + Δ k| ≤ (C * ∑ g, |Δ g| ^ 3) * 2 :=
          mul_le_mul (hb q hq Δ hΔ) hqk (abs_nonneg _)
            (mul_nonneg hC (Finset.sum_nonneg fun g _ => by positivity))
        _ = (2 * C) * ∑ g, |Δ g| ^ 3 := by ring
    have hsum_bd : |((1 / 2 : ℝ) * ∑ g, ∑ h, eval q (pderiv g (pderiv h f)) * Δ g * Δ h) * Δ k| ≤
        ((1 / 2 : ℝ) * B * (3 * (Fintype.card G : ℝ) ^ 2)) * ∑ g, |Δ g| ^ 3 := by
      have htri : ∀ g h : G, |Δ g| * |Δ h| * |Δ k| ≤ ∑ u : G, 3 * |Δ u| ^ 3 := by
        intro g h
        have h3 := triple_prod_le_sum_cube (abs_nonneg (Δ g)) (abs_nonneg (Δ h)) (abs_nonneg (Δ k))
        have hg : |Δ g| ^ 3 ≤ ∑ u : G, |Δ u| ^ 3 :=
          Finset.single_le_sum (f := fun u => |Δ u| ^ 3)
            (fun u _ => by positivity) (Finset.mem_univ g)
        have hh : |Δ h| ^ 3 ≤ ∑ u : G, |Δ u| ^ 3 :=
          Finset.single_le_sum (f := fun u => |Δ u| ^ 3)
            (fun u _ => by positivity) (Finset.mem_univ h)
        have hk : |Δ k| ^ 3 ≤ ∑ u : G, |Δ u| ^ 3 :=
          Finset.single_le_sum (f := fun u => |Δ u| ^ 3)
            (fun u _ => by positivity) (Finset.mem_univ k)
        rw [← Finset.mul_sum]
        linarith
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      calc
        (1 / 2 : ℝ) * |∑ g, ∑ h, eval q (pderiv g (pderiv h f)) * Δ g * Δ h| * |Δ k|
            ≤ (1 / 2 : ℝ) * (∑ g, ∑ h, |eval q (pderiv g (pderiv h f)) * Δ g * Δ h|) * |Δ k| := by
              gcongr
              exact (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun g _ => Finset.abs_sum_le_sum_abs _ _)
        _ = (1 / 2 : ℝ) * ∑ g, ∑ h, |eval q (pderiv g (pderiv h f))| * (|Δ g| * |Δ h| * |Δ k|) := by
              rw [mul_assoc, Finset.sum_mul]
              congr 1
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun h _ => ?_
              simp only [abs_mul]; ring
        _ ≤ (1 / 2 : ℝ) * ∑ _g : G, ∑ _h : G, B * (∑ u : G, 3 * |Δ u| ^ 3) := by
              gcongr with g _ h _
              · exact hB g h q hq
              · exact htri g h
        _ = ((1 / 2 : ℝ) * B * (3 * (Fintype.card G : ℝ) ^ 2)) * ∑ u : G, |Δ u| ^ 3 := by
              simp [Finset.mul_sum, sq]; ring
    exact (abs_add_le _ _).trans (by rw [add_mul]; exact add_le_add h1 hsum_bd)

/-! ### Uniform polynomial generator limit and moment bounds for `ldWFChain` -/

private theorem abs_cube_le_fourth_add_sq {u δ : ℝ} (hδ : 0 < δ) :
    |u| ^ 3 ≤ u ^ 4 / δ + δ * u ^ 2 := by
  have h0 : 0 ≤ (u ^ 2 - δ * |u|) ^ 2 := sq_nonneg _
  have h1 : 2 * δ * |u| ^ 3 ≤ u ^ 4 + δ ^ 2 * u ^ 2 := by
    have ha : |u| ^ 2 = u ^ 2 := sq_abs u
    have h4 : |u| ^ 3 = u ^ 2 * |u| := by rw [pow_succ, ha]
    nlinarith [h0, ha, h4]
  have h2 : |u| ^ 3 ≤ (u ^ 4 + δ ^ 2 * u ^ 2) / (2 * δ) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  have h3 : (u ^ 4 + δ ^ 2 * u ^ 2) / (2 * δ) ≤ u ^ 4 / δ + δ * u ^ 2 := by
    have hu4 : 0 ≤ u ^ 4 / δ := by positivity
    have hu2 : 0 ≤ δ * u ^ 2 := by positivity
    have he : (u ^ 4 + δ ^ 2 * u ^ 2) / (2 * δ) = (u ^ 4 / δ + δ * u ^ 2) / 2 := by
      field_simp
    rw [he]; linarith
  exact h2.trans h3

theorem ldWFChain_durrettGenerator_limit
    (M : ℕ → ℕ) (hM : ∀ n, 0 < M n) (hMtop : Tendsto (fun n => (M n : ℝ)) atTop atTop)
    (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n ≤ 1) {R : ℝ}
    (hR : Tendsto (fun n => (M n : ℝ) * r n) atTop (𝓝 R))
    (f : MvPolynomial G ℝ) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ a : AlleleCounts (M n) 4,
      |(M n : ℝ) * ((ldWFChain (M n) (hM n) (r n) 0 (hr0 n) (hr1 n) le_rfl (by norm_num)).expect
          (fun b => eval (wfGameteFreq (M n) b) f) a - eval (wfGameteFreq (M n) a) f) -
        durrettFourGameteGeneratorAt R f (wfGameteFreq (M n) a)| ≤ ε := by
  intro ε hε
  obtain ⟨Cf, hCf0, hrem⟩ := exists_polyTaylorRem f
  have hr_zero : Tendsto r atTop (𝓝 0) := by
    have hinv : Tendsto (fun n => ((M n : ℝ))⁻¹) atTop (𝓝 0) := hMtop.inv_tendsto_atTop
    have hmul := hR.mul hinv
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [hMtop.eventually_gt_atTop 0] with n hn
    rw [mul_right_comm, mul_inv_cancel₀ hn.ne', one_mul]
  -- Uniform continuity of the diffusion coefficient polynomial on `cube G`
  let diffTerm (z : G → ℝ) : ℝ :=
    (1 / 2 : ℝ) * ∑ g : G, ∑ h : G, z g * ((if h = g then 1 else 0) - z h) *
      eval z (pderiv g (pderiv h f))
  have hdiffCont : Continuous diffTerm := by
    unfold diffTerm
    apply continuous_const.mul
    refine continuous_finsetSum _ fun g _ => continuous_finsetSum _ fun h _ => ?_
    have hg : Continuous (fun z : G → ℝ => z g * ((if h = g then 1 else 0) - z h)) := by fun_prop
    exact hg.mul (MvPolynomial.continuous_eval _)
  have hdiffUC := isCompact_cube.uniformContinuousOn_of_continuous
    (hdiffCont.continuousOn (s := cube G))
  rw [Metric.uniformContinuousOn_iff_le] at hdiffUC
  obtain ⟨η, hη, hdiffη⟩ := hdiffUC (ε / 4) (by positivity)
  -- Uniform bounds on first and second partial derivatives on `cube G`
  have hB1 : ∃ B1 : ℝ, 0 ≤ B1 ∧ ∀ g : G, ∀ z ∈ cube G, |eval z (pderiv g f)| ≤ B1 := by
    have hp : ∀ g : G, ∃ B : ℝ, ∀ z ∈ cube G, |eval z (pderiv g f)| ≤ B := fun g => by
      obtain ⟨B, hB⟩ := isCompact_cube.exists_bound_of_continuousOn
        ((MvPolynomial.continuous_eval (pderiv g f)).continuousOn (s := cube G))
      exact ⟨B, fun z hz => by simpa [Real.norm_eq_abs] using hB z hz⟩
    choose B hB using hp
    refine ⟨max 0 (Finset.univ.sup' Finset.univ_nonempty B), le_max_left _ _, fun g z hz => ?_⟩
    exact (hB g z hz).trans ((Finset.le_sup' B (mem_univ g)).trans (le_max_right _ _))
  obtain ⟨B1, hB10, hB1⟩ := hB1
  have hB2 : ∃ B2 : ℝ, 0 ≤ B2 ∧ ∀ g h : G, ∀ z ∈ cube G,
      |eval z (pderiv g (pderiv h f))| ≤ B2 := by
    have hp : ∀ p : G × G, ∃ B : ℝ, ∀ z ∈ cube G,
        |eval z (pderiv p.1 (pderiv p.2 f))| ≤ B := fun p => by
      obtain ⟨B, hB⟩ := isCompact_cube.exists_bound_of_continuousOn
        ((MvPolynomial.continuous_eval (pderiv p.1 (pderiv p.2 f))).continuousOn (s := cube G))
      exact ⟨B, fun z hz => by simpa [Real.norm_eq_abs] using hB z hz⟩
    choose B hB using hp
    refine ⟨max 0 (Finset.univ.sup' Finset.univ_nonempty B), le_max_left _ _, fun g h z hz => ?_⟩
    exact (hB (g, h) z hz).trans ((Finset.le_sup' B (mem_univ (g, h))).trans (le_max_right _ _))
  obtain ⟨B2, hB20, hB2⟩ := hB2
  -- Choose AM-GM cutoff `δ > 0` for the cubic sampling remainder
  let δ : ℝ := ε / (8 * (Cf + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hterm1 : ∀ᶠ n in atTop, Cf * (4 * (3 / ((M n : ℝ) * δ))) ≤ ε / 8 := by
    have hz : Tendsto (fun n => Cf * (4 * (3 / ((M n : ℝ) * δ)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => (M n : ℝ) * δ) atTop atTop :=
        hMtop.atTop_mul_const hδ
      have h2 : Tendsto (fun n => 3 / ((M n : ℝ) * δ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop h1
      simpa using (h2.const_mul 4).const_mul Cf
    exact hz.eventually (ge_mem_nhds (by positivity))
  have hterm2 : ∀ᶠ n in atTop, 4 * B1 * |(M n : ℝ) * r n - R| ≤ ε / 4 := by
    have hz : Tendsto (fun n => 4 * B1 * |(M n : ℝ) * r n - R|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => |(M n : ℝ) * r n - R|) atTop (𝓝 0) := by
        simpa [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hR
      simpa using h1.const_mul (4 * B1)
    exact hz.eventually (ge_mem_nhds (by positivity))
  have hterm3 : ∀ᶠ n in atTop, (8 * B2 + 4 * Cf) * ((M n : ℝ) * r n * r n) ≤ ε / 4 := by
    have hz : Tendsto (fun n => (8 * B2 + 4 * Cf) * ((M n : ℝ) * r n * r n)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => (M n : ℝ) * r n * r n) atTop (𝓝 0) := by
        simpa using hR.mul hr_zero
      simpa using h1.const_mul (8 * B2 + 4 * Cf)
    exact hz.eventually (ge_mem_nhds (by positivity))
  filter_upwards [hr_zero.eventually (ge_mem_nhds hη), hterm1, hterm2, hterm3]
    with n hrη h1 h2 h3 a
  let z : G → ℝ := wfGameteFreq (M n) a
  let gq := forcedGametes (r n) 0 (countGametes (M n) a)
  let q : G → ℝ := fun g => Dynamics.TwoLocusSelection.vector gq (gameteEquiv g)
  have hzCube : z ∈ cube G := wfGameteFreq_mem_cube (hM n) a
  have hgqDist := forced_gametes_distribution (r n) 0 (countGametes (M n) a)
    (hr0 n) (hr1 n) le_rfl (by norm_num)
    (fun i => by fin_cases i <;> change 0 ≤ (_ : ℝ) / M n <;> positivity)
    (count_gametes_total (M n) (hM n) a)
  have hqCube : q ∈ cube G := by
    intro g _
    refine ⟨hgqDist.1 _, ?_⟩
    exact (Finset.single_le_sum (fun j _ => hgqDist.1 j) (mem_univ _)).trans_eq
      (sum_vector_eq_one hgqDist.2)
  have hqz : ∀ g : G, q g - z g = -durrettRecombinationSign g * r n * durrettFourGameteLD z := by
    intro g
    have he := recombine_vector_eq (hM n) (r n) a g
    change q g = z g - durrettRecombinationSign g * r n * durrettFourGameteLD z at he
    linarith
  have hqz_le : ∀ g : G, |q g - z g| ≤ r n := by
    intro g
    rw [hqz g, abs_mul, abs_mul, abs_neg, abs_of_nonneg (hr0 n)]
    have hs : |durrettRecombinationSign g| = 1 := by
      unfold durrettRecombinationSign; split_ifs <;> norm_num
    have hD := abs_durrettFourGameteLD_le_one hzCube
    rw [hs, one_mul]
    nlinarith [hr0 n]
  have hdist_qz : dist q z ≤ η := by
    refine (dist_pi_le_iff hη.le).2 fun g => ?_
    rw [Real.dist_eq]
    exact (hqz_le g).trans hrη
  -- Step 1: Sampling expectation vs `eval q f + diffTerm q / M n`
  have hsamp : (ldWFChain (M n) (hM n) (r n) 0 (hr0 n) (hr1 n) le_rfl (by norm_num)).expect
      (fun b => eval (wfGameteFreq (M n) b) f) a =
      eval q f + diffTerm q / (M n : ℝ) +
        samplingExpectation (M n) gq (fun b => polyTaylorRem f q (wfGameteFreq (M n) b - q)) := by
    change samplingExpectation (M n) gq (fun b => eval (wfGameteFreq (M n) b) f) = _
    have hsplit (b : AlleleCounts (M n) 4) :
        eval (wfGameteFreq (M n) b) f =
          eval q f + (∑ g, eval q (pderiv g f) * (wfGameteFreq (M n) b g - q g)) +
          (1 / 2 : ℝ) * ∑ g, ∑ h, eval q (pderiv g (pderiv h f)) *
            (wfGameteFreq (M n) b g - q g) * (wfGameteFreq (M n) b h - q h) +
          polyTaylorRem f q (wfGameteFreq (M n) b - q) := by
      unfold polyTaylorRem
      have he : q + (wfGameteFreq (M n) b - q) = wfGameteFreq (M n) b := add_sub_cancel _ _
      rw [he]
      simp only [Pi.sub_apply]
      ring
    unfold samplingExpectation
    simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
    have hprob := sampling_kernel_distribution (M n) gq hgqDist.1 hgqDist.2
    have h0 : ∑ b, samplingKernel (M n) gq b * eval q f = eval q f := by
      rw [← Finset.sum_mul, hprob.2, one_mul]
    have hlin : ∑ b, samplingKernel (M n) gq b *
        (∑ g, eval q (pderiv g f) * (wfGameteFreq (M n) b g - q g)) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun g _ => ?_
      have h := sampling_expect_centered_zero (hM n) gq hgqDist.2 (gameteEquiv g)
      unfold samplingExpectation at h
      have heq : (∑ b, samplingKernel (M n) gq b *
          (eval q (pderiv g f) * (wfGameteFreq (M n) b g - q g))) =
          eval q (pderiv g f) * ∑ b, samplingKernel (M n) gq b *
            (((b.val (gameteEquiv g) : ℕ) : ℝ) / M n -
              Dynamics.TwoLocusSelection.vector gq (gameteEquiv g)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by simp only [wfGameteFreq, q]; ring
      rw [heq, h, mul_zero]
    have hquad : ∑ b, samplingKernel (M n) gq b *
        ((1 / 2 : ℝ) * ∑ g, ∑ h, eval q (pderiv g (pderiv h f)) *
          (wfGameteFreq (M n) b g - q g) * (wfGameteFreq (M n) b h - q h)) =
        diffTerm q / (M n : ℝ) := by
      simp_rw [← mul_assoc (samplingKernel (M n) gq _), Finset.mul_sum]
      rw [Finset.sum_comm]
      unfold diffTerm
      rw [mul_div_assoc, Finset.sum_div]
      rw [show (1 / 2 : ℝ) * ∑ g : G, (∑ h : G, q g * ((if h = g then 1 else 0) - q h) *
            eval q (pderiv g (pderiv h f))) / (M n : ℝ) =
          ∑ g : G, ∑ h : G, (1 / 2 : ℝ) * eval q (pderiv g (pderiv h f)) *
            (q g * ((if h = g then 1 else 0) - q h) / (M n : ℝ)) by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => by ring]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      have hcov := sampling_expect_centered_mul (hM n) gq hgqDist.2 (gameteEquiv g) (gameteEquiv h)
      unfold samplingExpectation at hcov
      have hite : (if gameteEquiv h = gameteEquiv g then (1 : ℝ) else 0) =
          if h = g then 1 else 0 := by simp [gameteEquiv.injective.eq_iff]
      rw [hite] at hcov
      have heq : (∑ b, samplingKernel (M n) gq b * (1 / 2 : ℝ) *
          (eval q (pderiv g (pderiv h f)) * (wfGameteFreq (M n) b g - q g) *
            (wfGameteFreq (M n) b h - q h))) =
          (1 / 2 : ℝ) * eval q (pderiv g (pderiv h f)) *
            ∑ b, samplingKernel (M n) gq b *
              ((((b.val (gameteEquiv g) : ℕ) : ℝ) / M n -
                  Dynamics.TwoLocusSelection.vector gq (gameteEquiv g)) *
               (((b.val (gameteEquiv h) : ℕ) : ℝ) / M n -
                  Dynamics.TwoLocusSelection.vector gq (gameteEquiv h))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by simp only [wfGameteFreq, q]; ring
      rw [heq, hcov]
    rw [h0, hlin, add_zero, hquad]
  -- Step 2: Bound the cubic sampling remainder
  have hrem_samp : |(M n : ℝ) * samplingExpectation (M n) gq
      (fun b => polyTaylorRem f q (wfGameteFreq (M n) b - q))| ≤ ε / 4 := by
    have hMp : (0 : ℝ) < M n := Nat.cast_pos.mpr (hM n)
    have hprob := sampling_kernel_distribution (M n) gq hgqDist.1 hgqDist.2
    have hbd (b : AlleleCounts (M n) 4) :
        |polyTaylorRem f q (wfGameteFreq (M n) b - q)| ≤
          Cf * ∑ g : G, ((wfGameteFreq (M n) b g - q g) ^ 4 / δ +
            δ * (wfGameteFreq (M n) b g - q g) ^ 2) := by
      have hΔ : ∀ g : G, |(wfGameteFreq (M n) b - q) g| ≤ 1 := fun g => by
        have hb1 := wfGameteFreq_mem_cube (hM n) b g (Set.mem_univ _)
        have hq1 := hqCube g (Set.mem_univ _)
        simp only [Pi.sub_apply, abs_le]
        constructor <;> linarith [hb1.1, hb1.2, hq1.1, hq1.2]
      refine (hrem q hqCube _ hΔ).trans ?_
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => ?_) hCf0
      exact abs_cube_le_fourth_add_sq hδ
    rw [abs_mul, abs_of_pos hMp]
    calc
      (M n : ℝ) * |samplingExpectation (M n) gq
          (fun b => polyTaylorRem f q (wfGameteFreq (M n) b - q))|
          ≤ (M n : ℝ) * samplingExpectation (M n) gq
              (fun b => |polyTaylorRem f q (wfGameteFreq (M n) b - q)|) := by
            gcongr
            unfold samplingExpectation
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
            rw [abs_mul, abs_of_nonneg (hprob.1 b)]
      _ ≤ (M n : ℝ) * (Cf * ∑ g : G,
            (samplingExpectation (M n) gq (fun b => (wfGameteFreq (M n) b g - q g) ^ 4) / δ +
             δ * samplingExpectation (M n) gq (fun b => (wfGameteFreq (M n) b g - q g) ^ 2))) := by
            gcongr
            unfold samplingExpectation
            calc
              _ ≤ ∑ b, samplingKernel (M n) gq b * (Cf * ∑ g : G,
                    ((wfGameteFreq (M n) b g - q g) ^ 4 / δ +
                      δ * (wfGameteFreq (M n) b g - q g) ^ 2)) :=
                Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hbd b) (hprob.1 b)
              _ = ∑ b, ∑ g : G, samplingKernel (M n) gq b * (Cf *
                    ((wfGameteFreq (M n) b g - q g) ^ 4 / δ +
                      δ * (wfGameteFreq (M n) b g - q g) ^ 2)) := by
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
              _ = ∑ g : G, ∑ b, samplingKernel (M n) gq b * (Cf *
                    ((wfGameteFreq (M n) b g - q g) ^ 4 / δ +
                      δ * (wfGameteFreq (M n) b g - q g) ^ 2)) := Finset.sum_comm
              _ = Cf * ∑ g : G,
                    ((∑ b, samplingKernel (M n) gq b * (wfGameteFreq (M n) b g - q g) ^ 4) / δ +
                      δ * ∑ b, samplingKernel (M n) gq b * (wfGameteFreq (M n) b g - q g) ^ 2) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun g _ => ?_
                rw [mul_add, Finset.sum_div, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
                  ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun b _ => by ring
      _ ≤ Cf * (4 * (3 / ((M n : ℝ) * δ)) + δ) := by
            have hg_le (g : G) :
                (M n : ℝ) * (samplingExpectation (M n) gq
                    (fun b => (wfGameteFreq (M n) b g - q g) ^ 4) / δ +
                  δ * samplingExpectation (M n) gq
                    (fun b => (wfGameteFreq (M n) b g - q g) ^ 2)) ≤
                3 / ((M n : ℝ) * δ) + δ / 4 := by
              have h4 := sampling_expect_centered_pow_four_le (hM n) gq hgqDist.1 hgqDist.2
                (gameteEquiv g)
              have h2 := sampling_expect_centered_mul (hM n) gq hgqDist.2
                (gameteEquiv g) (gameteEquiv g)
              have h2' : samplingExpectation (M n) gq
                  (fun b => (wfGameteFreq (M n) b g - q g) ^ 2) ≤ (1 / 4 : ℝ) / M n := by
                have heq : samplingExpectation (M n) gq
                    (fun b => (wfGameteFreq (M n) b g - q g) ^ 2) =
                    q g * (1 - q g) / (M n : ℝ) := by
                  simpa [sq, wfGameteFreq, q] using h2
                rw [heq]
                have hvar : q g * (1 - q g) ≤ 1 / 4 := by nlinarith [sq_nonneg (q g - 1 / 2)]
                exact div_le_div_of_nonneg_right hvar hMp.le
              have h4' : samplingExpectation (M n) gq
                  (fun b => (wfGameteFreq (M n) b g - q g) ^ 4) ≤ 3 / (M n : ℝ) ^ 2 := by
                simpa [wfGameteFreq, q] using h4
              calc
                (M n : ℝ) * (samplingExpectation (M n) gq
                    (fun b => (wfGameteFreq (M n) b g - q g) ^ 4) / δ +
                  δ * samplingExpectation (M n) gq
                    (fun b => (wfGameteFreq (M n) b g - q g) ^ 2))
                    ≤ (M n : ℝ) * ((3 / (M n : ℝ) ^ 2) / δ + δ * ((1 / 4 : ℝ) / M n)) := by
                      gcongr
                _ = 3 / ((M n : ℝ) * δ) + δ / 4 := by field_simp
            rw [← mul_assoc, mul_comm (M n : ℝ) Cf, mul_assoc, Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ hCf0
            calc
              _ ≤ ∑ _g : G, (3 / ((M n : ℝ) * δ) + δ / 4) :=
                Finset.sum_le_sum fun g _ => hg_le g
              _ = 4 * (3 / ((M n : ℝ) * δ)) + δ := by
                simp; ring
      _ ≤ ε / 4 := by
            have hδCf : Cf * δ ≤ ε / 8 := by
              dsimp [δ]
              rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (Cf + 1))]
              nlinarith
            nlinarith [h1, hδCf]
  -- Step 3: Bound deterministic drift error `M n * (eval q f - eval z f) - drift(z)`
  have hdrift_err : |(M n : ℝ) * (eval q f - eval z f) -
      ∑ g : G, (-durrettRecombinationSign g * R * durrettFourGameteLD z) *
        eval z (pderiv g f)| ≤ ε / 2 := by
    have hq_tay : eval q f - eval z f =
        (∑ g : G, eval z (pderiv g f) * (q g - z g)) +
        (1 / 2 : ℝ) * ∑ g : G, ∑ h : G, eval z (pderiv g (pderiv h f)) * (q g - z g) * (q h - z h) +
        polyTaylorRem f z (q - z) := by
      unfold polyTaylorRem
      have he : z + (q - z) = q := add_sub_cancel _ _
      rw [he]
      simp only [Pi.sub_apply]
      ring
    rw [hq_tay, mul_add, mul_add]
    have hlin_err : |(M n : ℝ) * (∑ g : G, eval z (pderiv g f) * (q g - z g)) -
        ∑ g : G, (-durrettRecombinationSign g * R * durrettFourGameteLD z) *
          eval z (pderiv g f)| ≤ ε / 4 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _g : G, B1 * |(M n : ℝ) * r n - R| := by
            refine Finset.sum_le_sum fun g _ => ?_
            rw [hqz g]
            have he : (M n : ℝ) * (eval z (pderiv g f) *
                (-durrettRecombinationSign g * r n * durrettFourGameteLD z)) -
                (-durrettRecombinationSign g * R * durrettFourGameteLD z) *
                  eval z (pderiv g f) =
                (-durrettRecombinationSign g * durrettFourGameteLD z) *
                  eval z (pderiv g f) * ((M n : ℝ) * r n - R) := by ring
            rw [he, abs_mul, abs_mul, abs_mul, abs_neg]
            have hs : |durrettRecombinationSign g| = 1 := by
              unfold durrettRecombinationSign; split_ifs <;> norm_num
            have hD := abs_durrettFourGameteLD_le_one hzCube
            have hB := hB1 g z hzCube
            rw [hs, one_mul]
            have hdb : |durrettFourGameteLD z| * |eval z (pderiv g f)| ≤ B1 :=
              (mul_le_of_le_one_left (abs_nonneg _) hD).trans hB
            exact mul_le_mul_of_nonneg_right hdb (abs_nonneg _)
        _ = 4 * B1 * |(M n : ℝ) * r n - R| := by
            simp; ring
        _ ≤ ε / 4 := h2
    have hhot_err : |(M n : ℝ) * ((1 / 2 : ℝ) *
          ∑ g : G, ∑ h : G, eval z (pderiv g (pderiv h f)) * (q g - z g) * (q h - z h)) +
        (M n : ℝ) * polyTaylorRem f z (q - z)| ≤ ε / 4 := by
      have hMp : (0 : ℝ) < M n := Nat.cast_pos.mpr (hM n)
      have hq2 : |(M n : ℝ) * ((1 / 2 : ℝ) *
          ∑ g : G, ∑ h : G, eval z (pderiv g (pderiv h f)) * (q g - z g) * (q h - z h))| ≤
          8 * B2 * ((M n : ℝ) * r n * r n) := by
        rw [abs_mul, abs_of_pos hMp, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        calc
          _ ≤ (M n : ℝ) * ((1 / 2 : ℝ) * ∑ g : G, ∑ h : G,
                |eval z (pderiv g (pderiv h f)) * (q g - z g) * (q h - z h)|) := by
              gcongr
              exact (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun g _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ (M n : ℝ) * ((1 / 2 : ℝ) * ∑ _g : G, ∑ _h : G, B2 * (r n * r n)) := by
              gcongr with g _ h _
              rw [abs_mul, abs_mul, ← mul_assoc]
              exact mul_le_mul (mul_le_mul (hB2 g h z hzCube) (hqz_le g) (abs_nonneg _) hB20)
                (hqz_le h) (abs_nonneg _) (mul_nonneg hB20 (hr0 n))
          _ = 8 * B2 * ((M n : ℝ) * r n * r n) := by
              simp; ring
      have hq3 : |(M n : ℝ) * polyTaylorRem f z (q - z)| ≤
          4 * Cf * ((M n : ℝ) * r n * r n) := by
        rw [abs_mul, abs_of_pos hMp]
        have hΔ1 : ∀ g : G, |(q - z) g| ≤ 1 := fun g => (hqz_le g).trans (hr1 n)
        have hrc := hrem z hzCube (q - z) hΔ1
        have hr3 : ∀ g : G, |q g - z g| ^ 3 ≤ r n * r n := fun g => by
          have hg := hqz_le g
          have hr1' := hr1 n
          have hr0' := hr0 n
          calc
            |q g - z g| ^ 3 ≤ r n ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hg 3
            _ = r n * r n * r n := by ring
            _ ≤ r n * r n * 1 := mul_le_mul_of_nonneg_left hr1' (mul_nonneg hr0' hr0')
            _ = r n * r n := mul_one _
        calc
          (M n : ℝ) * |polyTaylorRem f z (q - z)|
              ≤ (M n : ℝ) * (Cf * ∑ g : G, |q g - z g| ^ 3) :=
                mul_le_mul_of_nonneg_left hrc hMp.le
          _ ≤ (M n : ℝ) * (Cf * ∑ _g : G, (r n * r n)) := by
                gcongr with g _
                exact hr3 g
          _ = 4 * Cf * ((M n : ℝ) * r n * r n) := by
                simp; ring
      refine (abs_add_le _ _).trans ?_
      linarith [hq2, hq3, h3]
    have hrearr :
        ((M n : ℝ) * (∑ g : G, eval z (pderiv g f) * (q g - z g)) +
          (M n : ℝ) * ((1 / 2 : ℝ) * ∑ g : G, ∑ h : G,
            eval z (pderiv g (pderiv h f)) * (q g - z g) * (q h - z h)) +
          (M n : ℝ) * polyTaylorRem f z (q - z)) -
        ∑ g : G, (-durrettRecombinationSign g * R * durrettFourGameteLD z) *
          eval z (pderiv g f) =
        ((M n : ℝ) * (∑ g : G, eval z (pderiv g f) * (q g - z g)) -
          ∑ g : G, (-durrettRecombinationSign g * R * durrettFourGameteLD z) *
            eval z (pderiv g f)) +
        ((M n : ℝ) * ((1 / 2 : ℝ) * ∑ g : G, ∑ h : G,
            eval z (pderiv g (pderiv h f)) * (q g - z g) * (q h - z h)) +
          (M n : ℝ) * polyTaylorRem f z (q - z)) := by ring
    rw [hrearr]
    exact (abs_add_le _ _).trans (by linarith [hlin_err, hhot_err])
  -- Step 4: Combine sampling, drift, and diffusion continuity
  have hdiff_err : |diffTerm q - diffTerm z| ≤ ε / 4 := by
    have := hdiffη q hqCube z hzCube hdist_qz
    rwa [Real.dist_eq] at this
  have hMp : (M n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hM n).ne'
  rw [hsamp]
  change |(M n : ℝ) * (eval q f + diffTerm q / (M n : ℝ) +
      samplingExpectation (M n) gq (fun b => polyTaylorRem f q (wfGameteFreq (M n) b - q)) -
      eval z f) - ((∑ g : G, (-durrettRecombinationSign g * R * durrettFourGameteLD z) *
        eval z (pderiv g f)) + diffTerm z)| ≤ ε
  have htotal : (M n : ℝ) * (eval q f + diffTerm q / (M n : ℝ) +
      samplingExpectation (M n) gq (fun b => polyTaylorRem f q (wfGameteFreq (M n) b - q)) -
      eval z f) - ((∑ g : G, (-durrettRecombinationSign g * R * durrettFourGameteLD z) *
        eval z (pderiv g f)) + diffTerm z) =
      ((M n : ℝ) * (eval q f - eval z f) -
        ∑ g : G, (-durrettRecombinationSign g * R * durrettFourGameteLD z) *
          eval z (pderiv g f)) +
      (diffTerm q - diffTerm z) +
      (M n : ℝ) * samplingExpectation (M n) gq
        (fun b => polyTaylorRem f q (wfGameteFreq (M n) b - q)) := by
    rw [mul_sub, mul_add, mul_add, mul_div_cancel₀ _ hMp]
    ring
  rw [htotal]
  have htri1 := abs_add_le
    (((M n : ℝ) * (eval q f - eval z f) -
      ∑ g : G, (-durrettRecombinationSign g * R * durrettFourGameteLD z) *
        eval z (pderiv g f)) + (diffTerm q - diffTerm z))
    ((M n : ℝ) * samplingExpectation (M n) gq
      (fun b => polyTaylorRem f q (wfGameteFreq (M n) b - q)))
  have htri2 := abs_add_le
    ((M n : ℝ) * (eval q f - eval z f) -
      ∑ g : G, (-durrettRecombinationSign g * R * durrettFourGameteLD z) *
        eval z (pderiv g f))
    (diffTerm q - diffTerm z)
  linarith [htri1, htri2, hdrift_err, hdiff_err, hrem_samp]

/-! ### Vector 4th-moment martingale-test convergence (without deterministic step bound) -/

private theorem abs_vec_defect_fourth_le {a : ℕ → G → ℝ} (ha : ∀ m, a m ∈ cube G) {τ : ℝ}
    (hτ : 1 ≤ τ) {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) {η ε Bf Bg : ℝ} (hη : 0 < η)
    (hε : 0 ≤ ε) {f g : (G → ℝ) → ℝ} (hgc : Continuous g)
    (hBf : ∀ x ∈ cube G, |f x| ≤ Bf) (hBg : ∀ x ∈ cube G, |g x| ≤ Bg) (hBgτ : 2 * Bg / τ ≤ ε)
    (hf : ∀ x ∈ cube G, ∀ y ∈ cube G, dist x y ≤ η → |f x - f y| ≤ ε)
    (hg : ∀ x ∈ cube G, ∀ y ∈ cube G, dist x y ≤ η → |g x - g y| ≤ ε)
    (err : ℕ → ℝ) (herr : ∀ l, |err l| ≤ ε) :
    |(f (vint a (τ * t)) - f (vint a (τ * s)) - ∫ u in s..t, g (vint a (τ * u))) -
      (f (a ⌈τ * t⌉₊) - f (a ⌈τ * s⌉₊) -
        ∑ l ∈ Finset.Ico ⌈τ * s⌉₊ ⌈τ * t⌉₊, (g (a l) + err l) / τ)| ≤
      (2 * t + 5) * ε +
      (4 * Bf + (2 * t + 1) * Bg + (t + 1) * ε) *
        (∑ l ∈ Finset.range ⌈τ * t⌉₊, ∑ i : G, (a (l + 1) i - a l i) ^ 4 / η ^ 4) := by
  have hBf0 : 0 ≤ Bf := (abs_nonneg _).trans (hBf (a 0) (ha 0))
  have hBg0 : 0 ≤ Bg := (abs_nonneg _).trans (hBg (a 0) (ha 0))
  have ht0 : 0 ≤ t := hs0.trans hst
  have hK1 : 0 ≤ 4 * Bf + (2 * t + 1) * Bg + (t + 1) * ε := by positivity
  by_cases hstep : ∀ l < ⌈τ * t⌉₊, dist (a (l + 1)) (a l) ≤ η
  · have hgood := abs_vec_defect_le ha hτ hs0 hst hη.le hε hgc hBg hBgτ hf hg hstep err herr
    have hnn : 0 ≤ ∑ l ∈ Finset.range ⌈τ * t⌉₊, ∑ i : G, (a (l + 1) i - a l i) ^ 4 / η ^ 4 :=
      Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => by positivity
    nlinarith
  · push Not at hstep
    obtain ⟨l0, hl0, hbig⟩ := hstep
    have hex : ∃ i : G, η < |a (l0 + 1) i - a l0 i| := by
      by_contra! hall
      have hle : dist (a (l0 + 1)) (a l0) ≤ η :=
        (dist_pi_le_iff hη.le).2 fun i => by rw [Real.dist_eq]; exact hall i
      exact (not_lt_of_ge hle) hbig
    obtain ⟨i0, hi0⟩ := hex
    have h1le : 1 ≤ ∑ l ∈ Finset.range ⌈τ * t⌉₊, ∑ i : G, (a (l + 1) i - a l i) ^ 4 / η ^ 4 := by
      have hpow : 1 ≤ (a (l0 + 1) i0 - a l0 i0) ^ 4 / η ^ 4 := by
        rw [one_le_div (pow_pos hη 4)]
        have h := pow_le_pow_left₀ hη.le hi0.le 4
        rwa [Even.pow_abs (by decide)] at h
      have hinner : (a (l0 + 1) i0 - a l0 i0) ^ 4 / η ^ 4 ≤
          ∑ i : G, (a (l0 + 1) i - a l0 i) ^ 4 / η ^ 4 :=
        Finset.single_le_sum (f := fun i => (a (l0 + 1) i - a l0 i) ^ 4 / η ^ 4)
          (fun i _ => by positivity) (Finset.mem_univ i0)
      exact hpow.trans (hinner.trans (Finset.single_le_sum
        (f := fun l => ∑ i : G, (a (l + 1) i - a l i) ^ 4 / η ^ 4)
        (fun l _ => Finset.sum_nonneg fun i _ => by positivity) (Finset.mem_range.mpr hl0)))
    have hτ0 : 0 < τ := by linarith
    have hkm : ⌈τ * s⌉₊ ≤ ⌈τ * t⌉₊ :=
      Nat.ceil_mono (mul_le_mul_of_nonneg_left hst hτ0.le)
    have hmk : ((⌈τ * t⌉₊ : ℝ) - ⌈τ * s⌉₊) / τ ≤ t + 1 := by
      rw [div_le_iff₀ hτ0]
      have hm2 : (⌈τ * t⌉₊ : ℝ) < τ * t + 1 := Nat.ceil_lt_add_one (by positivity)
      have hs1 : (0 : ℝ) ≤ ⌈τ * s⌉₊ := Nat.cast_nonneg _
      nlinarith
    have hcard : ((Finset.Ico ⌈τ * s⌉₊ ⌈τ * t⌉₊).card : ℝ) = (⌈τ * t⌉₊ : ℝ) - ⌈τ * s⌉₊ := by
      rw [Nat.card_Ico, Nat.cast_sub hkm]
    have hint_bd : |∫ u in s..t, g (vint a (τ * u))| ≤ Bg * t := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (C := Bg)
        (f := fun u => g (vint a (τ * u))) (fun u _ => by
          rw [Real.norm_eq_abs]; exact hBg _ (vint_mem_cube ha _))
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] at h
      exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hBg0)
    have hsum_bd : |∑ l ∈ Finset.Ico ⌈τ * s⌉₊ ⌈τ * t⌉₊, (g (a l) + err l) / τ| ≤
        (t + 1) * (Bg + ε) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _l ∈ Finset.Ico ⌈τ * s⌉₊ ⌈τ * t⌉₊, (Bg + ε) / τ :=
          Finset.sum_le_sum fun l _ => by
            rw [abs_div, abs_of_pos hτ0]
            exact div_le_div_of_nonneg_right
              ((abs_add_le _ _).trans (add_le_add (hBg _ (ha l)) (herr l))) hτ0.le
        _ = ((⌈τ * t⌉₊ : ℝ) - ⌈τ * s⌉₊) / τ * (Bg + ε) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
        _ ≤ (t + 1) * (Bg + ε) := mul_le_mul_of_nonneg_right hmk (add_nonneg hBg0 hε)
    have hcoarse : |(f (vint a (τ * t)) - f (vint a (τ * s)) - ∫ u in s..t, g (vint a (τ * u))) -
        (f (a ⌈τ * t⌉₊) - f (a ⌈τ * s⌉₊) -
          ∑ l ∈ Finset.Ico ⌈τ * s⌉₊ ⌈τ * t⌉₊, (g (a l) + err l) / τ)| ≤
        4 * Bf + (2 * t + 1) * Bg + (t + 1) * ε := by
      have hf1 := hBf _ (vint_mem_cube ha (τ * t))
      have hf2 := hBf _ (vint_mem_cube ha (τ * s))
      have hf3 := hBf _ (ha ⌈τ * t⌉₊)
      have hf4 := hBf _ (ha ⌈τ * s⌉₊)
      rw [abs_le] at hf1 hf2 hf3 hf4 hint_bd hsum_bd ⊢
      constructor <;> linarith
    have hpos_eps : 0 ≤ (2 * t + 5) * ε := by positivity
    nlinarith

theorem tendsto_integral_vecTest_of_fourthMoment {Sₙ : ℕ → Type*}
    [∀ n, Fintype (Sₙ n)] [∀ n, MeasurableSpace (Sₙ n)] [∀ n, DiscreteMeasurableSpace (Sₙ n)]
    (C : ∀ n, FinChain (Sₙ n)) (Y : ∀ n, Sₙ n → G → ℝ) (τ : ℕ → ℝ) (x : ∀ n, Sₙ n)
    (hY : ∀ n z, Y n z ∈ cube G) (hτ : Tendsto τ atTop atTop) (e : ℕ → ℝ)
    (hq : ∀ i : G, ∀ᶠ n in atTop, ∀ z,
      (C n).expect (fun w => (Y n w i - Y n z i) ^ 4) z ≤ e n / τ n)
    (he : Tendsto e atTop (𝓝 0)) {F AF : (G → ℝ) → ℝ} (hF : Continuous F) (hAF : Continuous AF)
    (hgen : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z,
      |τ n * ((C n).expect (F ∘ Y n) z - F (Y n z)) - AF (Y n z)| ≤ ε)
    {s t : ℝ≥0} (hst : s ≤ t) {k : ℕ} (r : Fin k → ℝ≥0) (hr : ∀ j, r j ≤ s)
    (h : (Fin k → G → ℝ) →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, vecTest F AF s t r h (vecPath (τ n) fun m => Y n (ω m))
      ∂(C n).pathLaw (x n)) atTop (𝓝 0) := by
  obtain ⟨Bf, hBf'⟩ := isCompact_cube.exists_bound_of_continuousOn (hF.continuousOn (s := cube G))
  obtain ⟨Bg, hBg'⟩ := isCompact_cube.exists_bound_of_continuousOn (hAF.continuousOn (s := cube G))
  have hBf : ∀ z ∈ cube G, |F z| ≤ Bf := fun z hz => by rw [← Real.norm_eq_abs]; exact hBf' z hz
  have hBg : ∀ z ∈ cube G, |AF z| ≤ Bg := fun z hz => by rw [← Real.norm_eq_abs]; exact hBg' z hz
  have hBf0 : 0 ≤ Bf := (abs_nonneg _).trans (hBf _ (hY 0 (x 0)))
  have hBg0 : 0 ≤ Bg := (abs_nonneg _).trans (hBg _ (hY 0 (x 0)))
  have hfu := isCompact_cube.uniformContinuousOn_of_continuous (hF.continuousOn (s := cube G))
  have hgu := isCompact_cube.uniformContinuousOn_of_continuous (hAF.continuousOn (s := cube G))
  rw [Metric.uniformContinuousOn_iff_le] at hfu hgu
  have hT : (0 : ℝ) ≤ t := t.2
  refine tendsto_zero_of_forall_eventually_abs_le (‖h‖ * (2 * (t : ℝ) + 6)) fun ε hε => ?_
  obtain ⟨η1, hη1, hf1⟩ := hfu ε hε
  obtain ⟨η2, hη2, hg2⟩ := hgu ε hε
  set η := min η1 η2
  have hη : 0 < η := lt_min hη1 hη2
  have hfη : ∀ z ∈ cube G, ∀ w ∈ cube G, dist z w ≤ η → |F z - F w| ≤ ε :=
    fun z hz w hw hzw => by
      have := hf1 z hz w hw (hzw.trans (min_le_left _ _))
      rwa [Real.dist_eq] at this
  have hgη : ∀ z ∈ cube G, ∀ w ∈ cube G, dist z w ≤ η → |AF z - AF w| ≤ ε :=
    fun z hz w hw hzw => by
      have := hg2 z hz w hw (hzw.trans (min_le_right _ _))
      rwa [Real.dist_eq] at this
  set K1 : ℝ := 4 * Bf + (2 * (t : ℝ) + 1) * Bg + ((t : ℝ) + 1) * ε
  have hK1 : 0 ≤ K1 := by positivity
  have hev4 : ∀ᶠ n in atTop, |4 * e n| ≤ ε * η ^ 4 / (K1 * ((t : ℝ) + 1) + 1) := by
    have he' : Tendsto (fun n => |4 * e n|) atTop (𝓝 0) := by
      simpa using (he.const_mul 4).abs
    exact he'.eventually (ge_mem_nhds (by positivity))
  have hqAll : ∀ᶠ n in atTop, ∀ i : G, ∀ z,
      (C n).expect (fun w => (Y n w i - Y n z i) ^ 4) z ≤ e n / τ n :=
    Filter.eventually_all.mpr hq
  obtain ⟨B, hB⟩ := exists_bound_vecTest hF hAF s t r h
  filter_upwards [hτ.eventually_ge_atTop 1, hτ.eventually_ge_atTop (2 * Bg / ε),
    hgen ε hε, hev4, hqAll] with n h1 h2 h3 h4 h5
  have hτ0 : 0 < τ n := by linarith
  have hBgτ : 2 * Bg / τ n ≤ ε := by
    rw [div_le_iff₀ hτ0]
    have := (div_le_iff₀ hε).1 h2
    linarith
  set k0 := ⌈τ n * s⌉₊
  set mt := ⌈τ n * t⌉₊
  have hkm : k0 ≤ mt := Nat.ceil_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast hst) hτ0.le)
  have hm2 : (mt : ℝ) < τ n * t + 1 := Nat.ceil_lt_add_one (by positivity)
  have hu : ∀ j, τ n * (r j : ℝ) ≤ k0 := fun j =>
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hr j) hτ0.le).trans (Nat.le_ceil _)
  set H : (ℕ → Sₙ n) → ℝ := fun ω => h (fun j => vint (fun l => Y n (ω l)) (τ n * r j))
  have hHv : Measurable[Filtration.piLE (X := fun _ : ℕ => Sₙ n) k0]
      fun ω : ℕ → Sₙ n => fun j => vint (fun l => Y n (ω l)) (τ n * r j) := by
    let _ : MeasurableSpace (ℕ → Sₙ n) := Filtration.piLE (X := fun _ : ℕ => Sₙ n) k0
    exact Measurable.of_eval fun j => Measurable.of_eval fun i =>
      measurable_interpolate_piLE (fun z => Y n z i) (hu j)
  have hHm : StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ => Sₙ n) k0] H :=
    (h.continuous.measurable.comp hHv).stronglyMeasurable
  have hHmeas : Measurable H := hHm.measurable.mono (Filtration.piLE.le _) le_rfl
  have hHB : ∀ ω, |H ω| ≤ ‖h‖ := fun ω => by
    rw [← Real.norm_eq_abs]; exact h.norm_coe_le_norm _
  have hD0 := (C n).integral_mul_dynkin (x n) (F ∘ Y n) hHm hHB mt hkm
  have hDint := (C n).integrable_mul_dynkin (x n) (F ∘ Y n) k0 hHmeas hHB mt
  have hMint : Integrable (fun ω : ℕ → Sₙ n => vecTest F AF s t r h
      (vecPath (τ n) fun m => Y n (ω m))) ((C n).pathLaw (x n)) :=
    Integrable.of_bound (((continuous_vecTest hF hAF s t r h).measurable.comp
      (measurable_vecPath (Y n) (τ n))).aestronglyMeasurable) B
      (Eventually.of_forall fun ω => hB _)
  set err : Sₙ n → ℝ := fun z => τ n * ((C n).expect (F ∘ Y n) z - F (Y n z)) - AF (Y n z)
  have hgen' : ∀ z, (C n).expect (F ∘ Y n) z - (F ∘ Y n) z = (AF (Y n z) + err z) / τ n := by
    intro z
    rw [eq_div_iff hτ0.ne']
    simp only [err, Function.comp_apply]
    ring
  have hpt : ∀ ω : ℕ → Sₙ n,
      |vecTest F AF s t r h (vecPath (τ n) fun m => Y n (ω m)) -
        H ω * ((F ∘ Y n) (ω mt) - (F ∘ Y n) (ω k0) -
          ∑ l ∈ Finset.Ico k0 mt, ((C n).expect (F ∘ Y n) (ω l) - (F ∘ Y n) (ω l)))| ≤
      ‖h‖ * ((2 * (t : ℝ) + 5) * ε + K1 *
        ∑ l ∈ Finset.range mt, ∑ i : G, (Y n (ω (l + 1)) i - Y n (ω l) i) ^ 4 / η ^ 4) := by
    intro ω
    have ha : ∀ l, Y n (ω l) ∈ cube G := fun l => hY n (ω l)
    rw [vecTest_vecPath F AF s t r h ha (τ n)]
    have hdef := abs_vec_defect_fourth_le ha h1 (NNReal.coe_nonneg s) (by exact_mod_cast hst)
      hη hε.le hAF hBf hBg hBgτ hfη hgη (fun l => err (ω l)) (fun l => h3 (ω l))
    have hs : ∑ l ∈ Finset.Ico k0 mt, ((C n).expect (F ∘ Y n) (ω l) - (F ∘ Y n) (ω l)) =
        ∑ l ∈ Finset.Ico k0 mt, (AF (Y n (ω l)) + err (ω l)) / τ n :=
      Finset.sum_congr rfl fun l _ => hgen' (ω l)
    rw [hs]
    simp only [Function.comp_apply]
    have e' : ∀ P Q : ℝ, P * H ω - H ω * Q = H ω * (P - Q) := fun P Q => by ring
    rw [e', abs_mul]
    exact mul_le_mul (hHB ω) hdef (abs_nonneg _) (norm_nonneg _)
  have hstep : ∀ l (i : G),
      ∫ ω, (Y n (ω (l + 1)) i - Y n (ω l) i) ^ 4 ∂(C n).pathLaw (x n) ≤ e n / τ n :=
    fun l i => (C n).integral_step_pow_four_le (fun z => Y n z i) (h5 i) (x n) l
  have hIs : ∀ l (i : G),
      Integrable (fun ω : ℕ → Sₙ n => (Y n (ω (l + 1)) i - Y n (ω l) i) ^ 4 / η ^ 4)
        ((C n).pathLaw (x n)) :=
    fun l i => ((C n).integrable_step_pow_four (fun z => Y n z i) (x n) l).div_const _
  have hIsum : Integrable (fun ω : ℕ → Sₙ n =>
      ∑ l ∈ Finset.range mt, ∑ i : G, (Y n (ω (l + 1)) i - Y n (ω l) i) ^ 4 / η ^ 4)
      ((C n).pathLaw (x n)) :=
    integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun i _ => hIs l i
  set Ssum : ℝ := ∑ l ∈ Finset.range mt, ∑ i : G,
    ∫ ω, (Y n (ω (l + 1)) i - Y n (ω l) i) ^ 4 ∂(C n).pathLaw (x n)
  have hSle : Ssum ≤ mt * ((4 * e n) / τ n) := by
    calc
      Ssum ≤ ∑ _l ∈ Finset.range mt, ∑ _i : G, (e n / τ n) :=
        Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun i _ => hstep l i
      _ = mt * ((4 * e n) / τ n) := by
        simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  have hboundint : ∫ ω, ‖h‖ * ((2 * (t : ℝ) + 5) * ε + K1 *
      ∑ l ∈ Finset.range mt, ∑ i : G, (Y n (ω (l + 1)) i - Y n (ω l) i) ^ 4 / η ^ 4)
      ∂(C n).pathLaw (x n) =
      ‖h‖ * ((2 * (t : ℝ) + 5) * ε + K1 * (Ssum / η ^ 4)) := by
    rw [integral_const_mul, integral_add (integrable_const _) (hIsum.const_mul K1),
      integral_const, integral_const_mul K1,
      integral_finsetSum _ fun l _ => integrable_finsetSum _ fun i _ => hIs l i]
    have hinner : ∀ l ∈ Finset.range mt,
        (∫ ω, ∑ i : G, (Y n (ω (l + 1)) i - Y n (ω l) i) ^ 4 / η ^ 4 ∂(C n).pathLaw (x n)) =
        (∑ i : G, ∫ ω, (Y n (ω (l + 1)) i - Y n (ω l) i) ^ 4 ∂(C n).pathLaw (x n)) / η ^ 4 := by
      intro l _
      rw [integral_finsetSum _ fun i _ => hIs l i, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => integral_div _ _
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_div]
    simp only [probReal_univ, one_smul]
    rfl
  have htail : K1 * (Ssum / η ^ 4) ≤ ε :=
    defect_tail_le hK1 hT hτ0 hη hε (Nat.cast_nonneg mt) (by nlinarith) hSle h4
  have hdiff : ∫ ω, vecTest F AF s t r h (vecPath (τ n) fun m => Y n (ω m))
      ∂(C n).pathLaw (x n) =
      ∫ ω, (vecTest F AF s t r h (vecPath (τ n) fun m => Y n (ω m)) -
        H ω * ((F ∘ Y n) (ω mt) - (F ∘ Y n) (ω k0) -
          ∑ l ∈ Finset.Ico k0 mt, ((C n).expect (F ∘ Y n) (ω l) - (F ∘ Y n) (ω l))))
      ∂(C n).pathLaw (x n) := by
    rw [integral_sub hMint hDint, hD0, sub_zero]
  rw [hdiff]
  calc
    _ ≤ ∫ ω, |vecTest F AF s t r h (vecPath (τ n) fun m => Y n (ω m)) -
          H ω * ((F ∘ Y n) (ω mt) - (F ∘ Y n) (ω k0) -
            ∑ l ∈ Finset.Ico k0 mt, ((C n).expect (F ∘ Y n) (ω l) - (F ∘ Y n) (ω l)))|
          ∂(C n).pathLaw (x n) := abs_integral_le_integral_abs
    _ ≤ ∫ ω, ‖h‖ * ((2 * (t : ℝ) + 5) * ε + K1 *
          ∑ l ∈ Finset.range mt, ∑ i : G, (Y n (ω (l + 1)) i - Y n (ω l) i) ^ 4 / η ^ 4)
          ∂(C n).pathLaw (x n) :=
        integral_mono (hMint.sub hDint).abs
          (((integrable_const _).add (hIsum.const_mul K1)).const_mul _) hpt
    _ = ‖h‖ * ((2 * (t : ℝ) + 5) * ε + K1 * (Ssum / η ^ 4)) := hboundint
    _ ≤ ‖h‖ * ((2 * (t : ℝ) + 5) * ε + ε) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ = ‖h‖ * (2 * (t : ℝ) + 6) * ε := by ring

/-! ### Full weak convergence of the two-locus Wright–Fisher chain (Durrett Theorem 8.6) -/

/-- Path law of the interpolated two-locus Wright–Fisher chain `ldWFChain M hM r 0` on `M` gene
copies, starting from count state `a`. -/
def ldWFPathLaw (M : ℕ) (hM : 0 < M) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (a : AlleleCounts M 4) : ProbabilityMeasure GametePath :=
  ⟨((ldWFChain M hM r 0 hr0 hr1 le_rfl (by norm_num)).pathLaw a).map
      (fun ω => vecPath (M : ℝ) fun m => wfGameteFreq M (ω m)),
    (Measure.isProbabilityMeasure_map_iff
      (measurable_vecPath (wfGameteFreq M) (M : ℝ)).aemeasurable).mpr inferInstance⟩

/-- Source: durrett2008, sec. 8.2, Theorem 8.6, pp. 322–323.
Full weak convergence in `C(ℝ≥0, Fin 2 × Fin 2 → ℝ)` of the interpolated two-locus Wright–Fisher
chain on `M n` gene copies (`M n → ∞`, `M n * r n → R`) to the unique Durrett four-haplotype
diffusion law. -/
theorem ldWFChain_pathLaw_tendsto_durrettTwoLocus
    (M : ℕ → ℕ) (hM : ∀ n, 0 < M n) (hMtop : Tendsto (fun n => (M n : ℝ)) atTop atTop)
    (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n ≤ 1) {R : ℝ}
    (hR : Tendsto (fun n => (M n : ℝ) * r n) atTop (𝓝 R))
    (a : ∀ n, AlleleCounts (M n) 4) {x0 : gameteSimplex 2 2}
    (ha : Tendsto (fun n => wfGameteFreq (M n) (a n)) atTop (𝓝 x0.val))
    {Q : ProbabilityMeasure GametePath} (hQ : IsDurrettFourGameteProcessLaw R x0 Q) :
    Tendsto (fun n => ldWFPathLaw (M n) (hM n) (r n) (hr0 n) (hr1 n) (a n)) atTop (𝓝 Q) := by
  classical
  let Cn (n : ℕ) := ldWFChain (M n) (hM n) (r n) 0 (hr0 n) (hr1 n) le_rfl (by norm_num)
  let Y (n : ℕ) := wfGameteFreq (M n)
  let τ (n : ℕ) : ℝ := (M n : ℝ)
  let π (n : ℕ) (b : AlleleCounts (M n) 4) : ℝ := if b = a n then 1 else 0
  have hπ0 : ∀ n b, 0 ≤ π n b := fun n b => by dsimp [π]; split_ifs <;> norm_num
  have hπ1 : ∀ n, ∑ b, π n b = 1 := fun n => Fintype.sum_ite_eq' (a n) (fun _ => (1 : ℝ))
  have hμ_eq (n : ℕ) :
      vecLaw (Cn n) (Y n) (τ n) (hπ0 n) (hπ1 n) =
        ldWFPathLaw (M n) (hM n) (r n) (hr0 n) (hr1 n) (a n) := by
    apply Subtype.ext
    have hmix : mixLaw (Cn n) (π n) = (Cn n).pathLaw (a n) := by
      unfold mixLaw
      convert Fintype.sum_ite_eq' (a n) (fun b => (Cn n).pathLaw b) using 1
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp [π]
      split_ifs <;> simp
    change ((mixLaw (Cn n) (π n)).map _) = _
    rw [hmix]
    rfl
  -- Uniform 1st, 2nd, and 4th moment bounds for tightness and martingale-problem truncation
  let B := |R| + 1
  have hB0 : 0 ≤ B := by positivity
  have hMr_bd : ∀ᶠ n in atTop, (M n : ℝ) * r n ≤ B := by
    have hlt : R < B := by dsimp [B]; linarith [le_abs_self R]
    exact hR.eventually (ge_mem_nhds hlt)
  let c := max B (1 / 4 + B ^ 2)
  let e (n : ℕ) : ℝ := (24 + 8 * B ^ 4) / (M n : ℝ)
  have he : Tendsto e atTop (𝓝 0) := tendsto_const_nhds.div_atTop hMtop
  have hβ : ∀ g : G, ∀ᶠ n in atTop, ∀ z : AlleleCounts (M n) 4,
      |(Cn n).expect (fun w => Y n w g) z - Y n z g| ≤ c / τ n := by
    intro g
    filter_upwards [hMr_bd] with n hMr z
    have hMp : (0 : ℝ) < M n := Nat.cast_pos.mpr (hM n)
    let gq := forcedGametes (r n) 0 (countGametes (M n) z)
    have hgqDist := forced_gametes_distribution (r n) 0 (countGametes (M n) z)
      (hr0 n) (hr1 n) le_rfl (by norm_num)
      (fun i => by fin_cases i <;> change 0 ≤ (_ : ℝ) / M n <;> positivity)
      (count_gametes_total (M n) (hM n) z)
    have hmean := sampling_expect_centered_zero (hM n) gq hgqDist.2 (gameteEquiv g)
    have hprob := sampling_kernel_distribution (M n) gq hgqDist.1 hgqDist.2
    have hE : (Cn n).expect (fun w => Y n w g) z =
        Dynamics.TwoLocusSelection.vector gq (gameteEquiv g) := by
      have h1 : samplingExpectation (M n) gq (fun w => Y n w g) -
          Dynamics.TwoLocusSelection.vector gq (gameteEquiv g) = 0 := by
        calc
          _ = samplingExpectation (M n) gq
                (fun w => Y n w g - Dynamics.TwoLocusSelection.vector gq (gameteEquiv g)) := by
              unfold samplingExpectation
              simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hprob.2, one_mul]
          _ = 0 := hmean
      change samplingExpectation (M n) gq (fun w => Y n w g) = _
      linarith
    rw [hE, recombine_vector_eq (hM n) (r n) z g]
    have hD := abs_durrettFourGameteLD_le_one (wfGameteFreq_mem_cube (hM n) z)
    have hs : |durrettRecombinationSign g| = 1 := by
      unfold durrettRecombinationSign; split_ifs <;> norm_num
    have hle : |-(durrettRecombinationSign g * r n * durrettFourGameteLD (Y n z))| ≤ r n := by
      rw [abs_neg, abs_mul, abs_mul, hs, one_mul, abs_of_nonneg (hr0 n)]
      nlinarith [hr0 n]
    have hre : Y n z g - durrettRecombinationSign g * r n * durrettFourGameteLD (Y n z) -
        Y n z g = -(durrettRecombinationSign g * r n * durrettFourGameteLD (Y n z)) := by ring
    rw [hre]
    calc
      _ ≤ r n := hle
      _ ≤ B / τ n := (le_div_iff₀ hMp).mpr (by simpa [τ, mul_comm] using hMr)
      _ ≤ c / τ n := div_le_div_of_nonneg_right (le_max_left _ _) hMp.le
  have hv : ∀ g : G, ∀ᶠ n in atTop, ∀ z : AlleleCounts (M n) 4,
      (Cn n).expect (fun w => (Y n w g - Y n z g) ^ 2) z ≤ c / τ n := by
    intro g
    filter_upwards [hMr_bd, hMtop.eventually_ge_atTop 1] with n hMr hM1 z
    have hMp : (0 : ℝ) < M n := Nat.cast_pos.mpr (hM n)
    let gq := forcedGametes (r n) 0 (countGametes (M n) z)
    let qg := Dynamics.TwoLocusSelection.vector gq (gameteEquiv g)
    have hgqDist := forced_gametes_distribution (r n) 0 (countGametes (M n) z)
      (hr0 n) (hr1 n) le_rfl (by norm_num)
      (fun i => by fin_cases i <;> change 0 ≤ (_ : ℝ) / M n <;> positivity)
      (count_gametes_total (M n) (hM n) z)
    have hprob := sampling_kernel_distribution (M n) gq hgqDist.1 hgqDist.2
    have hmean := sampling_expect_centered_zero (hM n) gq hgqDist.2 (gameteEquiv g)
    have hvar := sampling_expect_centered_mul (hM n) gq hgqDist.2 (gameteEquiv g) (gameteEquiv g)
    have hdecomp : (Cn n).expect (fun w => (Y n w g - Y n z g) ^ 2) z =
        qg * (1 - qg) / (M n : ℝ) + (qg - Y n z g) ^ 2 := by
      change samplingExpectation (M n) gq (fun w => (Y n w g - Y n z g) ^ 2) = _
      have hexp (w : AlleleCounts (M n) 4) :
          (Y n w g - Y n z g) ^ 2 =
            (Y n w g - qg) * (Y n w g - qg) + 2 * (qg - Y n z g) * (Y n w g - qg) +
            (qg - Y n z g) ^ 2 := by ring
      unfold samplingExpectation
      simp_rw [hexp, mul_add, Finset.sum_add_distrib]
      have h1 : ∑ w, samplingKernel (M n) gq w * ((Y n w g - qg) * (Y n w g - qg)) =
          qg * (1 - qg) / (M n : ℝ) := by
        simpa [samplingExpectation, Y, wfGameteFreq, qg] using hvar
      have h2 : ∑ w, samplingKernel (M n) gq w * (2 * (qg - Y n z g) * (Y n w g - qg)) = 0 := by
        have he : (∑ w, samplingKernel (M n) gq w * (2 * (qg - Y n z g) * (Y n w g - qg))) =
            2 * (qg - Y n z g) * ∑ w, samplingKernel (M n) gq w * (Y n w g - qg) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => by ring
        rw [he]
        have hm0 : ∑ w, samplingKernel (M n) gq w * (Y n w g - qg) = 0 := by
          simpa [samplingExpectation, Y, wfGameteFreq, qg] using hmean
        rw [hm0, mul_zero]
      have h3 : ∑ w, samplingKernel (M n) gq w * (qg - Y n z g) ^ 2 = (qg - Y n z g) ^ 2 := by
        rw [← Finset.sum_mul, hprob.2, one_mul]
      rw [h1, h2, h3, add_zero]
    rw [hdecomp]
    have hqle : |qg - Y n z g| ≤ B / (M n : ℝ) := by
      have he := recombine_vector_eq (hM n) (r n) z g
      change qg = Y n z g - durrettRecombinationSign g * r n * durrettFourGameteLD (Y n z) at he
      have hD := abs_durrettFourGameteLD_le_one (wfGameteFreq_mem_cube (hM n) z)
      have hs : |durrettRecombinationSign g| = 1 := by
        unfold durrettRecombinationSign; split_ifs <;> norm_num
      have h1 : |qg - Y n z g| ≤ r n := by
        rw [he, show Y n z g - durrettRecombinationSign g * r n * durrettFourGameteLD (Y n z) -
            Y n z g = -(durrettRecombinationSign g * r n * durrettFourGameteLD (Y n z)) by ring,
          abs_neg, abs_mul, abs_mul, hs, one_mul, abs_of_nonneg (hr0 n)]
        nlinarith [hr0 n]
      exact h1.trans ((le_div_iff₀ hMp).mpr (by simpa [mul_comm] using hMr))
    have hsq : (qg - Y n z g) ^ 2 ≤ B ^ 2 / (M n : ℝ) := by
      have hsq2 : (qg - Y n z g) ^ 2 ≤ B ^ 2 / (M n : ℝ) ^ 2 := by
        have h := (sq_le_sq₀ (abs_nonneg _) (div_nonneg hB0 hMp.le)).mpr hqle
        simpa [sq_abs, div_pow] using h
      exact hsq2.trans (div_le_div_of_nonneg_left (sq_nonneg B) hMp (by nlinarith))
    have hv1 : qg * (1 - qg) / (M n : ℝ) ≤ (1 / 4 : ℝ) / M n :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (qg - 1 / 2)]) hMp.le
    calc
      qg * (1 - qg) / (M n : ℝ) + (qg - Y n z g) ^ 2 ≤ (1 / 4 : ℝ) / M n + B ^ 2 / M n :=
        add_le_add hv1 hsq
      _ = (1 / 4 + B ^ 2) / τ n := by dsimp [τ]; ring
      _ ≤ c / τ n := div_le_div_of_nonneg_right (le_max_right _ _) hMp.le
  have hq4 : ∀ g : G, ∀ᶠ n in atTop, ∀ z : AlleleCounts (M n) 4,
      (Cn n).expect (fun w => (Y n w g - Y n z g) ^ 4) z ≤ e n / τ n := by
    intro g
    filter_upwards [hMr_bd, hMtop.eventually_ge_atTop 1] with n hMr hM1 z
    have hMp : (0 : ℝ) < M n := Nat.cast_pos.mpr (hM n)
    let gq := forcedGametes (r n) 0 (countGametes (M n) z)
    let qg := Dynamics.TwoLocusSelection.vector gq (gameteEquiv g)
    have hgqDist := forced_gametes_distribution (r n) 0 (countGametes (M n) z)
      (hr0 n) (hr1 n) le_rfl (by norm_num)
      (fun i => by fin_cases i <;> change 0 ≤ (_ : ℝ) / M n <;> positivity)
      (count_gametes_total (M n) (hM n) z)
    have hprob := sampling_kernel_distribution (M n) gq hgqDist.1 hgqDist.2
    have h4c := sampling_expect_centered_pow_four_le (hM n) gq hgqDist.1 hgqDist.2 (gameteEquiv g)
    have hqle : |qg - Y n z g| ≤ B / (M n : ℝ) := by
      have he := recombine_vector_eq (hM n) (r n) z g
      change qg = Y n z g - durrettRecombinationSign g * r n * durrettFourGameteLD (Y n z) at he
      have hD := abs_durrettFourGameteLD_le_one (wfGameteFreq_mem_cube (hM n) z)
      have hs : |durrettRecombinationSign g| = 1 := by
        unfold durrettRecombinationSign; split_ifs <;> norm_num
      have h1 : |qg - Y n z g| ≤ r n := by
        rw [he, show Y n z g - durrettRecombinationSign g * r n * durrettFourGameteLD (Y n z) -
            Y n z g = -(durrettRecombinationSign g * r n * durrettFourGameteLD (Y n z)) by ring,
          abs_neg, abs_mul, abs_mul, hs, one_mul, abs_of_nonneg (hr0 n)]
        nlinarith [hr0 n]
      exact h1.trans ((le_div_iff₀ hMp).mpr (by simpa [mul_comm] using hMr))
    have h4s : (qg - Y n z g) ^ 4 ≤ B ^ 4 / (M n : ℝ) ^ 2 := by
      have h4a : (qg - Y n z g) ^ 4 ≤ B ^ 4 / (M n : ℝ) ^ 4 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hqle 4
        rwa [Even.pow_abs (by decide), div_pow] at h
      have hM2 : (1 : ℝ) ≤ (M n : ℝ) ^ 2 := by nlinarith
      have hM24 : (M n : ℝ) ^ 2 ≤ (M n : ℝ) ^ 4 := by
        have : (M n : ℝ) ^ 4 = (M n : ℝ) ^ 2 * (M n : ℝ) ^ 2 := by ring
        nlinarith [sq_nonneg (M n : ℝ)]
      exact h4a.trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hMp) hM24)
    have hpt (w : AlleleCounts (M n) 4) :
        (Y n w g - Y n z g) ^ 4 ≤ 8 * (Y n w g - qg) ^ 4 + 8 * (qg - Y n z g) ^ 4 := by
      have h1 (u v : ℝ) : (u + v) ^ 4 ≤ 8 * u ^ 4 + 8 * v ^ 4 := by
        nlinarith [sq_nonneg (u - v), sq_nonneg (u ^ 2 - v ^ 2), sq_nonneg (u + v)]
      simpa [sub_add_sub_cancel] using h1 (Y n w g - qg) (qg - Y n z g)
    change samplingExpectation (M n) gq (fun w => (Y n w g - Y n z g) ^ 4) ≤ e n / τ n
    calc
      samplingExpectation (M n) gq (fun w => (Y n w g - Y n z g) ^ 4)
          ≤ 8 * samplingExpectation (M n) gq (fun w => (Y n w g - qg) ^ 4) +
            8 * (qg - Y n z g) ^ 4 := by
          unfold samplingExpectation
          calc
            _ ≤ ∑ w, samplingKernel (M n) gq w *
                  (8 * (Y n w g - qg) ^ 4 + 8 * (qg - Y n z g) ^ 4) :=
              Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hpt w) (hprob.1 w)
            _ = 8 * (∑ w, samplingKernel (M n) gq w * (Y n w g - qg) ^ 4) +
                8 * (qg - Y n z g) ^ 4 := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, hprob.2,
                one_mul, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun w _ => by ring
      _ ≤ 8 * (3 / (M n : ℝ) ^ 2) + 8 * (B ^ 4 / (M n : ℝ) ^ 2) := by
          have h4c' : samplingExpectation (M n) gq (fun w => (Y n w g - qg) ^ 4) ≤
              3 / (M n : ℝ) ^ 2 := by simpa [Y, wfGameteFreq, qg] using h4c
          gcongr
      _ = e n / τ n := by dsimp [e, τ]; field_simp; ring
  -- Tightness via `isTightMeasureSet_vecLaw`
  have hTight := isTightMeasureSet_vecLaw Cn Y τ hπ0 hπ1
    (fun n z => wfGameteFreq_mem_cube (hM n) z) hMtop c e hβ hv hq4 he
  have hCompact : IsCompact (closure (range fun n => vecLaw (Cn n) (Y n) (τ n) (hπ0 n) (hπ1 n))) :=
    isCompact_closure_of_isTightMeasureSet hTight
  -- Every cluster point equals the unique Durrett four-haplotype diffusion law `Q`
  have hKconv : Convex ℝ (gameteSimplex 2 2) := by
    have hp : Convex ℝ (Set.pi (univ : Set G) fun _ => Ici (0 : ℝ)) :=
      convex_pi fun _ _ => convex_Ici 0
    have hs : Convex ℝ {v : G → ℝ | ∑ g, v g = 1} := by
      convert (convex_singleton (1 : ℝ)).linear_preimage
        (∑ g : G, (LinearMap.proj g : (G → ℝ) →ₗ[ℝ] ℝ)) using 1
      ext v; simp
    convert hp.inter hs using 1
    ext v
    simp only [gameteSimplex, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_Ici]
  let μ (n : ℕ) : ProbabilityMeasure GametePath := vecLaw (Cn n) (Y n) (τ n) (hπ0 n) (hπ1 n)
  have hcluster_eq : ∀ P : ProbabilityMeasure GametePath, MapClusterPt P atTop μ → P = Q := by
    intro P hPcl
    have hKclosed : IsClosed (gameteSimplex 2 2) := isCompact_gameteSimplex.isClosed
    have hKne : (gameteSimplex 2 2).Nonempty := ⟨x0.val, x0.property⟩
    have hmem_t : ∀ t : ℝ≥0, ∀ᵐ w ∂(P : Measure GametePath), w t ∈ gameteSimplex 2 2 := by
      intro t
      have hcont : Continuous fun w : GametePath =>
          min 1 (Metric.infDist (w t) (gameteSimplex 2 2)) :=
        continuous_const.min ((Metric.continuous_infDist_pt _).comp (continuous_eval_const t))
      have hnn : ∀ w : GametePath, 0 ≤ min 1 (Metric.infDist (w t) (gameteSimplex 2 2)) :=
        fun w => le_min zero_le_one Metric.infDist_nonneg
      obtain ⟨Φ, hΦ⟩ : ∃ Φ : GametePath →ᵇ ℝ,
          ∀ w, Φ w = min 1 (Metric.infDist (w t) (gameteSimplex 2 2)) :=
        ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hcont 1
          fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (hnn w)]; exact min_le_left _ _,
          fun _ => rfl⟩
      have hlim : Tendsto (fun n => ∫ w, Φ w ∂(μ n : Measure GametePath)) atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr fun n => ?_
        dsimp only [μ]
        rw [hμ_eq n]
        symm
        change ∫ w, Φ w ∂(((Cn n).pathLaw (a n)).map
          (fun ω => vecPath (τ n) fun m => Y n (ω m))) = 0
        rw [integral_map (measurable_vecPath (Y n) (τ n)).aemeasurable
          Φ.continuous.aestronglyMeasurable]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun ω => ?_)
        change Φ (vecPath (τ n) fun m => Y n (ω m)) = 0
        have hptMem : vint (fun m => Y n (ω m)) (τ n * (t : ℝ)) ∈ gameteSimplex 2 2 :=
          vint_mem hKconv (fun m => wfGameteFreq_mem_simplex (hM n) (ω m)) (τ n * (t : ℝ))
        rw [hΦ, vecPath_apply, Metric.infDist_zero_of_mem hptMem, min_eq_right zero_le_one]
      filter_upwards [ae_eq_zero_of_mapClusterPt hPcl Φ (fun w => by rw [hΦ]; exact hnn w) hlim]
        with w hw
      rw [hΦ] at hw
      have hd : Metric.infDist (w t) (gameteSimplex 2 2) = 0 := by
        rcases le_total 1 (Metric.infDist (w t) (gameteSimplex 2 2)) with h1 | h1
        · rw [min_eq_left h1] at hw
          exact absurd hw one_ne_zero
        · rwa [min_eq_right h1] at hw
      exact (hKclosed.mem_iff_infDist_zero hKne).2 hd
    have hmem : ∀ᵐ w ∂(P : Measure GametePath), ∀ t : ℝ≥0, w t ∈ gameteSimplex 2 2 := by
      obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
      filter_upwards [ae_all_iff.2 fun i => hmem_t (u i)] with w hw t
      have hcl : IsClosed {v : ℝ≥0 | w v ∈ gameteSimplex 2 2} := hKclosed.preimage w.continuous
      have hsub : closure (range u) ⊆ {v : ℝ≥0 | w v ∈ gameteSimplex 2 2} :=
        closure_minimal (range_subset_iff.2 hw) hcl
      exact hsub (by rw [hu.closure_range]; exact Set.mem_univ t)
    have hPprob : IsProbabilityMeasure (P : Measure GametePath) := P.prop
    apply Subtype.ext
    apply IsDurrettFourGameteProcessLaw.unique _ hQ
    refine ⟨hPprob, ?_, hmem, ?_⟩
    · -- Initial distribution `P.map (eval 0) = dirac x0.val`
      have hcont0 : Continuous fun w : GametePath => min 1 (dist (w 0) x0.val) :=
        continuous_const.min ((continuous_eval_const 0).dist continuous_const)
      have hnn0 : ∀ w : GametePath, 0 ≤ min 1 (dist (w 0) x0.val) :=
        fun w => le_min zero_le_one dist_nonneg
      obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : GametePath →ᵇ ℝ,
          ∀ w, Ψ w = min 1 (dist (w 0) x0.val) :=
        ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hcont0 1
          fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (hnn0 w)]; exact min_le_left _ _,
          fun _ => rfl⟩
      have hlim0 : Tendsto (fun n => ∫ w, Ψ w ∂(μ n : Measure GametePath)) atTop (𝓝 0) := by
        have hdist : Tendsto (fun n => min (1 : ℝ) (dist (Y n (a n)) x0.val)) atTop (𝓝 0) := by
          have hd : Tendsto (fun n => dist (Y n (a n)) x0.val) atTop (𝓝 0) :=
            tendsto_iff_dist_tendsto_zero.mp ha
          simpa [min_eq_right zero_le_one] using (tendsto_const_nhds (x := (1 : ℝ))).min hd
        refine hdist.congr fun n => ?_
        dsimp only [μ]
        rw [hμ_eq n]
        change min 1 (dist (Y n (a n)) x0.val) = ∫ w, Ψ w ∂(((Cn n).pathLaw (a n)).map
          (fun ω => vecPath (τ n) fun m => Y n (ω m)))
        rw [integral_map (measurable_vecPath (Y n) (τ n)).aemeasurable
          Ψ.continuous.aestronglyMeasurable]
        have hae : (fun ω => Ψ (vecPath (τ n) fun m => Y n (ω m))) =ᵐ[(Cn n).pathLaw (a n)]
            fun _ => min 1 (dist (Y n (a n)) x0.val) := by
          filter_upwards [(Cn n).ae_eval_zero (a n)] with ω hω
          have h0 : (vecPath (τ n) fun m => Y n (ω m)) 0 = Y n (a n) := by
            ext g
            simp only [vecPath_apply, vint, NNReal.coe_zero, mul_zero,
              interpolate_of_nonpos _ le_rfl, hω]
          rw [hΨ, h0]
        rw [integral_congr_ae hae]
        simp
      have hae0 : ∀ᵐ w ∂(P : Measure GametePath), w 0 = x0.val := by
        filter_upwards [ae_eq_zero_of_mapClusterPt hPcl Ψ (fun w => by rw [hΨ]; exact hnn0 w)
          hlim0] with w hw
        rw [hΨ] at hw
        have hd : dist (w 0) x0.val = 0 := by
          rcases le_total 1 (dist (w 0) x0.val) with h1 | h1
          · rw [min_eq_left h1] at hw
            exact absurd hw one_ne_zero
          · rwa [min_eq_right h1] at hw
        exact dist_eq_zero.mp hd
      calc
        (P : Measure GametePath).map (fun w => w 0) =
            (P : Measure GametePath).map (fun _ => x0.val) := Measure.map_congr hae0
        _ = Measure.dirac x0.val := by simp
    · -- Martingale problem for every polynomial `f : MvPolynomial G ℝ`
      intro f s t hst k rts hrts h
      let F : (G → ℝ) → ℝ := fun z => eval z f
      let AF : (G → ℝ) → ℝ := durrettFourGameteGeneratorAt R f
      have hFc : Continuous F := MvPolynomial.continuous_eval f
      have hAFc : Continuous AF := continuous_durrettFourGameteGeneratorAt R f
      have hzero : Tendsto (fun n => ∫ w, vecTestBCF hFc hAFc s t rts h w
          ∂(μ n : Measure GametePath)) atTop (𝓝 0) := by
        have hmt := tendsto_integral_vecTest_of_fourthMoment Cn Y τ a
          (fun n z => wfGameteFreq_mem_cube (hM n) z) hMtop e hq4 he hFc hAFc
          (ldWFChain_durrettGenerator_limit M hM hMtop r hr0 hr1 hR f) hst rts hrts h
        refine hmt.congr fun n => ?_
        dsimp only [μ]
        rw [hμ_eq n]
        symm
        change (∫ w, vecTestBCF hFc hAFc s t rts h w ∂((Cn n).pathLaw (a n)).map
          (fun ω => vecPath (τ n) fun m => Y n (ω m))) = _
        exact integral_map (measurable_vecPath (Y n) (τ n)).aemeasurable
          (vecTestBCF hFc hAFc s t rts h).continuous.aestronglyMeasurable
      have h0 := integral_eq_zero_of_mapClusterPt hPcl (vecTestBCF hFc hAFc s t rts h) hzero
      rw [← h0]
      refine integral_congr_ae ?_
      filter_upwards [hmem] with w hw
      have hc : ∀ u : ℝ≥0, clampVec (w u) = w u := fun u => by
        apply clampVec_of_mem
        intro g _
        exact ⟨(hw u).1 g,
          (Finset.single_le_sum (fun j _ => (hw u).1 j) (Finset.mem_univ g)).trans_eq (hw u).2⟩
      rw [vecTestBCF_apply]
      unfold vecTest
      simp only [hc, F, AF]
  -- Conclude full-sequence convergence from compactness and uniqueness of cluster point
  have hlim : Tendsto μ atTop (𝓝 Q) :=
    hCompact.tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun n => subset_closure (mem_range_self n))
      (fun P _ hP => hcluster_eq P hP)
  exact hlim.congr hμ_eq

/-- Diploid specialization (`M n = 2 * (n + 1)` gene copies, `2 * (n + 1) * r n → R`)
of Durrett's Theorem 8.6. -/
theorem ldWFChain_diploid_pathLaw_tendsto_durrettTwoLocus
    (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n ≤ 1) {R : ℝ}
    (hR : Tendsto (fun n : ℕ => (2 * (n + 1) : ℝ) * r n) atTop (𝓝 R))
    (a : ∀ n, AlleleCounts (2 * (n + 1)) 4) {x0 : gameteSimplex 2 2}
    (ha : Tendsto (fun n => wfGameteFreq (2 * (n + 1)) (a n)) atTop (𝓝 x0.val))
    {Q : ProbabilityMeasure GametePath} (hQ : IsDurrettFourGameteProcessLaw R x0 Q) :
    Tendsto (fun n => ldWFPathLaw (2 * (n + 1)) (by omega) (r n) (hr0 n) (hr1 n) (a n))
      atTop (𝓝 Q) := by
  have hMtop : Tendsto (fun n : ℕ => ((2 * (n + 1) : ℕ) : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    simpa [Nat.cast_mul] using h1.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hR' : Tendsto (fun n : ℕ => ((2 * (n + 1) : ℕ) : ℝ) * r n) atTop (𝓝 R) := by
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hR
  exact ldWFChain_pathLaw_tendsto_durrettTwoLocus (fun n => 2 * (n + 1)) (fun _ => by omega)
    hMtop r hr0 hr1 hR' a ha hQ

end Rhone.Diffusion.DurrettTwoLocusWFLimit
