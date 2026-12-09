/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.LinkedSelection.HillRobertsonDiploid

/-! # Finite haploid fixation with two completely linked, equally favoured haplotypes

The binomial fixation probability per founder is decreasing in the founder count.
A size-biased binomial identity proves the comparison on the actual finite grid. -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Finset MeasureTheory
open scoped Topology

private def binomialAverage (n : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), binomRow n p j * f j

private theorem binomialAverage_succ (n : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    binomialAverage (n + 1) p f =
      (1 - p) * binomialAverage n p f + p * binomialAverage n p (fun j => f (j + 1)) := by
  unfold binomialAverage
  rw [sum_range_succ' (f := fun j => binomRow (n + 1) p j * f j), mul_sum, mul_sum]
  rw [sum_range_succ' (f := fun j => (1 - p) * (binomRow n p j * f j))]
  have h0 : binomRow (n + 1) p 0 = (1 - p) * binomRow n p 0 := by
    simp [binomRow, pow_succ']
  rw [h0, mul_assoc, add_right_comm]
  congr 1
  have hz : (∑ j ∈ range (n + 1), (1 - p) * (binomRow n p (j + 1) * f (j + 1))) =
      ∑ j ∈ range n, (1 - p) * (binomRow n p (j + 1) * f (j + 1)) := by
    rw [sum_range_succ]
    simp [binomRow]
  rw [← hz, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := by simpa using hj
  by_cases h : j = n
  · subst j
    simp [binomRow, pow_succ', mul_assoc]
  · have hj' : j < n := lt_of_le_of_ne hjn h
    simp only [binomRow, Nat.add_sub_add_right, Nat.choose_succ_succ', Nat.cast_add]
    rw [show n - j = n - (j + 1) + 1 by omega, pow_succ' (1 - p), pow_succ' p]
    ring

private theorem binomialAverage_antitone (n : ℕ) {p q : ℝ} (hp : 0 ≤ p)
    (hpq : p ≤ q) (hq : q ≤ 1) (f : ℕ → ℝ) (hf : ∀ i < n, f (i + 1) ≤ f i) :
    binomialAverage n q f ≤ binomialAverage n p f := by
  induction n generalizing f with
  | zero => simp [binomialAverage, binomRow]
  | succ n ih =>
    rw [binomialAverage_succ, binomialAverage_succ]
    have hnext := ih (fun i => f (i + 1)) fun i hi => hf (i + 1) (by omega)
    have hsame := ih f fun i hi => hf i (by omega)
    have hshift : binomialAverage n p (fun i => f (i + 1)) ≤ binomialAverage n p f := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hf i (by simpa using hi))
        (binomRow_nonneg hp (hpq.trans hq) i)
    calc
      _ ≤ (1 - q) * binomialAverage n p f + q * binomialAverage n p (fun i => f (i + 1)) :=
        add_le_add (mul_le_mul_of_nonneg_left hsame (sub_nonneg.mpr hq))
          (mul_le_mul_of_nonneg_left hnext (hp.trans hpq))
      _ ≤ _ := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hshift)]

private theorem binomialAverage_sizeBias (n : ℕ) (p : ℝ) (f : ℕ → ℝ) (h0 : f 0 = 0) :
    binomialAverage (n + 1) p f =
      (n + 1) * p * binomialAverage n p (fun j => f (j + 1) / (j + 1 : ℕ)) := by
  unfold binomialAverage
  rw [← sum_binomRow_shift n p (fun j => f j / (j : ℝ))]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j = 0
  · simp [hj, h0]
  · have hjR : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
    rw [mul_div_cancel₀ _ hjR]

private noncomputable def founderFrequency {N : ℕ} (i : Fin (N + 1)) : ℝ := (i : ℝ) / N

private theorem founderFrequency_mem {N : ℕ} (i : Fin (N + 1)) :
    founderFrequency i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by unfold founderFrequency; positivity, ?_⟩
  by_cases hN : N = 0
  · simp [founderFrequency, hN]
  · exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hN)).2 (by exact_mod_cast i.is_le)

private theorem wfSelectedFrequency_mono_on (s : ℝ) {x y : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (hxy : x ≤ y) :
    wfSelectedFrequency s x ≤ wfSelectedFrequency s y := by
  unfold wfSelectedFrequency
  apply (div_le_div_iff₀ (wfSelectionNormalizer_pos s hx) (wfSelectionNormalizer_pos s hy)).2
  unfold wfSelectionNormalizer
  nlinarith only [mul_nonneg (Real.exp_pos s).le (sub_nonneg.mpr hxy)]

private theorem selectionShare_div_founders {N : ℕ} (hN : 0 < N) (s : ℝ)
    (i : Fin (N + 1)) (hi : 0 < i.val) :
    wfSelectedFrequency s (founderFrequency i) / (i : ℝ) =
      Real.exp s / ((N : ℝ) * wfSelectionNormalizer s (founderFrequency i)) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hir : (i : ℝ) ≠ 0 := by exact_mod_cast hi.ne'
  have hz := (wfSelectionNormalizer_pos s (founderFrequency_mem i)).ne'
  rw [wfSelectedFrequency]
  conv_lhs => enter [1, 1, 2]; unfold founderFrequency
  field_simp

private theorem selectionNormalizer_le {N : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {i j : Fin (N + 1)} (hij : i ≤ j) :
    wfSelectionNormalizer s (founderFrequency i) ≤
      wfSelectionNormalizer s (founderFrequency j) := by
  have hxy : founderFrequency i ≤ founderFrequency j :=
    div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg _)
  have he : 1 ≤ Real.exp s := Real.one_le_exp_iff.mpr hs
  unfold wfSelectionNormalizer
  nlinarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hxy)]

private theorem selectionNormalizer_lt {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 < s)
    {i j : Fin (N + 1)} (hij : i < j) :
    wfSelectionNormalizer s (founderFrequency i) <
      wfSelectionNormalizer s (founderFrequency j) := by
  have hxy : founderFrequency i < founderFrequency j :=
    div_lt_div_of_pos_right (by exact_mod_cast hij) (by exact_mod_cast hN)
  have he : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs
  unfold wfSelectionNormalizer
  nlinarith only [mul_pos (sub_pos.mpr he) (sub_pos.mpr hxy)]

private def DecreasingPerFounder {N : ℕ} (f : Fin (N + 1) → ℝ) : Prop :=
  ∀ i j, 0 < i.val → i ≤ j → f j / (j : ℝ) ≤ f i / (i : ℝ)

private theorem selectedStep_perFounder {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s)
    (f : Fin (N + 1) → ℝ) (hf0 : f 0 = 0) (hf : ∀ i, 0 ≤ f i)
    (hdown : DecreasingPerFounder f) (i j : Fin (N + 1)) (hi : 0 < i.val) (hij : i ≤ j) :
    ((wfSelectedChain N s).expect f j / (j : ℝ) ≤
      (wfSelectedChain N s).expect f i / (i : ℝ)) ∧
      (0 < s → i < j → 0 < f (Fin.last N) →
        (wfSelectedChain N s).expect f j / (j : ℝ) <
          (wfSelectedChain N s).expect f i / (i : ℝ)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let ext : ℕ → ℝ := fun k => f ⟨min k (n + 1), by omega⟩
  let p : Fin (n + 1 + 1) → ℝ := fun i => wfSelectedFrequency s (founderFrequency i)
  let b : ℝ → ℝ := fun q => binomialAverage n q (fun k => ext (k + 1) / (k + 1 : ℕ))
  have hb_nonneg (q : ℝ) (hq : q ∈ Set.Icc 0 1) : 0 ≤ b q :=
    sum_nonneg fun k _ => mul_nonneg (binomRow_nonneg hq.1 hq.2 k)
      (div_nonneg (hf _) (Nat.cast_nonneg _))
  have hrow (i : Fin (n + 1 + 1)) :
      (wfSelectedChain (n + 1) s).expect f i = (n + 1) * p i * b (p i) := by
    rw [FinChain.expect_apply, ← binomialAverage_sizeBias n (p i) ext (by simpa [ext] using hf0)]
    unfold binomialAverage
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ => ?_
    change binomRow (n + 1) (p i) j * f j = binomRow (n + 1) (p i) j * ext j
    congr 2
    exact Fin.ext (by simp [j.is_le])
  have hj : 0 < j.val := lt_of_lt_of_le hi hij
  have hpi := wfSelectedFrequency_mem s (founderFrequency_mem i)
  have hpj := wfSelectedFrequency_mem s (founderFrequency_mem j)
  have hfreq : founderFrequency i ≤ founderFrequency j :=
    div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg _)
  have hpij : p i ≤ p j :=
    wfSelectedFrequency_mono_on s (founderFrequency_mem i) (founderFrequency_mem j) hfreq
  have hbr : b (p j) ≤ b (p i) := by
    apply binomialAverage_antitone n hpi.1 hpij hpj.2
    intro k hk
    let a : Fin (n + 1 + 1) := ⟨k + 1, by omega⟩
    let z : Fin (n + 1 + 1) := ⟨k + 2, by omega⟩
    have hh := hdown a z (by simp [a]) (by change k + 1 ≤ k + 2; omega)
    norm_num [Nat.cast_add] at hh ⊢
    simpa [ext, a, z, add_assoc, one_add_one_eq_two, min_eq_left (show k + 1 ≤ n + 1 by omega),
      min_eq_left (show k + 2 ≤ n + 1 by omega)] using hh
  have hden (a : Fin (n + 1 + 1)) :
      0 < ((n + 1 : ℕ) : ℝ) * wfSelectionNormalizer s (founderFrequency a) :=
    mul_pos (by positivity) (wfSelectionNormalizer_pos s (founderFrequency_mem a))
  have hpr : p j / (j : ℝ) ≤ p i / (i : ℝ) := by
    dsimp only [p]
    rw [selectionShare_div_founders hN s j hj, selectionShare_div_founders hN s i hi]
    exact div_le_div_of_nonneg_left (Real.exp_pos s).le (hden i)
      (mul_le_mul_of_nonneg_left (selectionNormalizer_le hs hij) (by positivity))
  have hfactors (a : Fin (n + 1 + 1)) :
      (wfSelectedChain (n + 1) s).expect f a / (a : ℝ) =
        (n + 1) * (p a / (a : ℝ)) * b (p a) := by rw [hrow]; ring
  have hai : 0 ≤ (n + 1) * (p i / (i : ℝ)) :=
    mul_nonneg (by positivity) (div_nonneg hpi.1 (Nat.cast_nonneg _))
  rw [hfactors i, hfactors j]
  have hx := mul_le_mul_of_nonneg_left hbr hai
  refine ⟨(mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpr (by positivity)) (hb_nonneg _ hpj)).trans hx, ?_⟩
  intro hs' hij' hfLast
  have hpr' : p j / (j : ℝ) < p i / (i : ℝ) := by
    dsimp only [p]
    rw [selectionShare_div_founders hN s j hj, selectionShare_div_founders hN s i hi]
    exact div_lt_div_of_pos_left (Real.exp_pos s) (hden i)
      (mul_lt_mul_of_pos_left (selectionNormalizer_lt hN hs' hij') (by positivity))
  have hpj' : 0 < p j := by
    dsimp only [p, wfSelectedFrequency]
    exact div_pos (mul_pos (Real.exp_pos s) (div_pos (by exact_mod_cast hj) (by positivity)))
      (wfSelectionNormalizer_pos s (founderFrequency_mem j))
  have hb_pos : 0 < b (p j) := by
    have hfext : 0 < ext (n + 1) := by simpa [ext, Fin.last] using hfLast
    have hterm : 0 < binomRow n (p j) n * (ext (n + 1) / (n + 1 : ℕ)) := by
      rw [show binomRow n (p j) n = p j ^ n by simp [binomRow]]
      exact mul_pos (pow_pos hpj' _) (div_pos hfext (by positivity))
    exact hterm.trans_le (single_le_sum (f := fun k =>
      binomRow n (p j) k * (ext (k + 1) / (k + 1 : ℕ)))
      (fun k _ => mul_nonneg (binomRow_nonneg hpj.1 hpj.2 k)
        (div_nonneg (hf _) (Nat.cast_nonneg _))) (by simp))
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hpr' (by positivity)) hb_pos).trans_le hx

noncomputable def haploidFixation {N : ℕ} (s : ℝ) (i : Fin (N + 1)) : ℝ :=
  (wfSelectedChain N s).enterProb {Fin.last N} i

private theorem haploidFixation_zero {N : ℕ} (hN : 0 < N) (s : ℝ) :
    haploidFixation (N := N) s 0 = 0 := by
  obtain ⟨hA, hR⟩ := wfSelectedChain_boundary hN s
  exact (boundary_parts hA hR).2.1.isClosedSet.enterProb_of_mem_of_disjoint
    (disjoint_last_zero hN) (by simp)

private theorem haploidFixation_last {N : ℕ} (hN : 0 < N) (s : ℝ) :
    haploidFixation s (Fin.last N) = 1 := by
  obtain ⟨hA, hR⟩ := wfSelectedChain_boundary hN s
  exact (boundary_parts hA hR).1.isClosedSet.enterProb_of_mem (by simp)

private theorem haploidFixation_harmonic {N : ℕ} (hN : 0 < N) (s : ℝ) :
    (wfSelectedChain N s).IsHarmonic (haploidFixation s) := by
  obtain ⟨hA, hR⟩ := wfSelectedChain_boundary hN s
  exact (boundary_parts hA hR).1.isClosedSet.enterProb_isHarmonic

private theorem expectedFrequency_tendsto_haploidFixation {N : ℕ} (hN : 0 < N)
    (s : ℝ) (i : Fin (N + 1)) :
    Tendsto (fun n : ℕ => (wfSelectedChain N s).expectN n founderFrequency i)
      atTop (𝓝 (haploidFixation s i)) := by
  let C := wfSelectedChain N s
  let g : Fin (N + 1) → ℝ := founderFrequency - haploidFixation s
  have hz : ∀ j ∈ fixationBoundary N, g j = 0 := by
    intro j hj
    rcases mem_fixationBoundary.mp hj with rfl | rfl
    · simp [g, founderFrequency, haploidFixation_zero hN s]
    · simp [g, founderFrequency, haploidFixation_last hN s, hN.ne']
  have hm (j : Fin (N + 1)) : |g j| ≤ 1 := by
    have hf := founderFrequency_mem j
    have hl := C.enterProb_nonneg {Fin.last N} j
    have hu := C.enterProb_le_one {Fin.last N} j
    change |founderFrequency j - C.enterProb {Fin.last N} j| ≤ 1
    exact abs_le.mpr ⟨by linarith [hf.1], by linarith [hf.2]⟩
  obtain ⟨hA, hR⟩ := wfSelectedChain_boundary hN s
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun n => norm_nonneg _) ?_ (hA.isClosedSet.tendsto_survival hR i)
  intro n
  have h := C.abs_expectN_le_survival hz hm n i
  change |C.expectN n (founderFrequency - haploidFixation s) i| ≤ _ at h
  rw [C.expectN_sub_fun, (haploidFixation_harmonic hN s).expectN_eq n] at h
  simpa [C, Real.norm_eq_abs] using h

theorem haploidFixation_decreasing_per_founder {N : ℕ} (hN : 0 < N) {s : ℝ}
    (hs : 0 ≤ s) (i j : Fin (N + 1)) (hi : 0 < i.val) (hij : i ≤ j) :
    haploidFixation s j / (j : ℝ) ≤ haploidFixation s i / (i : ℝ) := by
  let C := wfSelectedChain N s
  obtain ⟨hA, hR⟩ := wfSelectedChain_boundary hN s
  have h0 := (boundary_parts hA hR).2.1.isClosedSet
  have ht (n : ℕ) : C.expectN n founderFrequency 0 = 0 ∧
      (∀ i, 0 ≤ C.expectN n founderFrequency i) ∧
      DecreasingPerFounder (C.expectN n founderFrequency) := by
    induction n with
    | zero =>
      rw [C.expectN_zero]
      refine ⟨by simp [founderFrequency], fun a => (founderFrequency_mem a).1, ?_⟩
      intro a b ha hab
      have han : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
      have hbn : (b : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le ha hab).ne'
      unfold founderFrequency
      rw [div_right_comm (a : ℝ), div_right_comm (b : ℝ), div_self han, div_self hbn]
    | succ n ih =>
      rw [C.expectN_succ]
      refine ⟨h0.expect_eq_of_const (fun a ha => ?_) (by simp), fun a => ?_, ?_⟩
      · simpa only [Finset.mem_singleton.mp ha] using ih.1
      · rw [C.expect_apply]
        exact sum_nonneg fun x _ => mul_nonneg (C.nonneg _ _) (ih.2.1 x)
      · intro a b ha hab
        exact (selectedStep_perFounder hN hs _ ih.1 ih.2.1 ih.2.2 a b ha hab).1
  exact le_of_tendsto_of_tendsto'
    ((expectedFrequency_tendsto_haploidFixation hN s j).div_const _)
    ((expectedFrequency_tendsto_haploidFixation hN s i).div_const _)
    (fun n => (ht n).2.2 i j hi hij)

theorem haploidFixation_strictly_decreasing_per_founder {N : ℕ} (hN : 0 < N)
    {s : ℝ} (hs : 0 < s) {i j : Fin (N + 1)} (hi : 0 < i.val) (hij : i < j) :
    haploidFixation s j / (j : ℝ) < haploidFixation s i / (i : ℝ) := by
  let C := wfSelectedChain N s
  have ht := (selectedStep_perFounder hN hs.le (haploidFixation s) (haploidFixation_zero hN s)
    (C.enterProb_nonneg {Fin.last N}) (haploidFixation_decreasing_per_founder hN hs.le)
    i j hi hij.le).2 hs hij (by rw [haploidFixation_last hN s]; norm_num)
  have hH : C.expect (haploidFixation s) = haploidFixation s :=
    haploidFixation_harmonic hN s
  rw [show (wfSelectedChain N s).expect (haploidFixation s) = haploidFixation s from hH] at ht
  exact ht


/-- The initial number of copies with the focal beneficial haplotype. -/
def haploidFocalCount {N : ℕ} (i : EqualEffectCount N) : Fin (N + 1) :=
  ⟨i.2.val, by have := i.2.is_le; have := i.1.is_le; omega⟩

/-- Focal fixation at complete linkage from the finite labelled haploid chain. -/
noncomputable def haploidLinkedFixation {N : ℕ} (s : ℝ) (i : EqualEffectCount N) : ℝ :=
  ((equalEffectCountChain (wfSelectedChain N s)).pathLaw i).real
    {ω | ∃ t, ω t = equalEffectAllFocal N}

/-- The isolated binomial chain's hitting probability equals its path fixation event. -/
theorem haploidFixation_path {N : ℕ} (hN : 0 < N) (s : ℝ) (i : Fin (N + 1)) :
    haploidFixation s i = ((wfSelectedChain N s).pathLaw i).real
      {ω | ∃ t, ω t = Fin.last N} := by
  obtain ⟨hA, hR⟩ := wfSelectedChain_boundary hN s
  simpa only [haploidFixation, Finset.mem_singleton] using
    ((boundary_parts hA hR).1.isClosedSet.pathLaw_enter_eq_enterProb i).symm

/-- Equal weights among the beneficial haplotypes give the exact finite factorization. -/
theorem haploidLinkedFixation_eq {N : ℕ} (hN : 0 < N) (s : ℝ) (i : EqualEffectCount N) :
    haploidLinkedFixation s i = haploidFixation s i.1 * equalEffectRatio i := by
  obtain ⟨hA, hR⟩ := wfSelectedChain_boundary hN s
  have hF := (boundary_parts hA hR).1
  have hL := (boundary_parts hA hR).2.1
  unfold haploidLinkedFixation haploidFixation
  refine equalEffectCountChain_focal_fixation hN _ (hL _ (by simp)) (hF _ (by simp))
    (fun j => ?_) i
  let p := wfSelectedFrequency s (founderFrequency j)
  have hp := wfSelectedFrequency_mem s (founderFrequency_mem j)
  change 0 < binomRow N p 0 ∨ 0 < binomRow N p N
  by_cases h : p = 1
  · right
    simp [h, binomRow]
  · left
    have h' : p < 1 := lt_of_le_of_ne hp.2 h
    simpa [binomRow] using pow_pos (sub_pos.mpr h') N

/-- A linked equally favoured rival reduces focal fixation at the same focal copy count. -/
theorem haploidLinkedFixation_le_isolated {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s)
    (i : EqualEffectCount N) :
    haploidLinkedFixation s i ≤ haploidFixation s (haploidFocalCount i) := by
  rw [haploidLinkedFixation_eq hN]
  by_cases hi : 0 < i.2.val
  · have hcount : haploidFocalCount i ≤ i.1 := i.2.is_le
    have h := haploidFixation_decreasing_per_founder hN hs (haploidFocalCount i) i.1 hi hcount
    have hcast : (0 : ℝ) < i.2.val := by exact_mod_cast hi
    change haploidFixation s i.1 * ((i.2.val : ℝ) / i.1.val) ≤ _
    calc
      _ = (haploidFixation s i.1 / (i.1.val : ℝ)) * i.2.val := by ring
      _ ≤ (haploidFixation s (haploidFocalCount i) / (i.2.val : ℝ)) * i.2.val :=
        mul_le_mul_of_nonneg_right h hcast.le
      _ = _ := div_mul_cancel₀ _ hcast.ne'
  · have hval : i.2.val = 0 := by omega
    have hfocal : haploidFocalCount i = 0 := Fin.ext hval
    rw [hfocal, haploidFixation_zero hN s]
    simp [equalEffectRatio, hval]

/-- The reduction is strict when both competing colours are initially present and favoured. -/
theorem haploidLinkedFixation_lt_isolated {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 < s)
    (i : EqualEffectCount N) (hFocal : 0 < i.2.val) (hRival : i.2.val < i.1.val) :
    haploidLinkedFixation s i < haploidFixation s (haploidFocalCount i) := by
  rw [haploidLinkedFixation_eq hN]
  have h := haploidFixation_strictly_decreasing_per_founder hN hs
    (i := haploidFocalCount i) (j := i.1) hFocal hRival
  have hcast : (0 : ℝ) < i.2.val := by exact_mod_cast hFocal
  change haploidFixation s i.1 * ((i.2.val : ℝ) / i.1.val) < _
  calc
    _ = (haploidFixation s i.1 / (i.1.val : ℝ)) * i.2.val := by ring
    _ < (haploidFixation s (haploidFocalCount i) / (i.2.val : ℝ)) * i.2.val :=
      mul_lt_mul_of_pos_right h hcast
    _ = _ := div_mul_cancel₀ _ hcast.ne'


private theorem haploidFixation_neutral_freq {N : ℕ} (hN : 0 < N) (i : Fin (N + 1)) :
    haploidFixation 0 i = founderFrequency i := by
  let C := wfSelectedChain N 0
  obtain ⟨hA, hR⟩ := wfSelectedChain_boundary hN 0
  obtain ⟨hF, hL, hReach⟩ := boundary_parts hA hR
  have h := C.enterProb_eq_of_harmonicOff hF.isClosedSet hL.isClosedSet (disjoint_last_zero hN)
    hReach (h := founderFrequency) (fun j _ => ?_) (fun j hj => ?_) (fun j hj => ?_)
  · exact congrFun h i
  · have hw := wf_expect_id N j
    change (∑ k : Fin (N + 1), wf N j k * (k : ℝ)) = (j : ℝ) at hw
    rw [FinChain.expect_apply]
    have he (k : Fin (N + 1)) : C.P j k = wf N j k := wfSelectedRow_zero N j k
    simp_rw [he, founderFrequency, ← mul_div_assoc]
    rw [← sum_div, hw]
  · obtain rfl := Finset.mem_singleton.mp hj
    simp [founderFrequency, hN.ne']
  · obtain rfl := Finset.mem_singleton.mp hj
    simp [founderFrequency]

/-- With neutral weights the linked and isolated focal fixation probabilities agree. -/
theorem haploidLinkedFixation_neutral_eq_isolated {N : ℕ} (hN : 0 < N)
    (i : EqualEffectCount N) :
    haploidLinkedFixation 0 i = haploidFixation 0 (haploidFocalCount i) := by
  rw [haploidLinkedFixation_eq hN, haploidFixation_neutral_freq hN,
    haploidFixation_neutral_freq hN]
  change (i.1.val : ℝ) / N * ((i.2.val : ℝ) / i.1.val) = (i.2.val : ℝ) / N
  by_cases h : i.1.val = 0
  · have h' : i.2.val = 0 := Nat.eq_zero_of_le_zero (h ▸ i.2.is_le)
    simp [h, h']
  · field_simp [show (i.1.val : ℝ) ≠ 0 by exact_mod_cast h]

/-- Strict interference occurs exactly with two initially present beneficial colours. -/
theorem haploidLinkedFixation_lt_iff {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s)
    (i : EqualEffectCount N) :
    haploidLinkedFixation s i < haploidFixation s (haploidFocalCount i) ↔
      0 < i.2.val ∧ i.2.val < i.1.val ∧ 0 < s := by
  constructor
  · intro h
    have hp : 0 < i.2.val := by
      by_contra! hp
      have hz : i.2.val = 0 := by omega
      have hzero : haploidFocalCount i = 0 := Fin.ext hz
      rw [haploidLinkedFixation_eq hN, hzero, haploidFixation_zero hN s] at h
      simp [equalEffectRatio, hz] at h
    have hr : i.2.val < i.1.val := by
      by_contra! hr
      have he : i.2.val = i.1.val := le_antisymm i.2.is_le hr
      have hsame : haploidFocalCount i = i.1 := Fin.ext he
      have hk' : 0 < i.1.val := he ▸ hp
      have hk : (i.1.val : ℝ) ≠ 0 := by exact_mod_cast hk'.ne'
      rw [haploidLinkedFixation_eq hN, hsame] at h
      simp [equalEffectRatio, he, hk] at h
    have hsel : 0 < s := by
      by_contra! hsel
      obtain rfl : s = 0 := le_antisymm hsel hs
      rw [haploidLinkedFixation_neutral_eq_isolated hN i] at h
      exact (lt_irrefl _) h
    exact ⟨hp, hr, hsel⟩
  · rintro ⟨hp, hr, hsel⟩
    exact haploidLinkedFixation_lt_isolated hN hsel i hp hr

end Rhone.MarkovChain
