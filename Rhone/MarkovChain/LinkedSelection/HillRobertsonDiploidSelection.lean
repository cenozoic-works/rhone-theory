/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.LinkedSelection.HillRobertsonDiploid
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Finite additive diploid Hill–Robertson comparison and uniform scaling limit

In the equal-effect additive diploid Wright–Fisher model at complete linkage (`r = 0`),
focal fixation factorizes as `diploidClassFixation hs i.1 * equalEffectRatio i`.
A size-biased binomial proof shows per-founder fixation decreases in founder count,
giving the exact isolated interference comparison for every finite census `N ≥ 1`.
Exponential sub/superharmonic barriers yield uniform convergence to Durrett (2008),
equation (8.12), as `N → ∞` with `s = σ / (2 * N)`.

Source: durrett2008, §8.2, p. 322 and §8.3, Theorem 8.15, eq. (8.12), pp. 334–336. -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Finset MeasureTheory Set
open scoped Topology

/-- Additive diploid selected-class chain with genotype fitness `(1 + 2s, 1 + s, 1)`. -/
noncomputable def diploidAdditiveChain (N : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    FinChain (Fin (2 * N + 1)) :=
  diploidSelectedCountChain N (1 + 2 * s) (1 + s) 1
    (by positivity) (by positivity) (by norm_num)

private theorem diploidAdditiveChain_boundary {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s) :
    (diploidAdditiveChain N hs).IsAbsorbingSet (fixationBoundary (2 * N)) ∧
      (diploidAdditiveChain N hs).Reaches (fixationBoundary (2 * N)) :=
  diploidSelectedCountChain_boundary hN (1 + 2 * s) (1 + s) 1
    (by positivity) (by positivity) (by norm_num)

/-- One-locus fixation probability of the additive diploid selected class. -/
noncomputable def diploidClassFixation {N : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (i : Fin (2 * N + 1)) : ℝ :=
  (diploidAdditiveChain N hs).enterProb {Fin.last (2 * N)} i

/-- The initial number of copies carrying the focal beneficial haplotype. -/
def diploidFocalCount {N : ℕ} (i : EqualEffectCount (2 * N)) : Fin (2 * N + 1) :=
  ⟨i.2.val, by have := i.2.is_le; have := i.1.is_le; omega⟩

/-- Focal fixation at complete linkage in the additive diploid three-haplotype chain. -/
noncomputable def diploidLinkedFixation {N : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (i : EqualEffectCount (2 * N)) : ℝ :=
  ((equalEffectCountChain (diploidAdditiveChain N hs)).pathLaw i).real
    {ω | ∃ t, ω t = equalEffectAllFocal (2 * N)}

private noncomputable def dipBinomAvg (n : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), binomRow n p j * f j

private theorem dipBinomAvg_succ (n : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    dipBinomAvg (n + 1) p f =
      (1 - p) * dipBinomAvg n p f + p * dipBinomAvg n p (fun j => f (j + 1)) := by
  unfold dipBinomAvg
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
  · simp only [binomRow, Nat.add_sub_add_right, Nat.choose_succ_succ', Nat.cast_add]
    rw [show n - j = n - (j + 1) + 1 by omega, pow_succ' (1 - p), pow_succ' p]
    ring

private theorem dipBinomAvg_antitone (n : ℕ) {p q : ℝ} (hp : 0 ≤ p)
    (hpq : p ≤ q) (hq : q ≤ 1) (f : ℕ → ℝ) (hf : ∀ i < n, f (i + 1) ≤ f i) :
    dipBinomAvg n q f ≤ dipBinomAvg n p f := by
  induction n generalizing f with
  | zero => simp [dipBinomAvg, binomRow]
  | succ n ih =>
    rw [dipBinomAvg_succ, dipBinomAvg_succ]
    have hnext := ih (fun i => f (i + 1)) fun i hi => hf (i + 1) (by omega)
    have hsame := ih f fun i hi => hf i (by omega)
    have hshift : dipBinomAvg n p (fun i => f (i + 1)) ≤ dipBinomAvg n p f := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hf i (by simpa using hi))
        (binomRow_nonneg hp (hpq.trans hq) i)
    calc
      _ ≤ (1 - q) * dipBinomAvg n p f + q * dipBinomAvg n p (fun i => f (i + 1)) :=
        add_le_add (mul_le_mul_of_nonneg_left hsame (sub_nonneg.mpr hq))
          (mul_le_mul_of_nonneg_left hnext (hp.trans hpq))
      _ ≤ _ := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hshift)]

private theorem dipBinomAvg_sizeBias (n : ℕ) (p : ℝ) (f : ℕ → ℝ) (h0 : f 0 = 0) :
    dipBinomAvg (n + 1) p f =
      (n + 1) * p * dipBinomAvg n p (fun j => f (j + 1) / (j + 1 : ℕ)) := by
  unfold dipBinomAvg
  rw [← sum_binomRow_shift n p (fun j => f j / (j : ℝ))]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j = 0
  · simp [hj, h0]
  · have hjR : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
    rw [mul_div_cancel₀ _ hjR]

/-- Allele frequency `(i : ℝ) / (2 * N : ℕ)` in a diploid population of `N` individuals. -/
noncomputable def dipFreq {N : ℕ} (i : Fin (2 * N + 1)) : ℝ :=
  (i : ℝ) / (2 * N : ℕ)

private theorem dipFreq_last {N : ℕ} (hN : 0 < N) : dipFreq (Fin.last (2 * N)) = 1 := by
  have hM : ((2 * N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.mul_ne_zero (by decide) hN.ne'
  change ((2 * N : ℕ) : ℝ) / (2 * N : ℕ) = 1
  exact div_self hM

private theorem dipFreq_mem {N : ℕ} (i : Fin (2 * N + 1)) :
    dipFreq i ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by unfold dipFreq; positivity, ?_⟩
  by_cases hN : N = 0
  · simp [dipFreq, hN]
  · have hpos : (0 : ℝ) < (2 * N : ℕ) := by exact_mod_cast Nat.mul_pos (by decide) (by omega)
    exact (div_le_one hpos).2 (by exact_mod_cast i.is_le)

private noncomputable def dipSelProb (s q : ℝ) : ℝ :=
  Rhone.Dynamics.selStep (1 + 2 * s) (1 + s) 1 q

private theorem diploidAdditiveChain_P {N : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (a k : Fin (2 * N + 1)) :
    (diploidAdditiveChain N hs).P a k = binomRow (2 * N) (dipSelProb s (dipFreq a)) k :=
  rfl

private theorem dipSelProb_eq {s q : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q) :
    dipSelProb s q = q * (1 + s + s * q) / (1 + 2 * s * q) := by
  have h := diploid_equalEffect_selected_class_probability hs hq
  have hpos : (0 : ℝ) < 1 + 2 * s * q := by positivity
  unfold dipSelProb
  rw [h]
  field_simp [hpos.ne']
  ring

private theorem dipSelProb_mem {s q : ℝ} (hs : 0 ≤ s) (hq : q ∈ Icc (0 : ℝ) 1) :
    dipSelProb s q ∈ Icc (0 : ℝ) 1 := by
  rw [dipSelProb_eq hs hq.1]
  have hden : 0 < 1 + 2 * s * q := by nlinarith [hq.1]
  refine ⟨div_nonneg (mul_nonneg hq.1 (by nlinarith [hq.1])) hden.le,
    (div_le_one hden).2 ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hq.2) (show 0 ≤ 1 + s * q by nlinarith [hq.1])]

private theorem dipSelProb_mono {s q₁ q₂ : ℝ} (hs : 0 ≤ s)
    (hq₁ : q₁ ∈ Icc (0 : ℝ) 1) (hq₂ : q₂ ∈ Icc (0 : ℝ) 1) (h : q₁ ≤ q₂) :
    dipSelProb s q₁ ≤ dipSelProb s q₂ := by
  rw [dipSelProb_eq hs hq₁.1, dipSelProb_eq hs hq₂.1]
  have hd₁ : 0 < 1 + 2 * s * q₁ := by nlinarith [hq₁.1]
  have hd₂ : 0 < 1 + 2 * s * q₂ := by nlinarith [hq₂.1]
  rw [div_le_div_iff₀ hd₁ hd₂]
  have hfac : 0 ≤ 1 + s + s * (q₁ + q₂) + 2 * s ^ 2 * q₁ * q₂ := by
    have : 0 ≤ s ^ 2 * q₁ * q₂ := mul_nonneg (mul_nonneg (sq_nonneg s) hq₁.1) hq₂.1
    nlinarith [hq₁.1, hq₂.1]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) hfac]

private theorem dipSelProb_div_eq {s q : ℝ} (hs : 0 ≤ s) (hq : 0 < q) :
    dipSelProb s q / q = (1 + s + s * q) / (1 + 2 * s * q) := by
  rw [dipSelProb_eq hs hq.le]
  have hd : 1 + 2 * s * q ≠ 0 := by positivity
  field_simp [hq.ne', hd]

private theorem dipSelProb_div_le {s q₁ q₂ : ℝ} (hs : 0 ≤ s)
    (hq₁ : 0 < q₁) (h : q₁ ≤ q₂) :
    dipSelProb s q₂ / q₂ ≤ dipSelProb s q₁ / q₁ := by
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ h
  rw [dipSelProb_div_eq hs hq₁, dipSelProb_div_eq hs hq₂]
  have hd₁ : 0 < 1 + 2 * s * q₁ := by positivity
  have hd₂ : 0 < 1 + 2 * s * q₂ := by positivity
  rw [div_le_div_iff₀ hd₂ hd₁]
  nlinarith [mul_nonneg (mul_nonneg hs (show 0 ≤ 1 + 2 * s by linarith)) (sub_nonneg.mpr h)]

private theorem dipSelProb_div_lt {s q₁ q₂ : ℝ} (hs : 0 < s)
    (hq₁ : 0 < q₁) (h : q₁ < q₂) :
    dipSelProb s q₂ / q₂ < dipSelProb s q₁ / q₁ := by
  have hq₂ : 0 < q₂ := hq₁.trans h
  rw [dipSelProb_div_eq hs.le hq₁, dipSelProb_div_eq hs.le hq₂]
  have hd₁ : 0 < 1 + 2 * s * q₁ := by positivity
  have hd₂ : 0 < 1 + 2 * s * q₂ := by positivity
  rw [div_lt_div_iff₀ hd₂ hd₁]
  nlinarith [mul_pos (mul_pos hs (show 0 < 1 + 2 * s by linarith)) (sub_pos.mpr h)]

private def DipDecreasingPerFounder {N : ℕ} (f : Fin (2 * N + 1) → ℝ) : Prop :=
  ∀ i j, 0 < i.val → i ≤ j → f j / (j : ℝ) ≤ f i / (i : ℝ)

private theorem diploidStep_perFounder {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s)
    (f : Fin (2 * N + 1) → ℝ) (hf0 : f 0 = 0) (hf : ∀ i, 0 ≤ f i)
    (hdown : DipDecreasingPerFounder f) (i j : Fin (2 * N + 1))
    (hi : 0 < i.val) (hij : i ≤ j) :
    ((diploidAdditiveChain N hs).expect f j / (j : ℝ) ≤
      (diploidAdditiveChain N hs).expect f i / (i : ℝ)) ∧
      (0 < s → i < j → 0 < f (Fin.last (2 * N)) →
        (diploidAdditiveChain N hs).expect f j / (j : ℝ) <
          (diploidAdditiveChain N hs).expect f i / (i : ℝ)) := by
  have hM : 0 < 2 * N := by omega
  obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  have hm : 2 * N = m + 1 := hm'
  let ext : ℕ → ℝ := fun k => f ⟨min k (2 * N), by omega⟩
  let p : Fin (2 * N + 1) → ℝ := fun a => dipSelProb s (dipFreq a)
  let b : ℝ → ℝ := fun q => dipBinomAvg m q (fun k => ext (k + 1) / (k + 1 : ℕ))
  have hb_nonneg (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) : 0 ≤ b q :=
    sum_nonneg fun k _ => mul_nonneg (binomRow_nonneg hq.1 hq.2 k)
      (div_nonneg (hf _) (Nat.cast_nonneg _))
  have hrow (a : Fin (2 * N + 1)) :
      (diploidAdditiveChain N hs).expect f a = (2 * N : ℕ) * p a * b (p a) := by
    rw [FinChain.expect_apply]
    have hsum : (∑ k : Fin (2 * N + 1), (diploidAdditiveChain N hs).P a k * f k) =
        dipBinomAvg (m + 1) (p a) ext := by
      unfold dipBinomAvg
      simp_rw [diploidAdditiveChain_P]
      rw [← hm, ← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun k _ => ?_
      dsimp only [p, ext]
      congr 2
      exact Fin.ext (by simp [k.is_le])
    rw [hsum, dipBinomAvg_sizeBias m (p a) ext (by simpa [ext] using hf0)]
    have hmR : ((m : ℝ) + 1) = ((2 * N : ℕ) : ℝ) := by exact_mod_cast hm.symm
    rw [hmR]
  have hj : 0 < j.val := lt_of_lt_of_le hi hij
  have hpi := dipSelProb_mem hs (dipFreq_mem i)
  have hpj := dipSelProb_mem hs (dipFreq_mem j)
  have hfreq : dipFreq i ≤ dipFreq j :=
    div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg _)
  have hpij : p i ≤ p j := dipSelProb_mono hs (dipFreq_mem i) (dipFreq_mem j) hfreq
  have hbr : b (p j) ≤ b (p i) := by
    apply dipBinomAvg_antitone m hpi.1 hpij hpj.2
    intro k hk
    let a : Fin (2 * N + 1) := ⟨k + 1, by omega⟩
    let z : Fin (2 * N + 1) := ⟨k + 2, by omega⟩
    have hh := hdown a z (by simp [a]) (by change k + 1 ≤ k + 2; omega)
    norm_num [Nat.cast_add] at hh ⊢
    simpa [ext, a, z, add_assoc, one_add_one_eq_two,
      min_eq_left (show k + 1 ≤ 2 * N by omega),
      min_eq_left (show k + 2 ≤ 2 * N by omega)] using hh
  have hMR : (0 : ℝ) < (2 * N : ℕ) := by exact_mod_cast hM
  have hqi : 0 < dipFreq i := div_pos (by exact_mod_cast hi) hMR
  have hpr : p j / (j : ℝ) ≤ p i / (i : ℝ) := by
    have hdiv := dipSelProb_div_le hs hqi hfreq
    have hrewrite (a : Fin (2 * N + 1)) :
        p a / (a : ℝ) = (dipSelProb s (dipFreq a) / dipFreq a) / (2 * N : ℕ) := by
      dsimp only [p, dipFreq]
      rw [div_div_eq_mul_div, div_right_comm, mul_div_cancel_right₀ _ hMR.ne']
    rw [hrewrite j, hrewrite i]
    exact div_le_div_of_nonneg_right hdiv hMR.le
  have hfactors (a : Fin (2 * N + 1)) :
      (diploidAdditiveChain N hs).expect f a / (a : ℝ) =
        (2 * N : ℕ) * (p a / (a : ℝ)) * b (p a) := by
    rw [hrow]; ring
  have hai : 0 ≤ (2 * N : ℕ) * (p i / (i : ℝ)) :=
    mul_nonneg hMR.le (div_nonneg hpi.1 (Nat.cast_nonneg _))
  rw [hfactors i, hfactors j]
  have hx := mul_le_mul_of_nonneg_left hbr hai
  refine ⟨(mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpr hMR.le) (hb_nonneg _ hpj)).trans hx, ?_⟩
  intro hs' hij' hfLast
  have hfreq' : dipFreq i < dipFreq j :=
    div_lt_div_of_pos_right (by exact_mod_cast hij') hMR
  have hpr' : p j / (j : ℝ) < p i / (i : ℝ) := by
    have hdiv := dipSelProb_div_lt hs' hqi hfreq'
    have hrewrite (a : Fin (2 * N + 1)) :
        p a / (a : ℝ) = (dipSelProb s (dipFreq a) / dipFreq a) / (2 * N : ℕ) := by
      dsimp only [p, dipFreq]
      rw [div_div_eq_mul_div, div_right_comm, mul_div_cancel_right₀ _ hMR.ne']
    rw [hrewrite j, hrewrite i]
    exact div_lt_div_of_pos_right hdiv hMR
  have hpj' : 0 < p j := by
    dsimp only [p]
    rw [dipSelProb_eq hs (dipFreq_mem j).1]
    have hqj : 0 < dipFreq j := div_pos (by exact_mod_cast hj) hMR
    exact div_pos (mul_pos hqj (by positivity)) (by positivity)
  have hb_pos : 0 < b (p j) := by
    have hfext : 0 < ext (m + 1) := by
      have : m + 1 = 2 * N := hm.symm
      simpa [ext, Fin.last, this] using hfLast
    have hterm : 0 < binomRow m (p j) m * (ext (m + 1) / (m + 1 : ℕ)) := by
      rw [show binomRow m (p j) m = p j ^ m by simp [binomRow]]
      exact mul_pos (pow_pos hpj' _) (div_pos hfext (by positivity))
    exact hterm.trans_le (single_le_sum (f := fun k =>
      binomRow m (p j) k * (ext (k + 1) / (k + 1 : ℕ)))
      (fun k _ => mul_nonneg (binomRow_nonneg hpj.1 hpj.2 k)
        (div_nonneg (hf _) (Nat.cast_nonneg _))) (by simp))
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hpr' hMR) hb_pos).trans_le hx

private theorem diploidClassFixation_zero {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s) :
    diploidClassFixation (N := N) hs 0 = 0 := by
  obtain ⟨hA, hR⟩ := diploidAdditiveChain_boundary hN hs
  exact (boundary_parts hA hR).2.1.isClosedSet.enterProb_of_mem_of_disjoint
    (disjoint_last_zero (by omega)) (by simp)

private theorem diploidClassFixation_last {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s) :
    diploidClassFixation hs (Fin.last (2 * N)) = 1 := by
  obtain ⟨hA, hR⟩ := diploidAdditiveChain_boundary hN hs
  exact (boundary_parts hA hR).1.isClosedSet.enterProb_of_mem (by simp)

private theorem diploidClassFixation_harmonic {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s) :
    (diploidAdditiveChain N hs).IsHarmonic (diploidClassFixation hs) := by
  obtain ⟨hA, hR⟩ := diploidAdditiveChain_boundary hN hs
  exact (boundary_parts hA hR).1.isClosedSet.enterProb_isHarmonic

private theorem expectedFreq_tendsto_diploidClassFixation {N : ℕ} (hN : 0 < N)
    {s : ℝ} (hs : 0 ≤ s) (i : Fin (2 * N + 1)) :
    Tendsto (fun n : ℕ => (diploidAdditiveChain N hs).expectN n dipFreq i)
      atTop (𝓝 (diploidClassFixation hs i)) := by
  let C := diploidAdditiveChain N hs
  let g : Fin (2 * N + 1) → ℝ := dipFreq - diploidClassFixation hs
  have hz : ∀ j ∈ fixationBoundary (2 * N), g j = 0 := by
    intro j hj
    rcases mem_fixationBoundary.mp hj with rfl | rfl
    · simp [g, dipFreq, diploidClassFixation_zero hN hs]
    · simp [g, dipFreq_last hN, diploidClassFixation_last hN hs]
  have hm (j : Fin (2 * N + 1)) : |g j| ≤ 1 := by
    have hf := dipFreq_mem j
    have hl := C.enterProb_nonneg {Fin.last (2 * N)} j
    have hu := C.enterProb_le_one {Fin.last (2 * N)} j
    change |dipFreq j - C.enterProb {Fin.last (2 * N)} j| ≤ 1
    exact abs_le.mpr ⟨by linarith [hf.1], by linarith [hf.2]⟩
  obtain ⟨hA, hR⟩ := diploidAdditiveChain_boundary hN hs
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (hA.isClosedSet.tendsto_survival hR i)
  intro n
  have h := C.abs_expectN_le_survival hz hm n i
  change |C.expectN n (dipFreq - diploidClassFixation hs) i| ≤ _ at h
  rw [C.expectN_sub_fun, (diploidClassFixation_harmonic hN hs).expectN_eq n] at h
  simpa [C, Real.norm_eq_abs] using h

/-- Per-founder fixation probability in the additive diploid chain is nonincreasing. -/
theorem diploidClassFixation_decreasing_per_founder {N : ℕ} (hN : 0 < N)
    {s : ℝ} (hs : 0 ≤ s) (i j : Fin (2 * N + 1)) (hi : 0 < i.val) (hij : i ≤ j) :
    diploidClassFixation hs j / (j : ℝ) ≤ diploidClassFixation hs i / (i : ℝ) := by
  let C := diploidAdditiveChain N hs
  obtain ⟨hA, hR⟩ := diploidAdditiveChain_boundary hN hs
  have h0 := (boundary_parts hA hR).2.1.isClosedSet
  have ht (n : ℕ) : C.expectN n dipFreq 0 = 0 ∧
      (∀ a, 0 ≤ C.expectN n dipFreq a) ∧
      DipDecreasingPerFounder (C.expectN n dipFreq) := by
    induction n with
    | zero =>
      rw [C.expectN_zero]
      refine ⟨by simp [dipFreq], fun a => (dipFreq_mem a).1, ?_⟩
      intro a b ha hab
      have han : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
      have hbn : (b : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le ha hab).ne'
      unfold dipFreq
      rw [div_right_comm (a : ℝ), div_right_comm (b : ℝ), div_self han, div_self hbn]
    | succ n ih =>
      rw [C.expectN_succ]
      refine ⟨h0.expect_eq_of_const (fun a ha => ?_) (by simp), fun a => ?_, ?_⟩
      · simpa only [Finset.mem_singleton.mp ha] using ih.1
      · rw [C.expect_apply]
        exact sum_nonneg fun x _ => mul_nonneg (C.nonneg _ _) (ih.2.1 x)
      · intro a b ha hab
        exact (diploidStep_perFounder hN hs _ ih.1 ih.2.1 ih.2.2 a b ha hab).1
  exact le_of_tendsto_of_tendsto'
    ((expectedFreq_tendsto_diploidClassFixation hN hs j).div_const _)
    ((expectedFreq_tendsto_diploidClassFixation hN hs i).div_const _)
    (fun n => (ht n).2.2 i j hi hij)

/-- Under positive additive selection, per-founder fixation strictly decreases. -/
theorem diploidClassFixation_strictly_decreasing_per_founder {N : ℕ} (hN : 0 < N)
    {s : ℝ} (hs : 0 < s) {i j : Fin (2 * N + 1)} (hi : 0 < i.val) (hij : i < j) :
    diploidClassFixation hs.le j / (j : ℝ) < diploidClassFixation hs.le i / (i : ℝ) := by
  let C := diploidAdditiveChain N hs.le
  have ht := (diploidStep_perFounder hN hs.le (diploidClassFixation hs.le)
    (diploidClassFixation_zero hN hs.le) (C.enterProb_nonneg {Fin.last (2 * N)})
    (diploidClassFixation_decreasing_per_founder hN hs.le) i j hi hij.le).2
    hs hij (by rw [diploidClassFixation_last hN hs.le]; norm_num)
  have hH : C.expect (diploidClassFixation hs.le) = diploidClassFixation hs.le :=
    diploidClassFixation_harmonic hN hs.le
  rw [show (diploidAdditiveChain N hs.le).expect (diploidClassFixation hs.le) =
    diploidClassFixation hs.le from hH] at ht
  exact ht

/-- The isolated diploid class hitting probability equals its path fixation event. -/
theorem diploidClassFixation_path {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s)
    (i : Fin (2 * N + 1)) :
    diploidClassFixation hs i =
      ((diploidAdditiveChain N hs).pathLaw i).real {ω | ∃ t, ω t = Fin.last (2 * N)} := by
  obtain ⟨hA, hR⟩ := diploidAdditiveChain_boundary hN hs
  simpa only [diploidClassFixation, Finset.mem_singleton] using
    ((boundary_parts hA hR).1.isClosedSet.pathLaw_enter_eq_enterProb i).symm

/-- Exact finite factorization at complete linkage in the additive diploid chain. -/
theorem diploidLinkedFixation_eq {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s)
    (i : EqualEffectCount (2 * N)) :
    diploidLinkedFixation hs i = diploidClassFixation hs i.1 * equalEffectRatio i :=
  diploid_equalEffect_focal_fixation hN hs i

/-- Source: durrett2008, §8.3, Theorem 8.15. -/
theorem diploidLinkedFixation_le_isolated {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s)
    (i : EqualEffectCount (2 * N)) :
    diploidLinkedFixation hs i ≤ diploidClassFixation hs (diploidFocalCount i) := by
  rw [diploidLinkedFixation_eq hN hs]
  by_cases hi : 0 < i.2.val
  · have hcount : diploidFocalCount i ≤ i.1 := i.2.is_le
    have h := diploidClassFixation_decreasing_per_founder hN hs
      (diploidFocalCount i) i.1 hi hcount
    have hcast : (0 : ℝ) < i.2.val := by exact_mod_cast hi
    change diploidClassFixation hs i.1 * ((i.2.val : ℝ) / i.1.val) ≤ _
    calc
      _ = (diploidClassFixation hs i.1 / (i.1.val : ℝ)) * i.2.val := by ring
      _ ≤ (diploidClassFixation hs (diploidFocalCount i) / (i.2.val : ℝ)) * i.2.val :=
        mul_le_mul_of_nonneg_right h hcast.le
      _ = _ := div_mul_cancel₀ _ hcast.ne'
  · have hval : i.2.val = 0 := by omega
    have hfocal : diploidFocalCount i = 0 := Fin.ext hval
    rw [hfocal, diploidClassFixation_zero hN hs]
    simp [equalEffectRatio, hval]

/-- Source: durrett2008, §8.3, Theorem 8.15. -/
theorem diploidLinkedFixation_lt_isolated {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 < s)
    (i : EqualEffectCount (2 * N)) (hFocal : 0 < i.2.val) (hRival : i.2.val < i.1.val) :
    diploidLinkedFixation hs.le i < diploidClassFixation hs.le (diploidFocalCount i) := by
  rw [diploidLinkedFixation_eq hN hs.le]
  have h := diploidClassFixation_strictly_decreasing_per_founder hN hs
    (i := diploidFocalCount i) (j := i.1) hFocal hRival
  have hcast : (0 : ℝ) < i.2.val := by exact_mod_cast hFocal
  change diploidClassFixation hs.le i.1 * ((i.2.val : ℝ) / i.1.val) < _
  calc
    _ = (diploidClassFixation hs.le i.1 / (i.1.val : ℝ)) * i.2.val := by ring
    _ < (diploidClassFixation hs.le (diploidFocalCount i) / (i.2.val : ℝ)) * i.2.val :=
      mul_lt_mul_of_pos_right h hcast
    _ = _ := div_mul_cancel₀ _ hcast.ne'

private theorem diploidClassFixation_neutral_freq {N : ℕ} (hN : 0 < N)
    (i : Fin (2 * N + 1)) :
    diploidClassFixation (N := N) (s := 0) le_rfl i = dipFreq i := by
  let C := diploidAdditiveChain N (s := 0) le_rfl
  obtain ⟨hA, hR⟩ := diploidAdditiveChain_boundary hN (s := 0) le_rfl
  obtain ⟨hF, hL, hReach⟩ := boundary_parts hA hR
  have h := C.enterProb_eq_of_harmonicOff hF.isClosedSet hL.isClosedSet
    (disjoint_last_zero (by omega)) hReach (h := dipFreq) (fun j _ => ?_)
    (fun j hj => ?_) (fun j hj => ?_)
  · exact congrFun h i
  · have hw := wf_expect_id (2 * N) j
    change (∑ k : Fin (2 * N + 1), wf (2 * N) j k * (k : ℝ)) = (j : ℝ) at hw
    rw [FinChain.expect_apply]
    have he (k : Fin (2 * N + 1)) : C.P j k = wf (2 * N) j k := by
      dsimp only [C]
      rw [diploidAdditiveChain_P]
      have hp : dipSelProb 0 (dipFreq j) = dipFreq j := by
        rw [dipSelProb_eq le_rfl (dipFreq_mem j).1]
        ring
      rw [hp]
      rfl
    simp_rw [he, dipFreq, ← mul_div_assoc]
    rw [← sum_div, hw]
  · obtain rfl := Finset.mem_singleton.mp hj
    exact dipFreq_last hN
  · obtain rfl := Finset.mem_singleton.mp hj
    simp [dipFreq]

/-- Under neutral additive weights (`s = 0`), linked and isolated fixation agree. -/
theorem diploidLinkedFixation_neutral_eq_isolated {N : ℕ} (hN : 0 < N)
    (i : EqualEffectCount (2 * N)) :
    diploidLinkedFixation (N := N) (s := 0) le_rfl i =
      diploidClassFixation (N := N) (s := 0) le_rfl (diploidFocalCount i) := by
  rw [diploidLinkedFixation_eq hN le_rfl, diploidClassFixation_neutral_freq hN,
    diploidClassFixation_neutral_freq hN]
  change (i.1.val : ℝ) / (2 * N : ℕ) * ((i.2.val : ℝ) / i.1.val) =
    (i.2.val : ℝ) / (2 * N : ℕ)
  by_cases h : i.1.val = 0
  · have h' : i.2.val = 0 := Nat.eq_zero_of_le_zero (h ▸ i.2.is_le)
    simp [h, h']
  · field_simp [show (i.1.val : ℝ) ≠ 0 by exact_mod_cast h]

/-- Strict interference holds iff both competing beneficial types and selection are positive. -/
theorem diploidLinkedFixation_lt_iff {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s)
    (i : EqualEffectCount (2 * N)) :
    diploidLinkedFixation hs i < diploidClassFixation hs (diploidFocalCount i) ↔
      0 < i.2.val ∧ i.2.val < i.1.val ∧ 0 < s := by
  constructor
  · intro h
    have hp : 0 < i.2.val := by
      by_contra! hp
      have hz : i.2.val = 0 := by omega
      have hzero : diploidFocalCount i = 0 := Fin.ext hz
      rw [diploidLinkedFixation_eq hN hs, hzero, diploidClassFixation_zero hN hs] at h
      simp [equalEffectRatio, hz] at h
    have hr : i.2.val < i.1.val := by
      by_contra! hr
      have he : i.2.val = i.1.val := le_antisymm i.2.is_le hr
      have hsame : diploidFocalCount i = i.1 := Fin.ext he
      have hk' : 0 < i.1.val := he ▸ hp
      have hk : (i.1.val : ℝ) ≠ 0 := by exact_mod_cast hk'.ne'
      rw [diploidLinkedFixation_eq hN hs, hsame] at h
      simp [equalEffectRatio, he, hk] at h
    have hsel : 0 < s := by
      by_contra! hsel
      obtain rfl : s = 0 := le_antisymm hsel hs
      rw [diploidLinkedFixation_neutral_eq_isolated hN i] at h
      exact (lt_irrefl _) h
    exact ⟨hp, hr, hsel⟩
  · rintro ⟨hp, hr, hsel⟩
    exact diploidLinkedFixation_lt_isolated hN hsel i hp hr

/-- Exponential barrier function `(1 - exp(-λ q)) / (1 - exp(-λ))`. -/
noncomputable def expBarrier (lam q : ℝ) : ℝ :=
  (1 - Real.exp (-(lam * q))) / (1 - Real.exp (-lam))

private theorem binomRow_expect_exp (M : ℕ) (p t : ℝ) :
    ∑ j ∈ range (M + 1), binomRow M p j * Real.exp (-(t * j)) =
      (1 - p * (1 - Real.exp (-t))) ^ M := by
  have h := (add_pow (p * Real.exp (-t)) (1 - p) M).symm
  have hbase : p * Real.exp (-t) + (1 - p) = 1 - p * (1 - Real.exp (-t)) := by ring
  rw [hbase] at h
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  have hexp : Real.exp (-t) ^ j = Real.exp (-(t * j)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  unfold binomRow
  rw [mul_pow, hexp]
  ring

private theorem expectN_le_of_subharmonic {S : Type*} [Fintype S] [DecidableEq S]
    (C : FinChain S) {u : S → ℝ} (hu : ∀ x, u x ≤ C.expect u x) (n : ℕ) :
    ∀ x, u x ≤ C.expectN n u x := by
  induction n with
  | zero => intro x; simp [FinChain.expectN_zero]
  | succ n ih =>
    intro x
    rw [C.expectN_succ, C.expect_apply]
    exact (hu x).trans (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (C.nonneg x y))

private theorem expectN_ge_of_superharmonic {S : Type*} [Fintype S] [DecidableEq S]
    (C : FinChain S) {u : S → ℝ} (hu : ∀ x, C.expect u x ≤ u x) (n : ℕ) :
    ∀ x, C.expectN n u x ≤ u x := by
  induction n with
  | zero => intro x; simp [FinChain.expectN_zero]
  | succ n ih =>
    intro x
    rw [C.expectN_succ, C.expect_apply]
    exact (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (C.nonneg x y)).trans (hu x)

private theorem tendsto_expectN_diploidClassFixation {N : ℕ} (hN : 0 < N)
    {s : ℝ} (hs : 0 ≤ s) {u : Fin (2 * N + 1) → ℝ}
    (hu0 : u 0 = 0) (hu1 : u (Fin.last (2 * N)) = 1) (i : Fin (2 * N + 1)) :
    Tendsto (fun n : ℕ => (diploidAdditiveChain N hs).expectN n u i)
      atTop (𝓝 (diploidClassFixation hs i)) := by
  let C := diploidAdditiveChain N hs
  let g : Fin (2 * N + 1) → ℝ := u - diploidClassFixation hs
  have hz : ∀ j ∈ fixationBoundary (2 * N), g j = 0 := by
    intro j hj
    rcases mem_fixationBoundary.mp hj with rfl | rfl
    · simp [g, hu0, diploidClassFixation_zero hN hs]
    · simp [g, hu1, diploidClassFixation_last hN hs]
  let B : ℝ := ∑ z : Fin (2 * N + 1), |g z|
  have hm (j : Fin (2 * N + 1)) : |g j| ≤ B :=
    Finset.single_le_sum (f := fun z => |g z|) (fun _ _ => abs_nonneg _) (mem_univ j)
  obtain ⟨hA, hR⟩ := diploidAdditiveChain_boundary hN hs
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_
    ((hA.isClosedSet.tendsto_survival hR i).const_mul B |>.trans (by simp))
  intro n
  have h := C.abs_expectN_le_survival hz hm n i
  change |C.expectN n (u - diploidClassFixation hs) i| ≤ B * C.survival _ n i at h
  rw [C.expectN_sub_fun, (diploidClassFixation_harmonic hN hs).expectN_eq n] at h
  simpa [C, Real.norm_eq_abs] using h

private theorem expBarrier_expect_eq {N : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (lam : ℝ) (k : Fin (2 * N + 1)) :
    let t := lam / (2 * N : ℕ)
    (diploidAdditiveChain N hs).expect (fun j => expBarrier lam (dipFreq j)) k =
      (1 - (1 - dipSelProb s (dipFreq k) * (1 - Real.exp (-t))) ^ (2 * N)) /
        (1 - Real.exp (-lam)) := by
  dsimp only
  set t := lam / (2 * N : ℕ)
  rw [FinChain.expect_apply]
  have hsum : ∑ j : Fin (2 * N + 1), (diploidAdditiveChain N hs).P k j *
        expBarrier lam (dipFreq j) =
      (∑ j ∈ range (2 * N + 1),
        binomRow (2 * N) (dipSelProb s (dipFreq k)) j *
          (1 - Real.exp (-(t * j)))) / (1 - Real.exp (-lam)) := by
    simp_rw [diploidAdditiveChain_P]
    change ∑ j : Fin (2 * N + 1),
        binomRow (2 * N) (dipSelProb s (dipFreq k)) j *
          expBarrier lam ((j : ℝ) / (2 * N : ℕ)) = _
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      binomRow (2 * N) (dipSelProb s (dipFreq k)) j *
        expBarrier lam ((j : ℝ) / (2 * N : ℕ))) (2 * N + 1), sum_div]
    refine sum_congr rfl fun j _ => ?_
    unfold expBarrier
    have harg : lam * ((j : ℝ) / (2 * N : ℕ)) = t * j := by
      dsimp only [t]; ring
    rw [harg, mul_div_assoc]
  rw [hsum]
  congr 1
  simp_rw [mul_sub, mul_one, sum_sub_distrib]
  rw [sum_binomRow, binomRow_expect_exp]
  ring

private theorem expBarrier_subharmonic_bound {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s)
    {lam : ℝ} (hlam : 0 < lam)
    (hstep : ∀ k : Fin (2 * N + 1),
      expBarrier (lam / (2 * N : ℕ)) (dipFreq k) ≤ dipSelProb s (dipFreq k)) :
    ∀ k : Fin (2 * N + 1), expBarrier lam (dipFreq k) ≤ diploidClassFixation hs k := by
  let C := diploidAdditiveChain N hs
  let u : Fin (2 * N + 1) → ℝ := fun j => expBarrier lam (dipFreq j)
  have hM : (0 : ℝ) < (2 * N : ℕ) := by exact_mod_cast Nat.mul_pos (by decide) hN
  have hden : 0 < 1 - Real.exp (-lam) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have ht : 0 < lam / (2 * N : ℕ) := div_pos hlam hM
  have hdent : 0 < 1 - Real.exp (-(lam / (2 * N : ℕ))) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hsub : ∀ k, u k ≤ C.expect u k := by
    intro k
    dsimp only [u]
    rw [expBarrier_expect_eq hs lam k]
    unfold expBarrier
    rw [div_le_div_iff_of_pos_right hden]
    have h1 : 1 - dipSelProb s (dipFreq k) * (1 - Real.exp (-(lam / (2 * N : ℕ)))) ≤
        Real.exp (-(lam / (2 * N : ℕ) * dipFreq k)) := by
      have hk := hstep k
      unfold expBarrier at hk
      have hmul := (div_le_iff₀ hdent).1 hk
      linarith
    have hnonneg : 0 ≤ 1 - dipSelProb s (dipFreq k) * (1 - Real.exp (-(lam / (2 * N : ℕ)))) := by
      have hp := (dipSelProb_mem hs (dipFreq_mem k)).2
      have he : 0 ≤ Real.exp (-(lam / (2 * N : ℕ))) := (Real.exp_pos _).le
      nlinarith
    have hpow := pow_le_pow_left₀ hnonneg h1 (2 * N)
    rw [← Real.exp_nat_mul] at hpow
    have harg : (2 * N : ℕ) * -(lam / (2 * N : ℕ) * dipFreq k) = -(lam * dipFreq k) := by
      field_simp [hM.ne']
    rw [harg] at hpow
    linarith
  have hu0 : u 0 = 0 := by simp [u, expBarrier, dipFreq]
  have hu1 : u (Fin.last (2 * N)) = 1 := by
    change expBarrier lam (((2 * N : ℕ) : ℝ) / (2 * N : ℕ)) = 1
    rw [div_self hM.ne', expBarrier, mul_one, div_self hden.ne']
  intro k
  exact ge_of_tendsto (tendsto_expectN_diploidClassFixation hN hs hu0 hu1 k)
    (Eventually.of_forall fun n => expectN_le_of_subharmonic C hsub n k)

private theorem expBarrier_superharmonic_bound {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s)
    {lam : ℝ} (hlam : 0 < lam)
    (hstep : ∀ k : Fin (2 * N + 1),
      dipSelProb s (dipFreq k) ≤ expBarrier (lam / (2 * N : ℕ)) (dipFreq k)) :
    ∀ k : Fin (2 * N + 1), diploidClassFixation hs k ≤ expBarrier lam (dipFreq k) := by
  let C := diploidAdditiveChain N hs
  let u : Fin (2 * N + 1) → ℝ := fun j => expBarrier lam (dipFreq j)
  have hM : (0 : ℝ) < (2 * N : ℕ) := by exact_mod_cast Nat.mul_pos (by decide) hN
  have hden : 0 < 1 - Real.exp (-lam) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have ht : 0 < lam / (2 * N : ℕ) := div_pos hlam hM
  have hdent : 0 < 1 - Real.exp (-(lam / (2 * N : ℕ))) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hsup : ∀ k, C.expect u k ≤ u k := by
    intro k
    dsimp only [u]
    rw [expBarrier_expect_eq hs lam k]
    unfold expBarrier
    rw [div_le_div_iff_of_pos_right hden]
    have h1 : Real.exp (-(lam / (2 * N : ℕ) * dipFreq k)) ≤
        1 - dipSelProb s (dipFreq k) * (1 - Real.exp (-(lam / (2 * N : ℕ)))) := by
      have hk := hstep k
      unfold expBarrier at hk
      have hmul := (le_div_iff₀ hdent).1 hk
      linarith
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le h1 (2 * N)
    rw [← Real.exp_nat_mul] at hpow
    have harg : (2 * N : ℕ) * -(lam / (2 * N : ℕ) * dipFreq k) = -(lam * dipFreq k) := by
      field_simp [hM.ne']
    rw [harg] at hpow
    linarith
  have hu0 : u 0 = 0 := by simp [u, expBarrier, dipFreq]
  have hu1 : u (Fin.last (2 * N)) = 1 := by
    change expBarrier lam (((2 * N : ℕ) : ℝ) / (2 * N : ℕ)) = 1
    rw [div_self hM.ne', expBarrier, mul_one, div_self hden.ne']
  intro k
  exact le_of_tendsto (tendsto_expectN_diploidClassFixation hN hs hu0 hu1 k)
    (Eventually.of_forall fun n => expectN_ge_of_superharmonic C hsup n k)

private theorem nonpos_of_deriv_mono_endpoints {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (h0 : g 0 = 0) (h1 : g 1 = 0) (h2 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ deriv (deriv g) x)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : g q ≤ 0 := by
  by_contra hgt
  push Not at hgt
  have hq0 : 0 < q := lt_of_le_of_ne hq.1 (by rintro rfl; linarith)
  have hq1 : q < 1 := lt_of_le_of_ne hq.2 (by rintro rfl; linarith)
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hd : Differentiable ℝ (deriv g) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hg).2.2.differentiable (by norm_num)
  have hmono : MonotoneOn (deriv g) (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hd.continuous.continuousOn
      hd.differentiableOn (fun x hx => h2 x (interior_subset hx))
  obtain ⟨u, hu, heu⟩ := exists_deriv_eq_slope g hq0 hg.continuous.continuousOn
    hg1.differentiableOn
  obtain ⟨v, hv, hev⟩ := exists_deriv_eq_slope g hq1 hg.continuous.continuousOn
    hg1.differentiableOn
  have hdu : 0 < deriv g u := by
    rw [heu, h0, sub_zero, sub_zero]
    exact div_pos hgt hq0
  have hdv : deriv g v < 0 := by
    rw [hev, h1, zero_sub]
    exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hq1)
  have huv : deriv g u ≤ deriv g v :=
    hmono ⟨hu.1.le, hu.2.le.trans hq.2⟩ ⟨hq.1.trans hv.1.le, hv.2.le⟩ (hu.2.trans hv.1).le
  linarith

private theorem expBarrier_sub_le_quad {t q : ℝ} (ht : 0 < t) (hq : q ∈ Icc (0 : ℝ) 1) :
    expBarrier t q - q ≤ t ^ 2 / (2 * (1 - Real.exp (-t))) * (q * (1 - q)) := by
  have hden : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let c := t ^ 2 / (2 * (1 - Real.exp (-t)))
  let g : ℝ → ℝ := fun x => expBarrier t x - x - c * (x * (1 - x))
  have hg1 (x : ℝ) : HasDerivAt g
      (t * Real.exp (-(t * x)) / (1 - Real.exp (-t)) - 1 - c * (1 - 2 * x)) x := by
    have he : HasDerivAt (fun y => Real.exp (-(t * y))) (-t * Real.exp (-(t * x))) x := by
      simpa [mul_comm] using (((hasDerivAt_id x).const_mul (-t)).exp)
    have hb : HasDerivAt (expBarrier t) (t * Real.exp (-(t * x)) / (1 - Real.exp (-t))) x :=
      ((he.const_sub 1).div_const (1 - Real.exp (-t))).congr_deriv (by ring)
    have hq' : HasDerivAt (fun y => c * (y * (1 - y))) (c * (1 - 2 * x)) x :=
      (((hasDerivAt_id' x).fun_mul ((hasDerivAt_id' x).const_sub 1)).const_mul c).congr_deriv
        (by ring)
    exact (hb.sub (hasDerivAt_id' x)).sub hq'
  have hg2 (x : ℝ) : HasDerivAt (deriv g)
      (2 * c - t ^ 2 * Real.exp (-(t * x)) / (1 - Real.exp (-t))) x := by
    have hdg : deriv g = fun y =>
        t * Real.exp (-(t * y)) / (1 - Real.exp (-t)) - 1 - c * (1 - 2 * y) :=
      funext fun y => (hg1 y).deriv
    rw [hdg]
    have he : HasDerivAt (fun y => Real.exp (-(t * y))) (-t * Real.exp (-(t * x))) x := by
      simpa [mul_comm] using (((hasDerivAt_id x).const_mul (-t)).exp)
    have h1 : HasDerivAt (fun y => t * Real.exp (-(t * y)) / (1 - Real.exp (-t)))
        (-(t ^ 2 * Real.exp (-(t * x)) / (1 - Real.exp (-t)))) x :=
      ((he.const_mul t).div_const (1 - Real.exp (-t))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y => c * (1 - 2 * y)) (-(2 * c)) x :=
      ((((hasDerivAt_id' x).const_mul 2).const_sub 1).const_mul c).congr_deriv (by ring)
    exact ((h1.sub_const 1).sub h2).congr_deriv (by ring)
  have hgC2 : ContDiff ℝ 2 g := by
    apply (contDiff_succ_iff_deriv (n := 1)).mpr
    refine ⟨fun x => (hg1 x).differentiableAt, by simp, ?_⟩
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (hg2 x).differentiableAt, ?_⟩
    have hdd : deriv (deriv g) = fun x =>
        2 * c - t ^ 2 * Real.exp (-(t * x)) / (1 - Real.exp (-t)) :=
      funext fun x => (hg2 x).deriv
    rw [hdd]
    fun_prop
  have hle := nonpos_of_deriv_mono_endpoints hgC2 (by simp [g, expBarrier])
    (by simp [g, expBarrier, div_self hden.ne']) (fun x hx => ?_) hq
  · dsimp only [g] at hle; linarith
  · rw [(hg2 x).deriv]
    have he1 : Real.exp (-(t * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
    have h2c : 2 * c = t ^ 2 / (1 - Real.exp (-t)) := by dsimp only [c]; field_simp [hden.ne']
    rw [h2c]
    have hnum : t ^ 2 * Real.exp (-(t * x)) ≤ t ^ 2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left he1 (sq_nonneg t)
    have hdiv := div_le_div_of_nonneg_right hnum hden.le
    linarith

private theorem quad_le_expBarrier_sub {t q : ℝ} (ht : 0 < t) (hq : q ∈ Icc (0 : ℝ) 1) :
    t ^ 2 * Real.exp (-t) / (2 * (1 - Real.exp (-t))) * (q * (1 - q)) ≤ expBarrier t q - q := by
  have hden : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let c := t ^ 2 * Real.exp (-t) / (2 * (1 - Real.exp (-t)))
  let g : ℝ → ℝ := fun x => c * (x * (1 - x)) - (expBarrier t x - x)
  have hg1 (x : ℝ) : HasDerivAt g
      (c * (1 - 2 * x) - (t * Real.exp (-(t * x)) / (1 - Real.exp (-t)) - 1)) x := by
    have he : HasDerivAt (fun y => Real.exp (-(t * y))) (-t * Real.exp (-(t * x))) x := by
      simpa [mul_comm] using (((hasDerivAt_id x).const_mul (-t)).exp)
    have hb : HasDerivAt (expBarrier t) (t * Real.exp (-(t * x)) / (1 - Real.exp (-t))) x :=
      ((he.const_sub 1).div_const (1 - Real.exp (-t))).congr_deriv (by ring)
    have hq' : HasDerivAt (fun y => c * (y * (1 - y))) (c * (1 - 2 * x)) x :=
      (((hasDerivAt_id' x).fun_mul ((hasDerivAt_id' x).const_sub 1)).const_mul c).congr_deriv
        (by ring)
    exact hq'.sub (hb.sub (hasDerivAt_id' x))
  have hg2 (x : ℝ) : HasDerivAt (deriv g)
      (t ^ 2 * Real.exp (-(t * x)) / (1 - Real.exp (-t)) - 2 * c) x := by
    have hdg : deriv g = fun y =>
        c * (1 - 2 * y) - (t * Real.exp (-(t * y)) / (1 - Real.exp (-t)) - 1) :=
      funext fun y => (hg1 y).deriv
    rw [hdg]
    have he : HasDerivAt (fun y => Real.exp (-(t * y))) (-t * Real.exp (-(t * x))) x := by
      simpa [mul_comm] using (((hasDerivAt_id x).const_mul (-t)).exp)
    have h1 : HasDerivAt (fun y => t * Real.exp (-(t * y)) / (1 - Real.exp (-t)))
        (-(t ^ 2 * Real.exp (-(t * x)) / (1 - Real.exp (-t)))) x :=
      ((he.const_mul t).div_const (1 - Real.exp (-t))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y => c * (1 - 2 * y)) (-(2 * c)) x :=
      ((((hasDerivAt_id' x).const_mul 2).const_sub 1).const_mul c).congr_deriv (by ring)
    exact (h2.sub (h1.sub_const 1)).congr_deriv (by ring)
  have hgC2 : ContDiff ℝ 2 g := by
    apply (contDiff_succ_iff_deriv (n := 1)).mpr
    refine ⟨fun x => (hg1 x).differentiableAt, by simp, ?_⟩
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (hg2 x).differentiableAt, ?_⟩
    have hdd : deriv (deriv g) = fun x =>
        t ^ 2 * Real.exp (-(t * x)) / (1 - Real.exp (-t)) - 2 * c :=
      funext fun x => (hg2 x).deriv
    rw [hdd]
    fun_prop
  have hle := nonpos_of_deriv_mono_endpoints hgC2 (by simp [g, expBarrier])
    (by simp [g, expBarrier, div_self hden.ne']) (fun x hx => ?_) hq
  · dsimp only [g] at hle; linarith
  · rw [(hg2 x).deriv]
    have het : Real.exp (-t) ≤ Real.exp (-(t * x)) :=
      Real.exp_le_exp.mpr (by nlinarith [hx.2])
    have h2c : 2 * c = t ^ 2 * Real.exp (-t) / (1 - Real.exp (-t)) := by
      dsimp only [c]; field_simp [hden.ne']
    rw [h2c]
    have hnum := mul_le_mul_of_nonneg_left het (sq_nonneg t)
    have hdiv := div_le_div_of_nonneg_right hnum hden.le
    linarith

/-- Uniform lower exponential barrier for the scaled additive diploid class chain.
Source: durrett2008, §8.3, eq. (8.12). -/
theorem diploidClassFixation_ge_expBarrier_scaled {N : ℕ} (hN : 0 < N)
    {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (hcond : lam * (1 + lam / (2 * N : ℕ)) * (1 + 2 * (σ / (2 * N : ℕ))) ≤ 2 * σ)
    (k : Fin (2 * N + 1)) :
    expBarrier lam (dipFreq k) ≤
      diploidClassFixation (N := N) (s := σ / (2 * N : ℕ)) (by positivity) k := by
  have hM : (0 : ℝ) < (2 * N : ℕ) := by exact_mod_cast Nat.mul_pos (by decide) hN
  set t := lam / (2 * N : ℕ)
  have ht : 0 < t := div_pos hlam hM
  have hden : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hexp : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hmul_exp : (1 + t) * Real.exp (-t) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-t)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  have h1sub : t / (1 + t) ≤ 1 - Real.exp (-t) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hcoeff : t ^ 2 / (2 * (1 - Real.exp (-t))) ≤ t * (1 + t) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h := mul_le_mul_of_nonneg_left h1sub (show 0 ≤ t * (1 + t) by positivity)
    have hcancel : t * (1 + t) * (t / (1 + t)) = t ^ 2 := by
      field_simp [(show 1 + t ≠ 0 by positivity)]
    nlinarith
  have hstep_cond : t ^ 2 / (2 * (1 - Real.exp (-t))) ≤
      (σ / (2 * N : ℕ)) / (1 + 2 * (σ / (2 * N : ℕ))) := by
    refine hcoeff.trans ?_
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hscale : t * (1 + t) * (1 + 2 * (σ / (2 * N : ℕ))) * (2 * N : ℕ) =
        lam * (1 + lam / (2 * N : ℕ)) * (1 + 2 * (σ / (2 * N : ℕ))) := by
      dsimp only [t]; field_simp [hM.ne']
    have hrhs : σ / (2 * N : ℕ) * 2 * (2 * N : ℕ) = 2 * σ := by field_simp [hM.ne']
    nlinarith
  refine expBarrier_subharmonic_bound hN (by positivity) hlam (fun j => ?_) k
  have hj := dipFreq_mem j
  have hs : 0 ≤ σ / (2 * N : ℕ) := by positivity
  have h1 := expBarrier_sub_le_quad ht hj
  have h2 := diploid_equalEffect_selected_class_probability hs hj.1
  have hden' : 1 + 2 * (σ / (2 * N : ℕ)) * dipFreq j ≤ 1 + 2 * (σ / (2 * N : ℕ)) := by
    nlinarith [hj.2]
  have hdiv : (σ / (2 * N : ℕ)) / (1 + 2 * (σ / (2 * N : ℕ))) ≤
      (σ / (2 * N : ℕ)) / (1 + 2 * (σ / (2 * N : ℕ)) * dipFreq j) :=
    div_le_div_of_nonneg_left hs (by nlinarith [hj.1]) hden'
  have hqnn : 0 ≤ dipFreq j * (1 - dipFreq j) := mul_nonneg hj.1 (sub_nonneg.mpr hj.2)
  have hmul := mul_le_mul_of_nonneg_right (hstep_cond.trans hdiv) hqnn
  change expBarrier t (dipFreq j) ≤ dipSelProb (σ / (2 * N : ℕ)) (dipFreq j)
  unfold dipSelProb
  rw [h2]
  have hr : σ / (2 * N : ℕ) * dipFreq j * (1 - dipFreq j) /
      (1 + 2 * (σ / (2 * N : ℕ)) * dipFreq j) =
      (σ / (2 * N : ℕ)) / (1 + 2 * (σ / (2 * N : ℕ)) * dipFreq j) *
        (dipFreq j * (1 - dipFreq j)) := by ring
  linarith

/-- Uniform upper exponential barrier for the scaled additive diploid class chain.
Source: durrett2008, §8.3, eq. (8.12). -/
theorem diploidClassFixation_le_expBarrier_scaled {N : ℕ} (hN : 0 < N)
    {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (hcond : 2 * σ ≤ lam * (1 - lam / (2 * N : ℕ)))
    (k : Fin (2 * N + 1)) :
    diploidClassFixation (N := N) (s := σ / (2 * N : ℕ)) (by positivity) k ≤
      expBarrier lam (dipFreq k) := by
  have hM : (0 : ℝ) < (2 * N : ℕ) := by exact_mod_cast Nat.mul_pos (by decide) hN
  set t := lam / (2 * N : ℕ)
  have ht : 0 < t := div_pos hlam hM
  have hden : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hexp : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have h1sub : 1 - Real.exp (-t) ≤ t := by linarith
  have h1t : 0 < 1 - t := by nlinarith
  have hcoeff : t * (1 - t) / 2 ≤ t ^ 2 * Real.exp (-t) / (2 * (1 - Real.exp (-t))) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have h1 : t * (1 - t) * (1 - Real.exp (-t)) ≤ t * (1 - t) * t :=
      mul_le_mul_of_nonneg_left h1sub (by positivity)
    have h2 : t ^ 2 * (1 - t) ≤ t ^ 2 * Real.exp (-t) :=
      mul_le_mul_of_nonneg_left hexp (sq_nonneg t)
    nlinarith
  have hstep_cond : σ / (2 * N : ℕ) ≤
      t ^ 2 * Real.exp (-t) / (2 * (1 - Real.exp (-t))) := by
    refine le_trans ?_ hcoeff
    have hscale : t * (1 - t) * (2 * N : ℕ) = lam * (1 - lam / (2 * N : ℕ)) := by
      dsimp only [t]; field_simp [hM.ne']
    have hlhs : σ / (2 * N : ℕ) * 2 * (2 * N : ℕ) = 2 * σ := by field_simp [hM.ne']
    nlinarith
  refine expBarrier_superharmonic_bound hN (by positivity) hlam (fun j => ?_) k
  have hj := dipFreq_mem j
  have hs : 0 ≤ σ / (2 * N : ℕ) := by positivity
  have h1 := quad_le_expBarrier_sub ht hj
  have h2 := diploid_equalEffect_selected_class_probability hs hj.1
  have hden' : 1 ≤ 1 + 2 * (σ / (2 * N : ℕ)) * dipFreq j := by nlinarith [hj.1]
  have hdiv : (σ / (2 * N : ℕ)) / (1 + 2 * (σ / (2 * N : ℕ)) * dipFreq j) ≤
      σ / (2 * N : ℕ) := div_le_self hs hden'
  have hqnn : 0 ≤ dipFreq j * (1 - dipFreq j) := mul_nonneg hj.1 (sub_nonneg.mpr hj.2)
  have hmul := mul_le_mul_of_nonneg_right (hdiv.trans hstep_cond) hqnn
  change dipSelProb (σ / (2 * N : ℕ)) (dipFreq j) ≤ expBarrier t (dipFreq j)
  unfold dipSelProb
  rw [h2]
  have hr : σ / (2 * N : ℕ) * dipFreq j * (1 - dipFreq j) /
      (1 + 2 * (σ / (2 * N : ℕ)) * dipFreq j) =
      (σ / (2 * N : ℕ)) / (1 + 2 * (σ / (2 * N : ℕ)) * dipFreq j) *
        (dipFreq j * (1 - dipFreq j)) := by ring
  linarith

/-- Uniform finite-census sandwich for linked diploid fixation under `s = σ / (2N)`.
Source: durrett2008, §8.3, Theorem 8.15 and eq. (8.12), pp. 334–336. -/
theorem diploidLinkedFixation_scaled_sandwich {N : ℕ} (hN : 0 < N)
    {σ lamLo lamHi : ℝ} (hσ : 0 < σ) (hlo : 0 < lamLo) (hhi : 0 < lamHi)
    (hcondLo : lamLo * (1 + lamLo / (2 * N : ℕ)) * (1 + 2 * (σ / (2 * N : ℕ))) ≤ 2 * σ)
    (hcondHi : 2 * σ ≤ lamHi * (1 - lamHi / (2 * N : ℕ)))
    (i : EqualEffectCount (2 * N)) :
    expBarrier lamLo (dipFreq i.1) * equalEffectRatio i ≤
      diploidLinkedFixation (N := N) (s := σ / (2 * N : ℕ)) (by positivity) i ∧
    diploidLinkedFixation (N := N) (s := σ / (2 * N : ℕ)) (by positivity) i ≤
      expBarrier lamHi (dipFreq i.1) * equalEffectRatio i := by
  rw [diploidLinkedFixation_eq hN (by positivity) i]
  have hr := (equalEffectRatio_mem i).1
  exact ⟨mul_le_mul_of_nonneg_right
      (diploidClassFixation_ge_expBarrier_scaled hN hσ hlo hcondLo i.1) hr,
    mul_le_mul_of_nonneg_right
      (diploidClassFixation_le_expBarrier_scaled hN hσ hhi hcondHi i.1) hr⟩

end Rhone.MarkovChain
