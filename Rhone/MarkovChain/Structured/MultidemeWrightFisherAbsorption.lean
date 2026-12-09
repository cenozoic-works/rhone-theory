/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Structured.IslandFixation

/-! # Fixation and absorption time in the finite multi-deme Wright–Fisher chain

Each destination deme draws from its backward migration row, applies genic selection
to the migrant allele frequency, and samples its own number of copies. -/

@[expose] public section

namespace Rhone.MarkovChain.MultidemeWrightFisher

open Finset Matrix MeasureTheory
open IslandFixation (frequency frequency_mem frequency_eq_one)

variable {D : Type*} [Fintype D] [DecidableEq D]

abbrev State (M : D → ℕ) := (k : D) → Fin (M k + 1)

def loss (M : D → ℕ) : State M := fun _ => 0
def fixation (M : D → ℕ) : State M := fun k => Fin.last (M k)
def boundary (M : D → ℕ) : Finset (State M) := {fixation M} ∪ {loss M}

noncomputable def migrantFrequency {M : D → ℕ} (m : Matrix D D ℝ)
    (x : State M) (k : D) : ℝ :=
  ∑ j, m k j * frequency (x j)

private theorem migrantFrequency_mem {M : D → ℕ} (hM : ∀ j, 0 < M j)
    {m : Matrix D D ℝ} (hm : m ∈ rowStochastic ℝ D) (x : State M) (k : D) :
    migrantFrequency m x k ∈ Set.Icc 0 1 := by
  obtain ⟨hn, hs⟩ := mem_rowStochastic_iff_sum.mp hm
  constructor
  · exact sum_nonneg fun j _ => mul_nonneg (hn _ _) (frequency_mem (hM j) (x j)).1
  · calc
      migrantFrequency m x k ≤ ∑ j, m k j * 1 :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (frequency_mem (hM j) (x j)).2 (hn _ _)
      _ = 1 := by simpa using hs k

/-- The resident offspring parameter, with relative allelic weight `exp s`. -/
noncomputable def offspringProbability {M : D → ℕ} (m : Matrix D D ℝ)
    (s : ℝ) (x : State M) (k : D) : ℝ :=
  wfSelectedFrequency s (migrantFrequency m x k)

omit [DecidableEq D] in
theorem offspringProbability_log_weight {M : D → ℕ} (m : Matrix D D ℝ) {w : ℝ}
    (hw : 0 < w) (x : State M) (k : D) :
    offspringProbability m (Real.log w) x k =
      w * migrantFrequency m x k / (1 - migrantFrequency m x k + w * migrantFrequency m x k) := by
  simp [offspringProbability, wfSelectedFrequency, wfSelectionNormalizer, Real.exp_log hw]

private theorem binom_sum (n : ℕ) (p : ℝ) : ∑ i : Fin (n + 1), binomRow n p i = 1 :=
  (Fin.sum_univ_eq_sum_range (fun i => binomRow n p i) _).trans (sum_binomRow n p)

/-- Synchronous Wright–Fisher sampling, independently across destination demes. -/
noncomputable def chain {M : D → ℕ} (hM : ∀ j, 0 < M j) (m : Matrix D D ℝ)
    (hm : m ∈ rowStochastic ℝ D) (s : ℝ) : FinChain (State M) where
  P x y := ∏ j, binomRow (M j) (offspringProbability m s x j) (y j)
  nonneg x y := prod_nonneg fun j _ => by
    have h := wfSelectedFrequency_mem s (migrantFrequency_mem hM hm x j)
    exact binomRow_nonneg h.1 h.2 (y j)
  row_sum x := by
    rw [← Fintype.prod_sum (fun j (i : Fin (M j + 1)) =>
      binomRow (M j) (offspringProbability m s x j) i)]
    exact prod_eq_one fun j _ => binom_sum (M j) (offspringProbability m s x j)

private theorem loss_absorbing {M : D → ℕ} (hM : ∀ j, 0 < M j) (m : Matrix D D ℝ)
    (hm : m ∈ rowStochastic ℝ D) (s : ℝ) :
    (chain hM m hm s).IsAbsorbingSet {loss M} := by
  intro x hx
  obtain rfl := mem_singleton.mp hx
  change (∏ j, binomRow (M j) (offspringProbability m s (loss M) j) 0) = 1
  simp [offspringProbability, migrantFrequency, loss, frequency, wfSelectedFrequency_zero, binomRow]

private theorem fixation_absorbing {M : D → ℕ} (hM : ∀ j, 0 < M j) (m : Matrix D D ℝ)
    (hm : m ∈ rowStochastic ℝ D) (s : ℝ) :
    (chain hM m hm s).IsAbsorbingSet {fixation M} := by
  intro x hx
  obtain rfl := mem_singleton.mp hx
  change (∏ j, binomRow (M j) (offspringProbability m s (fixation M) j) (M j)) = 1
  have hfreq (j : D) : frequency (fixation M j) = 1 :=
    (frequency_eq_one (hM j) _).2 rfl
  simp [offspringProbability, migrantFrequency, hfreq,
    (mem_rowStochastic_iff_sum.mp hm).2, wfSelectedFrequency_one, binomRow]

theorem boundary_absorbing {M : D → ℕ} (hM : ∀ j, 0 < M j) (m : Matrix D D ℝ)
    (hm : m ∈ rowStochastic ℝ D) (s : ℝ) :
    (chain hM m hm s).IsAbsorbingSet (boundary M) := by
  intro x hx
  rcases mem_union.mp hx with h | h
  · exact fixation_absorbing hM m hm s x h
  · exact loss_absorbing hM m hm s x h

omit [Fintype D] [DecidableEq D] in
private theorem boundary_disjoint [Nonempty D] {M : D → ℕ} (hM : ∀ j, 0 < M j) :
    Disjoint ({fixation M} : Finset (State M)) {loss M} := by
  rw [Finset.disjoint_singleton]
  intro h
  obtain ⟨j⟩ := ‹Nonempty D›
  have z := congrArg (fun x : State M => (x j).val) h
  have he : M j = 0 := z
  exact (hM j).ne' he

/-- Fixation probability for the haploid model, whose state includes every deme count. -/
theorem haploid_fixation_probability [Nonempty D] {N : D → ℕ} (hN : ∀ j, 0 < N j)
    (m : Matrix D D ℝ) (hm : m ∈ rowStochastic ℝ D) (s : ℝ)
    (hR : (chain hN m hm s).Reaches (boundary N)) :
    FixationProbSpec (chain hN m hm s) {fixation N} {loss N} :=
  finchain_fixation_prob (fixation_absorbing hN m hm s) (loss_absorbing hN m hm s)
    (boundary_disjoint hN) hR

/-- Mean absorption time for the haploid island census, measured in synchronous generations. -/
theorem haploid_mean_absorption_time {N : D → ℕ} (hN : ∀ j, 0 < N j)
    (m : Matrix D D ℝ) (hm : m ∈ rowStochastic ℝ D) (s : ℝ)
    (hR : (chain hN m hm s).Reaches (boundary N)) :
    MeanTimeSpec (chain hN m hm s) (boundary N) :=
  finchain_mean_time (boundary_absorbing hN m hm s) hR

/-- Fixation probability for the diploid gene-copy census. -/
theorem diploid_fixation_probability [Nonempty D] {N : D → ℕ} (hN : ∀ j, 0 < N j)
    (m : Matrix D D ℝ) (hm : m ∈ rowStochastic ℝ D) (s : ℝ)
    (hR : (chain (M := fun j => 2 * N j) (fun j => by have := hN j; omega) m hm s).Reaches
      (boundary (fun j => 2 * N j))) :
    FixationProbSpec (chain (M := fun j => 2 * N j) (fun j => by have := hN j; omega) m hm s)
      {fixation (fun j => 2 * N j)} {loss (fun j => 2 * N j)} :=
  haploid_fixation_probability (fun j => by have := hN j; omega) m hm s hR

/-- Mean absorption time for the diploid gene-copy census, measured in synchronous generations. -/
theorem diploid_mean_absorption_time {N : D → ℕ} (hN : ∀ j, 0 < N j)
    (m : Matrix D D ℝ) (hm : m ∈ rowStochastic ℝ D) (s : ℝ)
    (hR : (chain (M := fun j => 2 * N j) (fun j => by have := hN j; omega) m hm s).Reaches
      (boundary (fun j => 2 * N j))) :
    MeanTimeSpec (chain (M := fun j => 2 * N j) (fun j => by have := hN j; omega) m hm s)
      (boundary (fun j => 2 * N j)) :=
  haploid_mean_absorption_time (fun j => by have := hN j; omega) m hm s hR

private theorem offspringProbability_pos {M : D → ℕ} (hM : ∀ j, 0 < M j)
    (m : Matrix D D ℝ) (hm : m ∈ rowStochastic ℝ D) (s : ℝ) (x : State M)
    {k j : D} (hmkj : 0 < m k j) (hxj : 0 < frequency (x j)) :
    0 < offspringProbability m s x k := by
  have hn := (mem_rowStochastic_iff_sum.mp hm).1
  have hy : 0 < migrantFrequency m x k :=
    (mul_pos hmkj hxj).trans_le (single_le_sum
      (f := fun d => m k d * frequency (x d))
      (fun d _ => mul_nonneg (hn _ _) (frequency_mem (hM d) (x d)).1) (mem_univ j))
  exact div_pos (mul_pos (Real.exp_pos s) hy)
    (wfSelectionNormalizer_pos s (migrantFrequency_mem hM hm x k))

private theorem offspringProbability_lt_one {M : D → ℕ} (hM : ∀ j, 0 < M j)
    (m : Matrix D D ℝ) (hm : m ∈ rowStochastic ℝ D) (s : ℝ) (x : State M)
    {k j : D} (hmkj : 0 < m k j) (hxj : frequency (x j) < 1) :
    offspringProbability m s x k < 1 := by
  obtain ⟨hn, hs⟩ := mem_rowStochastic_iff_sum.mp hm
  have hy : migrantFrequency m x k < 1 := by
    calc
      migrantFrequency m x k < ∑ d, m k d * 1 := sum_lt_sum
        (fun d _ => mul_le_mul_of_nonneg_left (frequency_mem (hM d) (x d)).2 (hn _ _))
        ⟨j, mem_univ j, mul_lt_mul_of_pos_left hxj hmkj⟩
      _ = 1 := by simpa using hs k
  apply (div_lt_one (wfSelectionNormalizer_pos s (migrantFrequency_mem hM hm x k))).2
  unfold wfSelectionNormalizer
  linarith

private theorem fixation_transition_pos {M : D → ℕ} (hM : ∀ j, 0 < M j)
    (m : Matrix D D ℝ) (hm : m ∈ rowStochastic ℝ D) (s : ℝ) (x : State M)
    (hq : ∀ j, 0 < offspringProbability m s x j) :
    0 < (chain hM m hm s).P x (fixation M) := by
  change 0 < ∏ j, binomRow (M j) (offspringProbability m s x j) (M j)
  refine prod_pos fun j _ => ?_
  simpa [binomRow] using pow_pos (hq j) (M j)

private theorem loss_transition_pos {M : D → ℕ} (hM : ∀ j, 0 < M j)
    (m : Matrix D D ℝ) (hm : m ∈ rowStochastic ℝ D) (s : ℝ) (x : State M)
    (hq : ∀ j, offspringProbability m s x j < 1) :
    0 < (chain hM m hm s).P x (loss M) := by
  change 0 < ∏ j, binomRow (M j) (offspringProbability m s x j) 0
  refine prod_pos fun j _ => ?_
  simpa [binomRow] using pow_pos (sub_pos.mpr (hq j)) (M j)

/-- A common parental source gives every state access to at least one global endpoint. -/
theorem reaches_of_common_parent {M : D → ℕ} (hM : ∀ j, 0 < M j)
    (m : Matrix D D ℝ) (hm : m ∈ rowStochastic ℝ D) (s : ℝ)
    (j : D) (hparent : ∀ k, 0 < m k j) :
    (chain hM m hm s).Reaches (boundary M) := by
  intro x
  by_cases hj : 0 < frequency (x j)
  · refine ⟨1, fixation M, by simp [boundary], ?_⟩
    rw [FinChain.stepN_one]
    exact fixation_transition_pos hM m hm s x
      (fun k => offspringProbability_pos hM m hm s x (hparent k) hj)
  · refine ⟨1, loss M, by simp [boundary], ?_⟩
    rw [FinChain.stepN_one]
    exact loss_transition_pos hM m hm s x
      (fun k => offspringProbability_lt_one hM m hm s x (hparent k) (by linarith))

/-- Strictly positive migration gives both global endpoints positive one-step probability
from every mixed state. -/
theorem mixed_state_reaches_both_in_one_step {M : D → ℕ} (hM : ∀ j, 0 < M j)
    (m : Matrix D D ℝ) (hm : m ∈ rowStochastic ℝ D) (s : ℝ)
    (hpos : ∀ k j, 0 < m k j) (x : State M) (hx : x ∉ boundary M) :
    0 < (chain hM m hm s).P x (fixation M) ∧ 0 < (chain hM m hm s).P x (loss M) := by
  have ha : ∃ j, 0 < frequency (x j) := by
    by_contra! h
    apply hx
    have he : x = loss M := by
      funext j
      apply Fin.ext
      have hj := le_antisymm (h j) (frequency_mem (hM j) (x j)).1
      have hMj : (M j : ℝ) ≠ 0 := by exact_mod_cast (hM j).ne'
      have hv : ((x j).val : ℝ) = 0 := by
        simpa [frequency, hMj] using hj
      change (x j).val = 0
      exact_mod_cast hv
    simp [boundary, he]
  have hb : ∃ j, frequency (x j) < 1 := by
    by_contra! h
    apply hx
    have he : x = fixation M := funext fun j =>
      (frequency_eq_one (hM j) (x j)).1 (le_antisymm (frequency_mem (hM j) (x j)).2 (h j))
    simp [boundary, he]
  obtain ⟨j, hj⟩ := ha
  obtain ⟨d, hd⟩ := hb
  exact ⟨fixation_transition_pos hM m hm s x
      (fun k => offspringProbability_pos hM m hm s x (hpos k j) hj),
    loss_transition_pos hM m hm s x
      (fun k => offspringProbability_lt_one hM m hm s x (hpos k d) hd)⟩

private theorem binom_frequency_sum {n : ℕ} (hn : 0 < n) (q : ℝ) :
    (∑ i : Fin (n + 1), binomRow n q i * frequency i) = q := by
  unfold frequency
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => binomRow n q i * ((i : ℝ) / n))]
  simp_rw [← mul_div_assoc]
  rw [← sum_div, sum_binomRow_mul]
  exact mul_div_cancel_left₀ q (by exact_mod_cast hn.ne')

/-- Each deme's first moment uses its own sampling census and selected migrant frequency. -/
theorem expect_frequency {M : D → ℕ} (hM : ∀ j, 0 < M j)
    (m : Matrix D D ℝ) (hm : m ∈ rowStochastic ℝ D) (s : ℝ) (x : State M) (k : D) :
    (chain hM m hm s).expect (fun y => frequency (y k)) x = offspringProbability m s x k := by
  let f (j : D) (i : Fin (M j + 1)) := binomRow (M j) (offspringProbability m s x j) i
  let g (j : D) (i : Fin (M j + 1)) := f j i * if j = k then frequency i else 1
  have hprod (y : State M) :
      (∏ j, g j (y j)) = (∏ j, f j (y j)) * frequency (y k) := by
    simp only [g, prod_mul_distrib]
    congr 1
    rw [prod_eq_single k]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [FinChain.expect_apply]
  change (∑ y : State M, (∏ j, f j (y j)) * frequency (y k)) = _
  simp_rw [← hprod]
  rw [← Fintype.prod_sum g, prod_eq_single k]
  · simp only [g]
    exact binom_frequency_sum (hM k) _
  · intro j _ hj
    simp [g, hj, f, binom_sum]
  · simp

omit [DecidableEq D] in
noncomputable def weightedFrequency {M : D → ℕ} (π : D → ℝ) (x : State M) : ℝ :=
  ∑ k, π k * frequency (x k)

private theorem weightedFrequency_harmonic {M : D → ℕ} (hM : ∀ j, 0 < M j)
    (m : Matrix D D ℝ) (hm : m ∈ rowStochastic ℝ D) (π : D → ℝ)
    (hπ : ∀ j, ∑ k, π k * m k j = π j) :
    (chain hM m hm 0).IsHarmonic (weightedFrequency π) := by
  let C := chain hM m hm 0
  funext x
  have hmean :
      C.expect (weightedFrequency π) x = ∑ k, π k * offspringProbability m 0 x k := by
    simp only [FinChain.expect_apply, weightedFrequency, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    simp_rw [show ∀ y : State M, C.P x y * (π k * frequency (y k)) =
      π k * (C.P x y * frequency (y k)) from fun _ => by ring, ← mul_sum]
    rw [← FinChain.expect_apply]
    rw [expect_frequency]
  change C.expect (weightedFrequency π) x = _
  rw [hmean]
  simp only [offspringProbability, wfSelectedFrequency, Real.exp_zero, one_mul,
    wfSelectionNormalizer, sub_add_cancel, div_one]
  unfold migrantFrequency weightedFrequency
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [← mul_assoc]
  rw [← sum_mul, hπ]

/-- Under neutrality the stationary backward migration law weights the deme frequencies. -/
theorem neutral_fixation_migration_weighted [Nonempty D] {M : D → ℕ} (hM : ∀ j, 0 < M j)
    (m : Matrix D D ℝ) (hm : m ∈ rowStochastic ℝ D) (π : D → ℝ) (hπsum : ∑ k, π k = 1)
    (hπ : ∀ j, ∑ k, π k * m k j = π j) (hR : (chain hM m hm 0).Reaches (boundary M))
    (x : State M) :
    ((chain hM m hm 0).pathLaw x).real {ω | ∃ n, ω n = fixation M} = weightedFrequency π x := by
  let C := chain hM m hm 0
  have hspec := haploid_fixation_probability hM m hm 0 hR
  have hsol : IsFixationSolution C {fixation M} {loss M} (weightedFrequency π) := by
    refine ⟨weightedFrequency_harmonic hM m hm π hπ, ?_, ?_⟩
    · intro a ha
      obtain rfl := mem_singleton.mp ha
      have hfreq (j : D) : frequency (fixation M j) = 1 :=
        (frequency_eq_one (hM j) _).2 rfl
      simpa [weightedFrequency, hfreq] using hπsum
    · intro a ha
      obtain rfl := mem_singleton.mp ha
      simp [weightedFrequency, loss, frequency]
  simpa only [mem_singleton] using
    (hspec.1 x).trans (congrFun (hspec.2.2 _ hsol).symm x)

end Rhone.MarkovChain.MultidemeWrightFisher
