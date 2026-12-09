/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleLimit
public import Rhone.Coalescent.MohleSagitov.OrderedMoments
public import Rhone.Coalescent.ExchangeablePartition.PartitionRateFamilyCannings

/-! # The Moran sequence satisfies the ordered central factorial moment limits -/

@[expose] public section

namespace Rhone.MarkovChain.CanningsModel

open Finset Filter Topology Rhone.Coalescent Rhone.Combinatorics

noncomputable def moranSeq (N : ℕ) : CanningsModel N (Option (Fin N × Fin N)) where
  w o := match o with
    | none => if N = 0 then 1 else 0
    | some _ => if 0 < N then 1 / (N : ℝ) ^ 2 else 0
  ν o := match o with
    | none => fun _ => 1
    | some pd => moranOffspring N pd
  w_nonneg o := by
    cases o with
    | none =>
      change 0 ≤ (if N = 0 then (1 : ℝ) else 0)
      split_ifs <;> norm_num
    | some _ =>
      change 0 ≤ (if 0 < N then 1 / (N : ℝ) ^ 2 else 0)
      split_ifs <;> positivity
  sum_w := by
    rw [Fintype.sum_option]
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'
      simp only [Nat.pos_iff_ne_zero.mp h, ite_false, h, ite_true, zero_add, Finset.sum_const,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
  sum_ν o := by
    cases o with
    | none => simp
    | some pd => exact (moranModel N (Fin.pos pd.1)).sum_ν pd
  exchangeable σ f := by
    rw [Fintype.sum_option, Fintype.sum_option]
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      simp
    · have := (moranModel N h).exchangeable σ f
      simp only [moranModel] at this
      simp only [Nat.pos_iff_ne_zero.mp h, ite_false, h, ite_true, zero_mul, zero_add]
      exact this

theorem moranSeq_nu_le_two (N : ℕ) (ω : Option (Fin N × Fin N)) (k : Fin N) :
    (moranSeq N).ν ω k ≤ 2 := by
  cases ω with
  | none => simp [moranSeq]
  | some pd => exact moranOffspring_le_two N pd k

theorem moranSeq_two_le_unique (N : ℕ) (ω : Option (Fin N × Fin N)) {k k' : Fin N}
    (hk : 2 ≤ (moranSeq N).ν ω k) (hk' : 2 ≤ (moranSeq N).ν ω k') : k = k' := by
  cases ω with
  | none => simp [moranSeq] at hk
  | some pd =>
    simp only [moranSeq, moranOffspring] at hk hk'
    by_cases h1 : k = pd.1
    · by_cases h2 : k' = pd.1
      · rw [h1, h2]
      · simp [h2] at hk'; split_ifs at hk' <;> omega
    · simp [h1] at hk; split_ifs at hk <;> omega

theorem moranSeq_canonicalFactorialMoment_eq_zero (N : ℕ) {r : ℕ} (b : Fin r → ℕ)
    (hb : ∀ i, 2 ≤ b i) (hbig : (∃ i, 3 ≤ b i) ∨ 2 ≤ r) :
    (moranSeq N).canonicalFactorialMoment b = 0 := by
  unfold canonicalFactorialMoment
  split_ifs with h
  · apply sum_eq_zero
    intro ω _
    have hz : ∏ i : Fin r, (((moranSeq N).ν ω (Fin.castLE h i)).descFactorial (b i) : ℝ) = 0 := by
      by_contra hne
      have hall := Finset.prod_ne_zero_iff.mp hne
      have hle : ∀ i, b i ≤ (moranSeq N).ν ω (Fin.castLE h i) := by
        intro i
        have := hall i (mem_univ i)
        have h0 : ((moranSeq N).ν ω (Fin.castLE h i)).descFactorial (b i) ≠ 0 :=
          fun h0 => this (by exact_mod_cast h0)
        by_contra hlt
        exact h0 (Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hlt))
      rcases hbig with ⟨i, hi⟩ | h2
      · have := hle i
        have := moranSeq_nu_le_two N ω (Fin.castLE h i)
        omega
      · have h0 := hle ⟨0, by omega⟩
        have h1 := hle ⟨1, by omega⟩
        have := hb ⟨0, by omega⟩
        have := hb ⟨1, by omega⟩
        have := moranSeq_two_le_unique N ω (k := Fin.castLE h ⟨0, by omega⟩)
          (k' := Fin.castLE h ⟨1, by omega⟩) (by omega) (by omega)
        simp [Fin.ext_iff] at this
    rw [hz, mul_zero]
  · rfl

theorem moranSeq_pairCoalProb (N : ℕ) (hN : 2 ≤ N) :
    (moranSeq N).pairCoalProb = 2 / (N : ℝ) ^ 2 := by
  have h := moranModel_pairCoalProb N hN
  unfold pairCoalProb at h ⊢
  rw [Fintype.sum_option]
  simp only [moranModel] at h
  simp only [moranSeq, show N ≠ 0 by omega, ite_false, zero_mul, zero_add, show 0 < N by omega,
    ite_true]
  exact h

theorem moranSeq_canonical_pair (N : ℕ) (hN : 2 ≤ N) :
    (moranSeq N).canonicalFactorialMoment (fun _ : Fin 1 => 2) =
      (moranSeq N).pairCoalProb * ((N : ℝ) - 1) := by
  have h := pairCoalProb_eq (moranSeq N) ⟨0, by omega⟩
  have hN1 : ((N : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [h, div_mul_cancel₀ _ hN1]
  unfold canonicalFactorialMoment
  have h1 : 1 ≤ N := by omega
  simp only [h1, ↓reduceDIte]
  apply sum_congr rfl
  intro ω _
  congr 1
  simp only [Finset.univ_unique, Finset.prod_singleton, Nat.cast_descFactorial_two]
  rfl

theorem moranSeq_orderedCentralMoment_limits (r : ℕ) (b : Fin r → ℕ) (hr : 0 < r)
    (hb : ∀ i, 2 ≤ b i) :
    ∃ L : ℝ, Tendsto (fun N => (moranSeq N).canonicalFactorialMoment b /
      ((moranSeq N).pairCoalProb * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L) := by
  by_cases hbig : (∃ i, 3 ≤ b i) ∨ 2 ≤ r
  · refine ⟨0, ?_⟩
    simp only [moranSeq_canonicalFactorialMoment_eq_zero _ b hb hbig, zero_div]
    exact tendsto_const_nhds
  · rw [not_or, not_exists] at hbig
    obtain rfl : r = 1 := by omega
    have hb2 : b = fun _ => 2 := by
      funext i
      have := hb i
      have := hbig.1 i
      omega
    subst hb2
    refine ⟨1, ?_⟩
    have hlim : Tendsto (fun N : ℕ => 1 - 1 / (N : ℝ)) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
      simpa only [sub_zero] using this
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpc : (moranSeq N).pairCoalProb ≠ 0 := by
      rw [moranSeq_pairCoalProb N hN]
      positivity
    rw [moranSeq_canonical_pair N hN]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_two] at *
    field_simp
    ring

open Rhone.Coalescent.PartitionRateFamily in
theorem moranSeq_existsUnique_partitionRateFamily :
    ∃! F : Rhone.Coalescent.PartitionRateFamily, ∀ n : ℕ, Tendsto (fun N => fun π σ =>
      ((moranSeq N).ancestralMatrix (Fin n) π σ - if π = σ then 1 else 0) /
        (moranSeq N).pairCoalProb) atTop (𝓝 (F.chains n).Q) := by
  refine existsUnique_partitionRateFamily_of_orderedCentralMoments
    moranSeq (fun N => (moranSeq N).pairCoalProb) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    rw [moranSeq_pairCoalProb N hN]
    positivity
  · intro r b hr hb _
    exact moranSeq_orderedCentralMoment_limits r b hr hb

end Rhone.MarkovChain.CanningsModel
