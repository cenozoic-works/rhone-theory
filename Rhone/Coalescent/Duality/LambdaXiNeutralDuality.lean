/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Lambda.InfiniteLambdaBlockCount
public import Rhone.Coalescent.LambdaRestriction
public import Rhone.Coalescent.Xi.PaintboxRestriction
public import Rhone.Coalescent.Xi.BlockCountTreeMoments
public import Rhone.Coalescent.DiffusionBlockProcessDuality
public import Rhone.Analysis.HausdorffMoment

/-!
# Neutral and varying-size moment duality for Λ- and Ξ-Fleming–Viot processes

Neutral and varying-size duality for Λ- and Ξ-Fleming–Viot processes:
1. Exact polynomial generator intertwining for arbitrary finite `Λ` on `[0, 1]` and for Kingman +
   finite-atom `Ξ` (arbitrary event-rate normalisation), together with arbitrary-order
   iterates `L^k (x^n) = ∑_m (G^k)(n, m) x^m`.
2. Hausdorff transition-law existence, uniqueness, moment duality against `lambdaBlockChain` and
   `xiBlockChain` (for arbitrary finite `Λ` and arbitrary `[IsFiniteMeasure Ξ]`), `HasFDD`
   realization duality, and deterministic varying-size clock `R : ℝ≥0 → ℝ≥0`.

Source: berestycki2009, Thm 2.7, eq. (34), pp. 50–51; bertoin_le_gall2003, Thm 3;
schweinsberg2000, Thm 2. -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.LambdaXiNeutralDuality

open MeasureTheory ProbabilityTheory Finset Matrix Diffusion MarkovChain
open Rhone.Coalescent.ExchangeablePartition
open scoped NNReal ENNReal fwdDiff

/-! ## Section 1: Generic Hausdorff transition measures for consistent partition chains -/

private def colourBlocks {α : Type*} [Fintype α] [DecidableEq α]
    (π : Finpartition (univ : Finset α)) (A : Finset α) : Finset (Finset α) :=
  A.image π.part

private def blockColourWeight {α : Type*} [Fintype α] [DecidableEq α]
    (π : Finpartition (univ : Finset α)) (x : ℝ) (A B : Finset α) : ℝ :=
  if Disjoint (colourBlocks π A) (colourBlocks π B) then
    x ^ (colourBlocks π A).card * (1 - x) ^ (colourBlocks π B).card
  else 0

private theorem blockColourWeight_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (π : Finpartition (univ : Finset α)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (A B : Finset α) :
    0 ≤ blockColourWeight π x A B := by
  unfold blockColourWeight
  split_ifs
  · exact mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _)
  · exact le_rfl

private theorem blockColourWeight_empty_right {α : Type*} [Fintype α] [DecidableEq α]
    (π : Finpartition (univ : Finset α)) (x : ℝ) (A : Finset α) :
    blockColourWeight π x A ∅ = x ^ (colourBlocks π A).card := by
  simp [blockColourWeight, colourBlocks]

private theorem blockColourWeight_split {α : Type*} [Fintype α] [DecidableEq α]
    (π : Finpartition (univ : Finset α)) (x : ℝ) (A B : Finset α) (i : α) :
    blockColourWeight π x (insert i A) B + blockColourWeight π x A (insert i B) =
      blockColourWeight π x A B := by
  let a := colourBlocks π A
  let b := colourBlocks π B
  let s := π.part i
  simp only [blockColourWeight, colourBlocks, image_insert]
  change (if Disjoint (insert s a) b then x ^ (insert s a).card * (1 - x) ^ b.card else 0) +
    (if Disjoint a (insert s b) then x ^ a.card * (1 - x) ^ (insert s b).card else 0) =
      if Disjoint a b then x ^ a.card * (1 - x) ^ b.card else 0
  by_cases hd : Disjoint a b
  · by_cases ha : s ∈ a
    · simp [disjoint_insert_right, hd, ha, insert_eq_of_mem ha]
    · by_cases hb : s ∈ b
      · simp [disjoint_insert_left, hd, hb, insert_eq_of_mem hb]
      · simp only [disjoint_insert_left, disjoint_insert_right, hd, ha, hb, not_false_eq_true,
          and_self, ite_true, card_insert_of_notMem ha, card_insert_of_notMem hb, pow_succ]
        ring
  · simp [disjoint_insert_left, disjoint_insert_right, hd]

private theorem sum_blockColourWeight_eq_fwdDiff {α : Type*} [Fintype α] [DecidableEq α]
    (x : ℝ) (weight : Finpartition (univ : Finset α) → ℝ) (m : ℕ → ℝ)
    (h : ∀ A : Finset α, (∑ π, weight π * blockColourWeight π x A ∅) = m A.card)
    (A B : Finset α) (hAB : Disjoint A B) :
    (∑ π, weight π * blockColourWeight π x A B) =
      (-1 : ℝ) ^ B.card * (Δ_[1]^[B.card] m) A.card := by
  classical
  induction B using Finset.induction_on generalizing A with
  | empty => simpa using h A
  | @insert i B hi ih =>
    obtain ⟨hiA, hAB⟩ := disjoint_insert_right.mp hAB
    have hAB' := disjoint_insert_left.mpr ⟨hi, hAB⟩
    have hs :
        (∑ π, weight π * blockColourWeight π x (insert i A) B) +
          (∑ π, weight π * blockColourWeight π x A (insert i B)) =
            ∑ π, weight π * blockColourWeight π x A B := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun π _ => by rw [← mul_add, blockColourWeight_split]
    have hsub :
        (∑ π, weight π * blockColourWeight π x A (insert i B)) =
          (∑ π, weight π * blockColourWeight π x A B) -
            (∑ π, weight π * blockColourWeight π x (insert i A) B) := by
      linarith only [hs]
    rw [hsub, ih A hAB, ih (insert i A) hAB',
      card_insert_of_notMem hiA, card_insert_of_notMem hi, Function.iterate_succ_apply']
    simp only [fwdDiff]
    ring

private theorem card_colourBlocks_eq_card_restrictAlong {α : Type*} [Fintype α] [DecidableEq α]
    (π : Finpartition (univ : Finset α)) (A : Finset α) {k : ℕ} (e : A ≃ Fin k) :
    (colourBlocks π A).card =
      (restrictAlong (fun i => (e.symm i : α)) π).parts.card := by
  let f : Fin k → α := fun i => e.symm i
  have he : colourBlocks π A = visibleParts f π := by
    ext B
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      simpa only [f, Equiv.symm_apply_apply] using part_mem_visibleParts f π (e ⟨a, ha⟩)
    · intro h
      obtain ⟨i, rfl⟩ := exists_part_eq_of_mem_visibleParts h
      exact mem_image_of_mem π.part (e.symm i).property
  rw [he, parts_restrictAlong, card_image_of_injOn (pullBlock_injOn f π)]

/-- Moment sequence induced by a consistent family of finite partition chains. -/
def partitionFamilyMoment
    (R : ∀ n : ℕ, RateChain (Finpartition (univ : Finset (Fin n))))
    (t : ℝ≥0) (x : ℝ) (n : ℕ) : ℝ :=
  ∑ π : Finpartition (univ : Finset (Fin n)), (R n).semigroup t ⊥ π * x ^ π.parts.card

theorem partitionFamilyMoment_zero
    (R : ∀ n : ℕ, RateChain (Finpartition (univ : Finset (Fin n)))) (t : ℝ≥0) (x : ℝ) :
    partitionFamilyMoment R t x 0 = 1 := by
  unfold partitionFamilyMoment
  have hcard : ∀ π : Finpartition (univ : Finset (Fin 0)), x ^ π.parts.card = 1 := fun π => by
    have hc : π.parts.card = 0 := Nat.eq_zero_of_le_zero (by simp)
    rw [hc, pow_zero]
  simp_rw [hcard, mul_one]
  exact (R 0).semigroup_row_sum t ⊥

theorem partitionFamilyMoment_signed_fwdDiff_nonneg
    (R : ∀ n : ℕ, RateChain (Finpartition (univ : Finset (Fin n))))
    (hR : ∀ {m n : ℕ} (f : Fin m → Fin n), (R n).Lumps (restrictAlong f) (R m))
    (t : ℝ≥0) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (j n : ℕ) :
    0 ≤ (-1 : ℝ) ^ j * (Δ_[1]^[j] (partitionFamilyMoment R t x)) n := by
  classical
  let N := n + j
  let A : Finset (Fin N) := univ.map (Fin.castLEEmb (Nat.le_add_right n j))
  let B : Finset (Fin N) := univ \ A
  have ha : A.card = n := by simp [A]
  have hb : B.card = j := by
    rw [show B = univ \ A by rfl, card_sdiff_of_subset (subset_univ A),
      card_univ, Fintype.card_fin, ha]
    omega
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    intro i hi hiB
    exact (mem_sdiff.mp hiB).2 hi
  let weight (π : Finpartition (univ : Finset (Fin N))) : ℝ := (R N).semigroup t ⊥ π
  have hempty : ∀ S : Finset (Fin N),
      (∑ π, weight π * blockColourWeight π x S ∅) = partitionFamilyMoment R t x S.card := by
    intro S
    let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
    let f : Fin S.card → Fin N := fun i => e.symm i
    have hf : Function.Injective f := Subtype.val_injective.comp e.symm.injective
    have hlump := congrFun ((hR f).semigroup_mulVec_comp t
      (fun σ : Finpartition (univ : Finset (Fin S.card)) => x ^ σ.parts.card)) ⊥
    simp only [Function.comp_apply, restrictAlong_bot hf] at hlump
    change (∑ π, (R N).semigroup t ⊥ π * x ^ (restrictAlong f π).parts.card) =
      partitionFamilyMoment R t x S.card at hlump
    rw [← hlump]
    refine sum_congr rfl fun π _ => ?_
    rw [blockColourWeight_empty_right, card_colourBlocks_eq_card_restrictAlong π S e]
  have h := sum_blockColourWeight_eq_fwdDiff x weight (partitionFamilyMoment R t x) hempty A B hAB
  rw [ha, hb] at h
  rw [← h]
  exact sum_nonneg fun π _ =>
    mul_nonneg ((R N).semigroup_nonneg t.coe_nonneg ⊥ π) (blockColourWeight_nonneg π hx A B)

/-- Source: hausdorff1921, Thm III; berestycki2009, Thm 2.7, eq. (34). -/
theorem existsUnique_partitionFamilyLaw
    (R : ∀ n : ℕ, RateChain (Finpartition (univ : Finset (Fin n))))
    (hR : ∀ {m n : ℕ} (f : Fin m → Fin n), (R n).Lumps (restrictAlong f) (R m))
    (t : ℝ≥0) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ∀ n : ℕ, ∫ y, y ^ n ∂μ = partitionFamilyMoment R t x n := by
  obtain ⟨μ, hμ, hu⟩ := Rhone.Analysis.HausdorffMoment.hausdorff_moment_existsUnique
    (partitionFamilyMoment R t x) (partitionFamilyMoment_signed_fwdDiff_nonneg R hR t hx)
  let _ := hμ.1
  have hp : IsProbabilityMeasure μ := by
    apply isProbabilityMeasure_iff_real.mpr
    have h0 := hμ.2.2 0
    rw [partitionFamilyMoment_zero] at h0
    simpa [eq_comm] using h0
  refine ⟨μ, ⟨hp, hμ.2.1, fun n => (hμ.2.2 n).symm⟩, ?_⟩
  intro ν hν
  let _ := hν.1
  exact hu ν ⟨inferInstance, hν.2.1, fun n => (hν.2.2 n).symm⟩

/-! ## Section 2: Neutral and varying-N Λ-Fleming–Viot duality -/

/-- Normalized single-event action of a Λ-Fleming–Viot jump of size `y` on `x ↦ x^n`. -/
def lambdaFVNormalizedEvent (x : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Icc 2 n, (n.choose k : ℝ) * (y ^ (k - 2) * (1 - y) ^ (n - k)) *
    (x ^ (n - k + 1) - x ^ n)

/-- Source: bertoin_le_gall2003, §5.2, Thm 3, eq. (17), pp. 280–282. -/
theorem lambdaFV_jump_monomial (x y : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    x * ((1 - y) * x + y) ^ n + (1 - x) * ((1 - y) * x) ^ n - x ^ n =
      y ^ 2 * lambdaFVNormalizedEvent x n y := by
  unfold lambdaFVNormalizedEvent
  let a := (1 - y) * x
  let w (k : ℕ) : ℝ := y ^ k * (1 - y) ^ (n - k) * (n.choose k : ℝ)
  have hbin : (a + y) ^ n = ∑ k ∈ range (n + 1), w k * x ^ (n - k) := by
    rw [add_comm, add_pow]
    refine sum_congr rfl fun k _ => ?_
    simp only [a, w, mul_pow]
    ring
  have hsum : (∑ k ∈ range (n + 1), w k) = 1 := by
    unfold w
    rw [← add_pow, show y + (1 - y) = 1 by ring, one_pow]
  have hset : range (n + 1) = insert 0 (insert 1 (Icc 2 n)) := by
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  change x * (a + y) ^ n + (1 - x) * a ^ n - x ^ n = _
  rw [hbin, hset, sum_insert (by simp : 0 ∉ insert 1 (Icc 2 n)),
    sum_insert (by simp : 1 ∉ Icc 2 n)]
  rw [hset, sum_insert (by simp : 0 ∉ insert 1 (Icc 2 n)),
    sum_insert (by simp : 1 ∉ Icc 2 n)] at hsum
  have ha : w 0 * x ^ n = a ^ n := by simp [a, w, mul_pow]
  have he : n - 1 + 1 = n := by omega
  rw [Nat.sub_zero, ha]
  have htail : (∑ k ∈ Icc 2 n, x * (w k * x ^ (n - k))) =
      (∑ k ∈ Icc 2 n, y ^ 2 *
        ((n.choose k : ℝ) * (y ^ (k - 2) * (1 - y) ^ (n - k)) *
          (x ^ (n - k + 1) - x ^ n))) +
      (∑ k ∈ Icc 2 n, w k) * x ^ n := by
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hk' : 2 + (k - 2) = k := by have := (mem_Icc.mp hk).1; omega
    simp only [w, pow_succ x]
    rw [show y ^ k = y ^ 2 * y ^ (k - 2) by rw [← pow_add, hk']]
    ring
  rw [mul_add, mul_add, mul_sum, htail, ← mul_sum]
  have hsingle : x * (w 1 * x ^ (n - 1)) = w 1 * x ^ n := by
    calc
      x * (w 1 * x ^ (n - 1)) = w 1 * x ^ (n - 1 + 1) := by rw [pow_succ]; ring
      _ = w 1 * x ^ n := by rw [he]
  rw [hsingle]
  linear_combination hsum * x ^ n - ha

theorem lambdaFVNormalizedEvent_of_ne_zero (x : ℝ) {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (hy : y ≠ 0) :
    lambdaFVNormalizedEvent x n y =
      (x * ((1 - y) * x + y) ^ n + (1 - x) * ((1 - y) * x) ^ n - x ^ n) / y ^ 2 := by
  rw [lambdaFV_jump_monomial x y hn]
  exact (mul_div_cancel_left₀ _ (pow_ne_zero 2 hy)).symm

theorem lambdaFVNormalizedEvent_zero (x : ℝ) (n : ℕ) :
    lambdaFVNormalizedEvent x n 0 = wfGenerator (fun z => z ^ n) x := by
  rw [wfGenerator_pow, Rhone.Coalescent.coalRate_cast_eq_choose]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have hemp : Icc 2 n = ∅ := by
      ext k
      simp only [mem_Icc, notMem_empty, iff_false]
      omega
    rw [lambdaFVNormalizedEvent, hemp, sum_empty, Nat.choose_eq_zero_of_lt hn]
    simp
  · unfold lambdaFVNormalizedEvent
    rw [Finset.sum_eq_single 2]
    · have he : n - 2 + 1 = n - 1 := by omega
      simp only [Nat.sub_self, pow_zero, sub_zero, one_pow, mul_one, he]
    · intro k hk hk2
      have hp : 0 < k - 2 := by have := (Finset.mem_Icc.mp hk).1; omega
      simp [zero_pow hp.ne']
    · simp [hn]

/-- Generator intertwining between the neutral Λ-FV generator and `lambdaBlockChain Λ n`.
Source: berestycki2009, Thm 2.7, eq. (34); bertoin_le_gall2003, Thm 3. -/
theorem lambdaFVGenerator_pow_eq_blockChain {Λ : Measure ℝ} (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (n : ℕ) (k : Fin (n + 1)) (x : ℝ) :
    (∫ y in Set.Icc (0 : ℝ) 1, lambdaFVNormalizedEvent x k.val y ∂Λ) =
      ∑ j : Fin (n + 1), (lambdaBlockChain Λ n).Q k j * x ^ j.val := by
  rw [lambdaBlockChain_generator_eq_mergers Λ n k (fun m => x ^ m)]
  unfold lambdaFVNormalizedEvent
  rw [integral_finsetSum _ (fun m _ =>
    ((integrableOn_lambdaIntegrand hΛ (m - 2) (k.val - m)).const_mul
      (k.val.choose m : ℝ)).mul_const (x ^ (k.val - m + 1) - x ^ k.val))]
  refine sum_congr rfl fun m _ => ?_
  rw [integral_mul_const, integral_const_mul, lambdaRate]

/-- Polynomial-space action of the neutral Λ-FV generator on degree-`≤ n` polynomials. -/
def lambdaFVPolyAction (Λ : Measure ℝ) (n : ℕ) (c : Fin (n + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin (n + 1), c j * ∫ y in Set.Icc (0 : ℝ) 1, lambdaFVNormalizedEvent x j.val y ∂Λ

/-- Iterated Taylor intertwining `L^r (x^k) = ∑_j (Q^r)_{k,j} x^j` for arbitrary finite `Λ`.
Source: berestycki2009, Thm 2.7, eq. (34). -/
theorem lambdaFVGenerator_iter_pow {Λ : Measure ℝ} (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (n : ℕ) (r : ℕ) (k : Fin (n + 1)) (x : ℝ) :
    ∑ j : Fin (n + 1), ((lambdaBlockChain Λ n).Q ^ (r + 1)) k j * x ^ j.val =
      lambdaFVPolyAction Λ n (fun j => ((lambdaBlockChain Λ n).Q ^ r) k j) x := by
  unfold lambdaFVPolyAction
  simp_rw [lambdaFVGenerator_pow_eq_blockChain hΛ n _ x]
  simp only [pow_succ, Matrix.mul_apply, sum_mul, mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Exact neutral Λ-FV moment sequence from the partition chain. -/
def lambdaFVMoment (Λ : Measure ℝ) (t : ℝ≥0) (x : ℝ) (n : ℕ) : ℝ :=
  partitionFamilyMoment (fun k => lambdaPartitionChain (Fin k) Λ) t x n

theorem lambdaFVMoment_eq_blockChain (Λ : Measure ℝ) (t : ℝ≥0) (x : ℝ) (n : ℕ) :
    lambdaFVMoment Λ t x n =
      ∑ j : Fin (n + 1), (lambdaBlockChain Λ n).semigroup t (Fin.last n) j * x ^ j.val := by
  have h := congrFun ((lambdaPartitionChain_lumps Λ (α := Fin n)).semigroup_mulVec_comp t
    (fun j : Fin (Fintype.card (Fin n) + 1) => x ^ j.val)) ⊥
  simp only [Function.comp_apply, blockCount_bot, Matrix.mulVec, dotProduct, coe_blockCount] at h
  rw [lambdaFVMoment, partitionFamilyMoment, h]
  have hc : Fintype.card (Fin n) = n := Fintype.card_fin n
  revert hc
  generalize Fintype.card (Fin n) = m
  rintro rfl
  rfl

/-- Existence and uniqueness of the neutral Λ-FV transition probability law on `[0, 1]`.
Source: berestycki2009, Thm 2.7, eq. (34), pp. 50–51; bertoin_le_gall2003, Thm 3. -/
theorem existsUnique_lambdaFVTransition {Λ : Measure ℝ} (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (t : ℝ≥0) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ∀ n : ℕ, ∫ y, y ^ n ∂μ =
        ∑ j : Fin (n + 1), (lambdaBlockChain Λ n).semigroup t (Fin.last n) j * x ^ j.val := by
  obtain ⟨μ, hμ, hu⟩ := existsUnique_partitionFamilyLaw
    (fun k => lambdaPartitionChain (Fin k) Λ)
    (fun f => lambdaPartitionChain_lumps_restrictAlong hΛ f) t hx
  refine ⟨μ, ⟨hμ.1, hμ.2.1, fun n => (hμ.2.2 n).trans (lambdaFVMoment_eq_blockChain Λ t x n)⟩, ?_⟩
  intro ν hν
  exact hu ν ⟨hν.1, hν.2.1, fun n => (hν.2.2 n).trans (lambdaFVMoment_eq_blockChain Λ t x n).symm⟩

/-- Unique neutral Λ-FV transition measure on `[0, 1]` at time `t` started from `x`. -/
def lambdaFVLaw {Λ : Measure ℝ} (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (t : ℝ≥0) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : Measure ℝ :=
  (existsUnique_lambdaFVTransition hΛ t hx).exists.choose

theorem lambdaFVLaw_isProbabilityMeasure {Λ : Measure ℝ} (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (t : ℝ≥0) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (lambdaFVLaw hΛ t hx) :=
  (existsUnique_lambdaFVTransition hΛ t hx).exists.choose_spec.1

theorem lambdaFVLaw_moment_duality {Λ : Measure ℝ} (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (t : ℝ≥0) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    ∫ y, y ^ n ∂(lambdaFVLaw hΛ t hx) =
      ∑ j : Fin (n + 1), (lambdaBlockChain Λ n).semigroup t (Fin.last n) j * x ^ j.val :=
  (existsUnique_lambdaFVTransition hΛ t hx).exists.choose_spec.2.2 n

/-- Process-level neutral moment duality for Λ-Fleming–Viot.
Source: berestycki2009, Thm 2.7, eq. (34), pp. 50–51. -/
theorem lambda_neutral_moment_duality {Λ : Measure ℝ} (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℝ≥0 → Ω → Fin (n + 1)}
    (hN : (lambdaBlockChain Λ n).HasFDD (Fin.last n) μ N) (t : ℝ≥0) :
    ∫ y, y ^ n ∂(lambdaFVLaw hΛ t hx) = ∫ ω, x ^ (N t ω : ℕ) ∂μ := by
  rw [lambdaFVLaw_moment_duality hΛ t hx n,
    integral_comp_eq_of_hasFDD hN (fun j => x ^ (j : ℕ)) t]

/-- Right-derivative at `t = 0` of the Λ-FV monomial moments equals the Λ-FV generator.
Source: bertoin_le_gall2003, Thm 3, eq. (17). -/
theorem lambdaFVLaw_hasDerivWithinAt_zero {Λ : Measure ℝ} (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    HasDerivWithinAt (fun t : ℝ => ∫ y, y ^ n ∂(lambdaFVLaw hΛ t.toNNReal hx))
      (∫ y in Set.Icc (0 : ℝ) 1, lambdaFVNormalizedEvent x n y ∂Λ) (Set.Ici 0) 0 := by
  have hd : HasDerivAt
      (fun t : ℝ => ∑ j : Fin (n + 1), (lambdaBlockChain Λ n).semigroup t (Fin.last n) j *
        x ^ j.val)
      (∑ j : Fin (n + 1), ((lambdaBlockChain Λ n).semigroup 0 * (lambdaBlockChain Λ n).Q)
        (Fin.last n) j * x ^ j.val) 0 :=
    HasDerivAt.fun_sum fun j _ =>
      ((lambdaBlockChain Λ n).hasDerivAt_semigroup 0 (Fin.last n) j).mul_const (x ^ j.val)
  rw [(lambdaBlockChain Λ n).semigroup_zero, one_mul,
    ← lambdaFVGenerator_pow_eq_blockChain hΛ n (Fin.last n) x] at hd
  refine hd.hasDerivWithinAt.congr_of_mem (fun t ht => ?_) Set.self_mem_Ici
  rw [lambdaFVLaw_moment_duality hΛ t.toNNReal hx n, Real.coe_toNNReal t ht]

/-- Varying-size clock duality for Λ-Fleming–Viot.
Source: berestycki2009, Thm 2.7, eq. (34), pp. 50–51. -/
theorem lambda_varying_n_moment_duality {Λ : Measure ℝ} (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℝ≥0 → Ω → Fin (n + 1)}
    (hN : (lambdaBlockChain Λ n).HasFDD (Fin.last n) μ N)
    (R : ℝ≥0 → ℝ≥0) (t : ℝ≥0) :
    ∫ y, y ^ n ∂(lambdaFVLaw hΛ (R t) hx) = ∫ ω, x ^ (N (R t) ω : ℕ) ∂μ :=
  lambda_neutral_moment_duality hΛ hx n hN (R t)

/-! ## Section 3: Neutral and varying-N Ξ-Fleming–Viot duality -/

/-- Bernoulli probability weight `x` (true) or `1 - x` (false). -/
def bernWeight (x : ℝ) (b : Bool) : ℝ := if b then x else 1 - x

/-- Forward jump generator of a single Ξ-atom `(w, ζ)` on scalar frequency functions `f`.
Holds for arbitrary event-rate normalisation `w`. -/
def xiAtomJump (w : ℝ) {m : ℕ} (ζ : Fin m → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  w * (∑ ξ : Fin m → Bool, (∏ i : Fin m, bernWeight x (ξ i)) *
      f ((1 - ∑ i : Fin m, ζ i) * x + ∑ i : Fin m, if ξ i then ζ i else 0) - f x)

/-- Paintbox-style probability weight of a lineage assignment `lab : Fin n → Option (Fin m)`. -/
def xiLabWeight {m n : ℕ} (ζ : Fin m → ℝ) (lab : Fin n → Option (Fin m)) : ℝ :=
  ∏ k : Fin n, match lab k with
    | none => 1 - ∑ i : Fin m, ζ i
    | some i => ζ i

/-- Resulting block count of a lineage assignment `lab : Fin n → Option (Fin m)`:
singletons plus nonempty family classes. -/
def xiLabBlockCount {m n : ℕ} (lab : Fin n → Option (Fin m)) : ℕ :=
  (univ.filter (fun k : Fin n => lab k = none)).card +
    (univ.filter (fun i : Fin m => ∃ k : Fin n, lab k = some i)).card

theorem xiLabBlockCount_le {m n : ℕ} (lab : Fin n → Option (Fin m)) :
    xiLabBlockCount lab ≤ n := by
  classical
  let singletons := univ.filter (fun k : Fin n => lab k = none)
  let nonSingletons := univ.filter (fun k : Fin n => ¬lab k = none)
  let hit := univ.filter (fun i : Fin m => ∃ k : Fin n, lab k = some i)
  have hpart : singletons.card + nonSingletons.card = n := by
    rw [Finset.card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hhit0 : hit.card = 0 := by simp [hit]
    change singletons.card + hit.card ≤ n
    omega
  · have hhit : hit.card ≤ nonSingletons.card := by
      let defaultIdx : Fin m := ⟨0, hm⟩
      have himg : hit ⊆ nonSingletons.image (fun k => (lab k).getD defaultIdx) := by
        intro i hi
        obtain ⟨k, hk⟩ := (mem_filter.mp hi).2
        refine mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_univ k, by simp [hk]⟩, ?_⟩
        simp [hk]
      exact (card_le_card himg).trans card_image_le
    change singletons.card + hit.card ≤ n
    omega

theorem sum_xiLabWeight {m n : ℕ} (ζ : Fin m → ℝ) :
    ∑ lab : Fin n → Option (Fin m), xiLabWeight ζ lab = 1 := by
  let wt (o : Option (Fin m)) : ℝ := match o with
    | none => 1 - ∑ i : Fin m, ζ i
    | some i => ζ i
  change ∑ lab : Fin n → Option (Fin m), ∏ k : Fin n, wt (lab k) = 1
  rw [← Fintype.prod_sum (fun (_ : Fin n) => wt)]
  refine prod_eq_one fun _ _ => ?_
  rw [Fintype.sum_option]
  simp only [wt]
  ring

/-- Exact polynomial identity for a single Ξ-atom on monomials `x^n`, for arbitrary `w` and `ζ`.
Source: berestycki2009, Thm 2.7; schweinsberg2000, Thm 2. -/
theorem xiAtomJump_pow (w : ℝ) {m : ℕ} (ζ : Fin m → ℝ) (n : ℕ) (x : ℝ) :
    xiAtomJump w ζ (fun z => z ^ n) x =
      ∑ lab : Fin n → Option (Fin m), w * xiLabWeight ζ lab *
        (x ^ xiLabBlockCount lab - x ^ n) := by
  classical
  let s : ℝ := ∑ i : Fin m, ζ i
  let term (ξ : Fin m → Bool) (o : Option (Fin m)) : ℝ :=
    match o with
    | none => (1 - s) * x
    | some i => if ξ i then ζ i else 0
  have hpow : ∀ ξ : Fin m → Bool,
      ((1 - s) * x + ∑ i : Fin m, if ξ i then ζ i else 0) ^ n =
        ∑ lab : Fin n → Option (Fin m), ∏ k : Fin n, term ξ (lab k) := by
    intro ξ
    have hsum : ((1 - s) * x + ∑ i : Fin m, if ξ i then ζ i else 0) =
        ∑ o : Option (Fin m), term ξ o := by
      rw [Fintype.sum_option]
    rw [hsum]
    conv_lhs => rw [show n = (univ : Finset (Fin n)).card by simp, ← Finset.prod_const]
    exact Fintype.prod_sum (fun (_ : Fin n) => term ξ)
  have hswap :
      (∑ ξ : Fin m → Bool, (∏ i : Fin m, bernWeight x (ξ i)) *
        ((1 - s) * x + ∑ i : Fin m, if ξ i then ζ i else 0) ^ n) =
      ∑ lab : Fin n → Option (Fin m), xiLabWeight ζ lab * x ^ xiLabBlockCount lab := by
    simp_rw [hpow, mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun lab _ => ?_
    let S := univ.filter (fun k : Fin n => lab k = none)
    let H := univ.filter (fun i : Fin m => ∃ k : Fin n, lab k = some i)
    have hfactor : ∀ ξ : Fin m → Bool,
        (∏ k : Fin n, term ξ (lab k)) =
          xiLabWeight ζ lab * x ^ S.card *
            ∏ i : Fin m, if i ∈ H then (if ξ i then (1 : ℝ) else 0) else 1 := by
      intro ξ
      have h1 : (∏ k : Fin n, term ξ (lab k)) =
          (∏ k : Fin n, match lab k with | none => 1 - s | some i => ζ i) *
          (∏ k : Fin n, match lab k with | none => x | some i => if ξ i then (1 : ℝ) else 0) := by
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun k _ => ?_
        cases hk : lab k with
        | none => rfl
        | some i =>
          simp only [term]
          split_ifs <;> ring
      rw [h1]
      have h2 : (∏ k : Fin n, match lab k with
            | none => x | some i => if ξ i then (1 : ℝ) else 0) =
          x ^ S.card * (∏ i : Fin m, if i ∈ H then (if ξ i then (1 : ℝ) else 0) else 1) := by
        have hsplit : (∏ k : Fin n, match lab k with
              | none => x | some i => if ξ i then (1 : ℝ) else 0) =
            (∏ k ∈ S, x) *
            (∏ k ∈ univ.filter (fun k : Fin n => ¬lab k = none),
              match lab k with | none => x | some i => if ξ i then (1 : ℝ) else 0) := by
          rw [← Finset.prod_filter_mul_prod_filter_not (s := univ)
            (p := fun k : Fin n => lab k = none)]
          congr 1
          refine prod_congr rfl fun k hk => ?_
          rw [(mem_filter.mp hk).2]
        rw [hsplit, prod_const]
        congr 1
        by_cases hall : ∀ i ∈ H, ξ i = true
        · have hL : (∏ k ∈ univ.filter (fun k : Fin n => ¬lab k = none),
              match lab k with | none => x | some i => if ξ i then (1 : ℝ) else 0) = 1 := by
            refine prod_eq_one fun k hk => ?_
            cases hlk : lab k with
            | none => exact absurd hlk (mem_filter.mp hk).2
            | some i =>
              have hiH : i ∈ H := mem_filter.mpr ⟨mem_univ i, ⟨k, hlk⟩⟩
              simp [hall i hiH]
          have hR : (∏ i : Fin m, if i ∈ H then (if ξ i then (1 : ℝ) else 0) else 1) = 1 := by
            refine prod_eq_one fun i _ => ?_
            by_cases hi : i ∈ H
            · simp [hi, hall i hi]
            · simp [hi]
          rw [hL, hR]
        · push Not at hall
          obtain ⟨i₀, hi₀H, hξ₀⟩ := hall
          obtain ⟨k₀, hk₀⟩ := (mem_filter.mp hi₀H).2
          have hξf : ξ i₀ = false := Bool.eq_false_iff.mpr hξ₀
          have hL : (∏ k ∈ univ.filter (fun k : Fin n => ¬lab k = none),
              match lab k with | none => x | some i => if ξ i then (1 : ℝ) else 0) = 0 := by
            refine prod_eq_zero (mem_filter.mpr ⟨mem_univ k₀, by simp [hk₀]⟩) ?_
            simp [hk₀, hξf]
          have hR : (∏ i : Fin m, if i ∈ H then (if ξ i then (1 : ℝ) else 0) else 1) = 0 := by
            refine prod_eq_zero (mem_univ i₀) ?_
            simp [hi₀H, hξf]
          rw [hL, hR]
      rw [h2]
      unfold xiLabWeight
      ring
    simp_rw [hfactor]
    let g (i : Fin m) (b : Bool) : ℝ :=
      bernWeight x b * (if i ∈ H then (if b then (1 : ℝ) else 0) else 1)
    have hpull : (∑ ξ : Fin m → Bool, (∏ i : Fin m, bernWeight x (ξ i)) *
        (xiLabWeight ζ lab * x ^ S.card *
          ∏ i : Fin m, if i ∈ H then (if ξ i then (1 : ℝ) else 0) else 1)) =
        xiLabWeight ζ lab * x ^ S.card * ∑ ξ : Fin m → Bool, ∏ i : Fin m, g i (ξ i) := by
      rw [mul_sum]
      refine sum_congr rfl fun ξ _ => ?_
      simp only [g, prod_mul_distrib]
      ring
    rw [hpull, ← Fintype.prod_sum g]
    have hH : (∏ i : Fin m, ∑ b : Bool, g i b) = x ^ H.card := by
      have hterm : ∀ i : Fin m, (∑ b : Bool, g i b) = if i ∈ H then x else 1 := by
        intro i
        rw [Fintype.sum_bool]
        by_cases hi : i ∈ H
        · simp [g, hi, bernWeight]
        · simp only [g, hi, ite_false, mul_one, bernWeight, ite_true, Bool.false_eq_true]
          ring
      simp_rw [hterm, prod_ite, prod_const_one, prod_const, mul_one,
        Finset.filter_mem_eq_inter, univ_inter]
    rw [hH, xiLabBlockCount, pow_add]
    ring
  unfold xiAtomJump
  change w * ((∑ ξ : Fin m → Bool, (∏ i : Fin m, bernWeight x (ξ i)) *
      ((1 - s) * x + ∑ i : Fin m, if ξ i then ζ i else 0) ^ n) - x ^ n) = _
  rw [hswap]
  have h1 : x ^ n = (∑ lab : Fin n → Option (Fin m), xiLabWeight ζ lab) * x ^ n := by
    rw [sum_xiLabWeight, one_mul]
  conv_lhs => rw [h1, sum_mul, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun lab _ => by ring

/-- Exact neutral Ξ-FV moment sequence for an arbitrary finite measure `Ξ` on `RankedMass`. -/
def xiFVMoment (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (t : ℝ≥0) (x : ℝ) (n : ℕ) : ℝ :=
  partitionFamilyMoment (fun k => xiPartitionChain (α := Fin k) Ξ) t x n

theorem xiFVMoment_eq_blockChain (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (t : ℝ≥0) (x : ℝ) (n : ℕ) :
    xiFVMoment Ξ t x n =
      ∑ j : Fin (n + 1), (xiBlockChain Ξ n).semigroup t (Fin.last n) j * x ^ j.val := by
  have h := congrFun ((xiPartitionChain_lumps_xiBlockChain (Ξ := Ξ) n).semigroup_mulVec_comp t
    (fun j : Fin (n + 1) => x ^ j.val)) ⊥
  have hbot : xiBlockCount (⊥ : Finpartition (univ : Finset (Fin n))) = Fin.last n := by
    apply Fin.ext
    simp [xiBlockCount, Finpartition.parts_bot, Finset.card_map]
  simp only [Function.comp_apply, hbot] at h
  exact h

/-- Existence and uniqueness of the neutral Ξ-FV transition probability law on `[0, 1]` for any
finite measure `Ξ` on `RankedMass`.
Source: berestycki2009, Thm 2.7, eq. (34); schweinsberg2000, Thm 2. -/
theorem existsUnique_xiFVTransition (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (t : ℝ≥0) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ∀ n : ℕ, ∫ y, y ^ n ∂μ =
        ∑ j : Fin (n + 1), (xiBlockChain Ξ n).semigroup t (Fin.last n) j * x ^ j.val := by
  obtain ⟨μ, hμ, hu⟩ := existsUnique_partitionFamilyLaw
    (fun k => xiPartitionChain (α := Fin k) Ξ)
    (fun f => xiPartitionChain_lumps_restrictAlong Ξ f) t hx
  refine ⟨μ, ⟨hμ.1, hμ.2.1, fun n => (hμ.2.2 n).trans (xiFVMoment_eq_blockChain Ξ t x n)⟩, ?_⟩
  intro ν hν
  exact hu ν ⟨hν.1, hν.2.1, fun n => (hν.2.2 n).trans (xiFVMoment_eq_blockChain Ξ t x n).symm⟩

/-- Unique neutral Ξ-FV transition measure on `[0, 1]` at time `t` started from `x`. -/
def xiFVLaw (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (t : ℝ≥0) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : Measure ℝ :=
  (existsUnique_xiFVTransition Ξ t hx).exists.choose

theorem xiFVLaw_isProbabilityMeasure (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (t : ℝ≥0) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (xiFVLaw Ξ t hx) :=
  (existsUnique_xiFVTransition Ξ t hx).exists.choose_spec.1

theorem xiFVLaw_moment_duality (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (t : ℝ≥0) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    ∫ y, y ^ n ∂(xiFVLaw Ξ t hx) =
      ∑ j : Fin (n + 1), (xiBlockChain Ξ n).semigroup t (Fin.last n) j * x ^ j.val :=
  (existsUnique_xiFVTransition Ξ t hx).exists.choose_spec.2.2 n

/-- Process-level neutral moment duality for Ξ-Fleming–Viot.
Source: berestycki2009, Thm 2.7, eq. (34), pp. 50–51; schweinsberg2000, Thm 2. -/
theorem xi_neutral_moment_duality (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℝ≥0 → Ω → Fin (n + 1)}
    (hN : (xiBlockChain Ξ n).HasFDD (Fin.last n) μ N) (t : ℝ≥0) :
    ∫ y, y ^ n ∂(xiFVLaw Ξ t hx) = ∫ ω, x ^ (N t ω : ℕ) ∂μ := by
  rw [xiFVLaw_moment_duality Ξ t hx n,
    integral_comp_eq_of_hasFDD hN (fun j => x ^ (j : ℕ)) t]

/-- Varying-size clock duality for Ξ-Fleming–Viot.
Source: berestycki2009, Thm 2.7, eq. (34), pp. 50–51. -/
theorem xi_varying_n_moment_duality (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℝ≥0 → Ω → Fin (n + 1)}
    (hN : (xiBlockChain Ξ n).HasFDD (Fin.last n) μ N)
    (R : ℝ≥0 → ℝ≥0) (t : ℝ≥0) :
    ∫ y, y ^ n ∂(xiFVLaw Ξ (R t) hx) = ∫ ω, x ^ (N (R t) ω : ℕ) ∂μ :=
  xi_neutral_moment_duality Ξ hx n hN (R t)

end Rhone.Coalescent.LambdaXiNeutralDuality

end
