/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.EvolutionaryCounterfactuals

/-! # Fitness landscapes, Walsh-Hadamard epistasis, sign epistasis, and neutral networks -/

@[expose] public section

open Finset
open scoped BigOperators

namespace Rhone.Statistics.FitnessLandscapes

open Rhone.Statistics.ObservationChannel
open Rhone.Statistics.DependenceBudget
open Rhone.Statistics.EvolutionaryCounterfactuals

abbrev Genotype (L : ℕ) := Fin L → Bool

abbrev FitnessLandscape (L : ℕ) := Genotype L → ℝ

def zeroGenotype (L : ℕ) : Genotype L := fun _ => false

def oneGenotype (L : ℕ) : Genotype L := fun _ => true

def singleLocus {L : ℕ} (i : Fin L) : Genotype L := fun j => decide (j = i)

def flipLocus {L : ℕ} (x : Genotype L) (i : Fin L) : Genotype L :=
  fun j => if j = i then !x i else x j

def hammingWeight {L : ℕ} (x : Genotype L) : ℕ :=
  (Finset.univ.filter (fun i : Fin L => x i = true)).card

def hammingDist {L : ℕ} (x y : Genotype L) : ℕ :=
  (Finset.univ.filter (fun i : Fin L => x i ≠ y i)).card

def isMutationalNeighbor {L : ℕ} (x y : Genotype L) : Prop :=
  ∃ i : Fin L, y = flipLocus x i

def IsAdditiveLandscape {L : ℕ} (f : FitnessLandscape L) : Prop :=
  ∃ (c : ℝ) (s : Fin L → ℝ), ∀ x : Genotype L,
    f x = c + ∑ i : Fin L, if x i then s i else 0

def IsLocalPeak {L : ℕ} (f : FitnessLandscape L) (x : Genotype L) : Prop :=
  ∀ i : Fin L, f (flipLocus x i) < f x

def g00 : Genotype 2 := fun _ => false

def g10 : Genotype 2 := fun i => decide (i = 0)

def g01 : Genotype 2 := fun i => decide (i = 1)

def g11 : Genotype 2 := fun _ => true

section WalshHadamard

noncomputable def walshChar {L : ℕ} (S x : Genotype L) : ℝ :=
  (-1 : ℝ) ^ (Finset.univ.filter (fun i : Fin L => S i && x i)).card

theorem walshChar_eq_prod {L : ℕ} (S x : Genotype L) :
    walshChar S x = ∏ i : Fin L, if S i && x i then (-1 : ℝ) else 1 := by
  simp [walshChar, Finset.prod_ite]

theorem walshChar_comm {L : ℕ} (S x : Genotype L) :
    walshChar S x = walshChar x S := by
  simp only [walshChar, Bool.and_comm]

theorem walshChar_zero_left {L : ℕ} (x : Genotype L) :
    walshChar (zeroGenotype L) x = 1 := by
  simp [walshChar, zeroGenotype]

theorem walshChar_singleLocus {L : ℕ} (i : Fin L) (x : Genotype L) :
    walshChar (singleLocus i) x = if x i then -1 else 1 := by
  rw [walshChar_eq_prod]
  rw [Finset.prod_eq_single i]
  · simp [singleLocus]
  · intro j _ hji
    simp [singleLocus, hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem walshChar_mul {L : ℕ} (S T x : Genotype L) :
    walshChar S x * walshChar T x = walshChar (fun i => xor (S i) (T i)) x := by
  rw [walshChar_eq_prod, walshChar_eq_prod, walshChar_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases S i <;> cases T i <;> cases x i <;> norm_num

theorem walshChar_sq {L : ℕ} (S x : Genotype L) :
    (walshChar S x) ^ 2 = 1 := by
  rw [sq, walshChar_mul]
  have h : (fun i => xor (S i) (S i)) = zeroGenotype L := by
    funext i
    simp [zeroGenotype]
  rw [h, walshChar_zero_left]

theorem flipLocus_involutive {L : ℕ} (i : Fin L) (x : Genotype L) :
    flipLocus (flipLocus x i) i = x := by
  funext j
  by_cases h : j = i
  · subst h
    simp [flipLocus]
  · simp [flipLocus, h]

theorem walshChar_flipLocus_of_true {L : ℕ} {S : Genotype L} {i : Fin L}
    (hSi : S i = true) (x : Genotype L) :
    walshChar S (flipLocus x i) = -walshChar S x := by
  rw [walshChar_eq_prod, walshChar_eq_prod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest :
      (∏ j ∈ Finset.univ.erase i, if S j && flipLocus x i j then (-1 : ℝ) else 1) =
        ∏ j ∈ Finset.univ.erase i, if S j && x j then (-1 : ℝ) else 1 := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp [flipLocus, hji]
  rw [hrest]
  have hi : (if S i && flipLocus x i i then (-1 : ℝ) else 1) =
      -(if S i && x i then (-1 : ℝ) else 1) := by
    simp only [hSi, flipLocus, ↓reduceIte, Bool.true_and]
    cases x i <;> norm_num
  rw [hi, neg_mul]

theorem sum_walshChar {L : ℕ} (S : Genotype L) :
    ∑ x : Genotype L, walshChar S x = if S = zeroGenotype L then (2 : ℝ) ^ L else 0 := by
  by_cases hS : S = zeroGenotype L
  · subst hS
    simp only [↓reduceIte, walshChar_zero_left, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    simp [Genotype]
  · simp only [hS, ↓reduceIte]
    have hex : ∃ i : Fin L, S i = true := by
      by_contra hall
      apply hS
      funext i
      cases hSi : S i
      · rfl
      · exact (hall ⟨i, hSi⟩).elim
    rcases hex with ⟨i, hSi⟩
    have hsum : ∑ x : Genotype L, walshChar S (flipLocus x i) =
        ∑ x : Genotype L, walshChar S x := by
      refine Fintype.sum_bijective (fun x => flipLocus x i) ?_ _ _ (fun _ => rfl)
      exact Function.Involutive.bijective (flipLocus_involutive i)
    have hneg : ∑ x : Genotype L, walshChar S (flipLocus x i) =
        -(∑ x : Genotype L, walshChar S x) := by
      simp_rw [walshChar_flipLocus_of_true hSi, Finset.sum_neg_distrib]
    linarith

theorem walsh_orthogonality {L : ℕ} (S T : Genotype L) :
    ∑ x : Genotype L, walshChar S x * walshChar T x = if S = T then (2 : ℝ) ^ L else 0 := by
  simp_rw [walshChar_mul]
  rw [sum_walshChar]
  have hiff : (fun i => xor (S i) (T i)) = zeroGenotype L ↔ S = T := by
    constructor
    · intro h
      funext i
      have hi := congrFun h i
      simp only [zeroGenotype] at hi
      cases hSi : S i <;> cases hTi : T i <;> simp_all
    · intro h
      subst h
      funext i
      simp [zeroGenotype]
  simp only [hiff]

noncomputable def walshCoeff {L : ℕ} (f : FitnessLandscape L) (S : Genotype L) : ℝ :=
  (1 / (2 : ℝ) ^ L) * ∑ x : Genotype L, f x * walshChar S x

theorem walsh_inversion {L : ℕ} (f : FitnessLandscape L) (x : Genotype L) :
    f x = ∑ S : Genotype L, walshCoeff f S * walshChar S x := by
  have h2 : (2 : ℝ) ^ L ≠ 0 := pow_ne_zero L two_ne_zero
  calc
    f x = (1 / (2 : ℝ) ^ L) * (f x * (2 : ℝ) ^ L) := by
      field_simp [h2]
    _ = (1 / (2 : ℝ) ^ L) * ∑ y : Genotype L, f y * (if y = x then (2 : ℝ) ^ L else 0) := by
      congr 1
      simp
    _ = (1 / (2 : ℝ) ^ L) *
          ∑ y : Genotype L, f y * ∑ S : Genotype L, walshChar S y * walshChar S x := by
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      have hcomm : (∑ S : Genotype L, walshChar S y * walshChar S x) =
          ∑ S : Genotype L, walshChar y S * walshChar x S := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [walshChar_comm S y, walshChar_comm S x]
      rw [hcomm, walsh_orthogonality]
    _ = (1 / (2 : ℝ) ^ L) *
          ∑ y : Genotype L, ∑ S : Genotype L, f y * walshChar S y * walshChar S x := by
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by ring
    _ = (1 / (2 : ℝ) ^ L) *
          ∑ S : Genotype L, ∑ y : Genotype L, f y * walshChar S y * walshChar S x := by
      rw [Finset.sum_comm]
    _ = ∑ S : Genotype L, walshCoeff f S * walshChar S x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      unfold walshCoeff
      rw [← Finset.sum_mul]
      ring

theorem walsh_plancherel {L : ℕ} (f g : FitnessLandscape L) :
    (1 / (2 : ℝ) ^ L) * ∑ x : Genotype L, f x * g x =
      ∑ S : Genotype L, walshCoeff f S * walshCoeff g S := by
  calc
    (1 / (2 : ℝ) ^ L) * ∑ x : Genotype L, f x * g x
      = (1 / (2 : ℝ) ^ L) *
          ∑ x : Genotype L, (∑ S : Genotype L, walshCoeff f S * walshChar S x) * g x := by
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← walsh_inversion f x]
    _ = (1 / (2 : ℝ) ^ L) *
          ∑ x : Genotype L, ∑ S : Genotype L, walshCoeff f S * (g x * walshChar S x) := by
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun S _ => by ring
    _ = (1 / (2 : ℝ) ^ L) *
          ∑ S : Genotype L, ∑ x : Genotype L, walshCoeff f S * (g x * walshChar S x) := by
        rw [Finset.sum_comm]
    _ = ∑ S : Genotype L, walshCoeff f S * walshCoeff g S := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        unfold walshCoeff
        rw [← Finset.mul_sum]
        ring

theorem walsh_parseval {L : ℕ} (f : FitnessLandscape L) :
    (1 / (2 : ℝ) ^ L) * ∑ x : Genotype L, (f x) ^ 2 =
      ∑ S : Genotype L, (walshCoeff f S) ^ 2 := by
  simpa only [sq] using walsh_plancherel f f

theorem walshCoeff_unique {L : ℕ} (f : FitnessLandscape L) (c : Genotype L → ℝ)
    (hf : ∀ x : Genotype L, f x = ∑ S : Genotype L, c S * walshChar S x) :
    ∀ S : Genotype L, walshCoeff f S = c S := by
  intro S
  have h2 : (2 : ℝ) ^ L ≠ 0 := pow_ne_zero L two_ne_zero
  unfold walshCoeff
  calc
    (1 / (2 : ℝ) ^ L) * ∑ x : Genotype L, f x * walshChar S x
      = (1 / (2 : ℝ) ^ L) *
          ∑ x : Genotype L, (∑ T : Genotype L, c T * walshChar T x) * walshChar S x := by
        congr 1
        refine Finset.sum_congr rfl fun x _ => by rw [hf x]
    _ = (1 / (2 : ℝ) ^ L) *
          ∑ x : Genotype L, ∑ T : Genotype L, c T * (walshChar T x * walshChar S x) := by
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun T _ => by ring
    _ = (1 / (2 : ℝ) ^ L) *
          ∑ T : Genotype L, c T * ∑ x : Genotype L, walshChar T x * walshChar S x := by
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun T _ => by rw [Finset.mul_sum]
    _ = (1 / (2 : ℝ) ^ L) * (c S * (2 : ℝ) ^ L) := by
        congr 1
        simp [walsh_orthogonality]
    _ = c S := by
        field_simp [h2]

noncomputable def uniformHypercubeLaw (L : ℕ) : Law (Genotype L) where
  mass := fun _ => 1 / (2 : ℝ) ^ L
  nonneg := fun _ => by positivity
  total := by
    have h2 : (2 : ℝ) ^ L ≠ 0 := pow_ne_zero L two_ne_zero
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [Genotype, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [h2]

theorem walshCoeff_zero_eq_lawMean {L : ℕ} (f : FitnessLandscape L) :
    walshCoeff f (zeroGenotype L) = lawMean (uniformHypercubeLaw L) f := by
  unfold walshCoeff lawMean uniformHypercubeLaw
  simp only [walshChar_zero_left, mul_one, Finset.mul_sum]

theorem lawMean_walshChar_eq_zero {L : ℕ} {S : Genotype L} (hS : S ≠ zeroGenotype L) :
    lawMean (uniformHypercubeLaw L) (walshChar S) = 0 := by
  unfold lawMean uniformHypercubeLaw
  rw [← Finset.mul_sum, sum_walshChar]
  simp only [hS, ↓reduceIte, mul_zero]

theorem lawCov_walshChar_eq_walshCoeff {L : ℕ} (f : FitnessLandscape L) {S : Genotype L}
    (hS : S ≠ zeroGenotype L) :
    lawCov (uniformHypercubeLaw L) f (walshChar S) = walshCoeff f S := by
  unfold lawCov
  rw [lawMean_walshChar_eq_zero hS]
  have h1 :
      (∑ x : Genotype L,
        (uniformHypercubeLaw L).mass x * (f x - lawMean (uniformHypercubeLaw L) f) *
          (walshChar S x - 0)) =
        (∑ x : Genotype L, (uniformHypercubeLaw L).mass x * (f x * walshChar S x)) -
          lawMean (uniformHypercubeLaw L) f *
            (∑ x : Genotype L, (uniformHypercubeLaw L).mass x * walshChar S x) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [h1]
  have h2 : (∑ x : Genotype L, (uniformHypercubeLaw L).mass x * walshChar S x) = 0 :=
    lawMean_walshChar_eq_zero hS
  rw [h2, mul_zero, sub_zero]
  unfold walshCoeff uniformHypercubeLaw
  rw [Finset.mul_sum]

theorem lawVar_eq_mean_sq_sub_sq_mean {Ω : Type*} [Fintype Ω] (P : Law Ω) (X : Ω → ℝ) :
    lawVar P X = lawMean P (fun ω => (X ω) ^ 2) - (lawMean P X) ^ 2 := by
  unfold lawVar lawCov
  have hexp : ∀ c : ℝ,
      (∑ ω : Ω, P.mass ω * (X ω - c) * (X ω - c)) =
        (∑ ω : Ω, P.mass ω * (X ω) ^ 2) - 2 * c * (∑ ω : Ω, P.mass ω * X ω) +
          c ^ 2 * (∑ ω : Ω, P.mass ω) := by
    intro c
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => by ring
  rw [hexp (lawMean P X), P.total]
  unfold lawMean
  ring

theorem lawVar_eq_sum_walshCoeff_sq {L : ℕ} (f : FitnessLandscape L) :
    lawVar (uniformHypercubeLaw L) f =
      ∑ S ∈ Finset.univ.filter (fun S : Genotype L => S ≠ zeroGenotype L),
        (walshCoeff f S) ^ 2 := by
  rw [lawVar_eq_mean_sq_sub_sq_mean, ← walshCoeff_zero_eq_lawMean f]
  have hmean_sq :
      lawMean (uniformHypercubeLaw L) (fun x => (f x) ^ 2) =
        ∑ S : Genotype L, (walshCoeff f S) ^ 2 := by
    unfold lawMean uniformHypercubeLaw
    rw [← Finset.mul_sum, walsh_parseval]
  rw [hmean_sq]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun S : Genotype L => S = zeroGenotype L) (fun S => (walshCoeff f S) ^ 2)
  have hzero :
      (∑ S ∈ Finset.univ.filter (fun S : Genotype L => S = zeroGenotype L),
        (walshCoeff f S) ^ 2) = (walshCoeff f (zeroGenotype L)) ^ 2 := by
    rw [Finset.sum_filter]
    simp
  rw [← hsplit, hzero]
  ring

noncomputable def walshOrderEnergy {L : ℕ} (f : FitnessLandscape L) (k : ℕ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Genotype L => hammingWeight S = k), (walshCoeff f S) ^ 2

noncomputable def additiveEnergy {L : ℕ} (f : FitnessLandscape L) : ℝ :=
  walshOrderEnergy f 1

noncomputable def epistaticEnergy {L : ℕ} (f : FitnessLandscape L) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Genotype L => 2 ≤ hammingWeight S), (walshCoeff f S) ^ 2

theorem additiveEnergy_nonneg {L : ℕ} (f : FitnessLandscape L) :
    0 ≤ additiveEnergy f := by
  unfold additiveEnergy walshOrderEnergy
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem epistaticEnergy_nonneg {L : ℕ} (f : FitnessLandscape L) :
    0 ≤ epistaticEnergy f := by
  unfold epistaticEnergy
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem hammingWeight_eq_zero_iff {L : ℕ} (S : Genotype L) :
    hammingWeight S = 0 ↔ S = zeroGenotype L := by
  unfold hammingWeight zeroGenotype
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext i
    have hi := h (Finset.mem_univ i)
    cases hSi : S i
    · rfl
    · exact (hi hSi).elim
  · intro h i _
    rw [h]
    simp

theorem hammingWeight_singleLocus {L : ℕ} (i : Fin L) :
    hammingWeight (singleLocus i) = 1 := by
  unfold hammingWeight singleLocus
  have h : Finset.univ.filter (fun j : Fin L => decide (j = i) = true) = {i} := by
    ext j
    simp
  rw [h, Finset.card_singleton]

theorem hammingWeight_eq_one_iff {L : ℕ} (S : Genotype L) :
    hammingWeight S = 1 ↔ ∃ i : Fin L, S = singleLocus i := by
  constructor
  · intro h
    unfold hammingWeight at h
    rcases Finset.card_eq_one.mp h with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    funext j
    have hmem : j ∈ Finset.univ.filter (fun k : Fin L => S k = true) ↔ j = i := by
      rw [hi, Finset.mem_singleton]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    unfold singleLocus
    by_cases hji : j = i
    · rw [hmem.mpr hji]
      simp [hji]
    · simp only [hji, decide_false]
      cases hSj : S j
      · rfl
      · exact (hji (hmem.mp hSj)).elim
  · rintro ⟨i, rfl⟩
    exact hammingWeight_singleLocus i

theorem singleLocus_injective {L : ℕ} : Function.Injective (@singleLocus L) := by
  intro i j hij
  have h := congrFun hij i
  simp only [singleLocus, decide_true] at h
  exact decide_eq_true_eq.mp h.symm

theorem lawVar_eq_additive_add_epistatic {L : ℕ} (f : FitnessLandscape L) :
    lawVar (uniformHypercubeLaw L) f = additiveEnergy f + epistaticEnergy f := by
  rw [lawVar_eq_sum_walshCoeff_sq]
  unfold additiveEnergy walshOrderEnergy epistaticEnergy
  have hunion :
      Finset.univ.filter (fun S : Genotype L => S ≠ zeroGenotype L) =
        Finset.univ.filter (fun S : Genotype L => hammingWeight S = 1) ∪
          Finset.univ.filter (fun S : Genotype L => 2 ≤ hammingWeight S) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rw [ne_eq, ← hammingWeight_eq_zero_iff S]
    omega
  have hdisj :
      Disjoint
        (Finset.univ.filter (fun S : Genotype L => hammingWeight S = 1))
        (Finset.univ.filter (fun S : Genotype L => 2 ≤ hammingWeight S)) := by
    rw [Finset.disjoint_filter]
    intro S _ h1 h2
    omega
  rw [hunion, Finset.sum_union hdisj]

theorem isAdditiveLandscape_iff_walsh_higher_zero {L : ℕ} (f : FitnessLandscape L) :
    IsAdditiveLandscape f ↔ ∀ S : Genotype L, 2 ≤ hammingWeight S → walshCoeff f S = 0 := by
  constructor
  · rintro ⟨c, s, hf⟩ S hS
    have hS0 : S ≠ zeroGenotype L := by
      intro h0
      have := (hammingWeight_eq_zero_iff S).mpr h0
      omega
    have hS1 : ∀ i : Fin L, singleLocus i ≠ S := by
      intro i hi
      have := hi ▸ hammingWeight_singleLocus i
      omega
    unfold walshCoeff
    have hfx : ∀ x : Genotype L,
        f x = (c + ∑ i : Fin L, s i / 2) +
          ∑ i : Fin L, (-(s i / 2)) * walshChar (singleLocus i) x := by
      intro x
      rw [hf x, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [walshChar_singleLocus]
      cases x i <;> simp
    have hsum : ∑ x : Genotype L, f x * walshChar S x = 0 := by
      calc
        ∑ x : Genotype L, f x * walshChar S x
          = ∑ x : Genotype L,
              ((c + ∑ i : Fin L, s i / 2) * walshChar S x +
                ∑ i : Fin L, (-(s i / 2)) * (walshChar (singleLocus i) x * walshChar S x)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [hfx x, add_mul, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = (c + ∑ i : Fin L, s i / 2) * (∑ x : Genotype L, walshChar S x) +
              ∑ i : Fin L, (-(s i / 2)) *
                (∑ x : Genotype L, walshChar (singleLocus i) x * walshChar S x) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
        _ = 0 := by
            rw [sum_walshChar]
            simp only [hS0, ↓reduceIte, mul_zero, zero_add]
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [walsh_orthogonality]
            simp only [hS1 i, ↓reduceIte, mul_zero]
    rw [hsum, mul_zero]
  · intro hzero
    refine ⟨walshCoeff f (zeroGenotype L) + ∑ i : Fin L, walshCoeff f (singleLocus i),
      fun i => -2 * walshCoeff f (singleLocus i), fun x => ?_⟩
    rw [walsh_inversion f x]
    have hpart :
        (Finset.univ : Finset (Genotype L)) =
          Finset.univ.filter (fun S : Genotype L => hammingWeight S = 0) ∪
            (Finset.univ.filter (fun S : Genotype L => hammingWeight S = 1) ∪
              Finset.univ.filter (fun S : Genotype L => 2 ≤ hammingWeight S)) := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      omega
    have hd0 :
        Disjoint
          (Finset.univ.filter (fun S : Genotype L => hammingWeight S = 0))
          (Finset.univ.filter (fun S : Genotype L => hammingWeight S = 1) ∪
            Finset.univ.filter (fun S : Genotype L => 2 ≤ hammingWeight S)) := by
      rw [Finset.disjoint_left]
      intro S h0 h12
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at h0 h12
      omega
    have hd12 :
        Disjoint
          (Finset.univ.filter (fun S : Genotype L => hammingWeight S = 1))
          (Finset.univ.filter (fun S : Genotype L => 2 ≤ hammingWeight S)) := by
      rw [Finset.disjoint_filter]
      intro S _ h1 h2
      omega
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hd0, Finset.sum_union hd12]
    have hs0 :
        Finset.univ.filter (fun S : Genotype L => hammingWeight S = 0) = {zeroGenotype L} := by
      ext S
      simp [hammingWeight_eq_zero_iff]
    have hs1 :
        Finset.univ.filter (fun S : Genotype L => hammingWeight S = 1) =
          Finset.univ.image (@singleLocus L) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        hammingWeight_eq_one_iff]
      constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, hi.symm⟩
    have hs2 :
        (∑ S ∈ Finset.univ.filter (fun S : Genotype L => 2 ≤ hammingWeight S),
          walshCoeff f S * walshChar S x) = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rw [hzero S hS, zero_mul]
    rw [hs0, hs1, hs2, add_zero, Finset.sum_singleton, walshChar_zero_left, mul_one]
    rw [Finset.sum_image (fun a _ b _ hab => singleLocus_injective hab)]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [walshChar_singleLocus]
    cases x i
    · simp
    · simp
      ring

theorem epistaticEnergy_eq_zero_iff_additive {L : ℕ} (f : FitnessLandscape L) :
    epistaticEnergy f = 0 ↔ IsAdditiveLandscape f := by
  rw [isAdditiveLandscape_iff_walsh_higher_zero]
  unfold epistaticEnergy
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, sq_eq_zero_iff]

noncomputable def roughnessToSlope {L : ℕ} (f : FitnessLandscape L) : ℝ :=
  Real.sqrt (epistaticEnergy f) / Real.sqrt (additiveEnergy f)

theorem roughnessToSlope_nonneg {L : ℕ} (f : FitnessLandscape L) :
    0 ≤ roughnessToSlope f := by
  unfold roughnessToSlope
  exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem roughnessToSlope_eq_zero_iff_additive {L : ℕ} (f : FitnessLandscape L)
    (hadd : 0 < additiveEnergy f) :
    roughnessToSlope f = 0 ↔ IsAdditiveLandscape f := by
  unfold roughnessToSlope
  have hden : Real.sqrt (additiveEnergy f) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hadd)
  rw [div_eq_zero_iff, or_iff_left hden, Real.sqrt_eq_zero (epistaticEnergy_nonneg f)]
  exact epistaticEnergy_eq_zero_iff_additive f

theorem univ_genotype2_eq :
    (Finset.univ : Finset (Genotype 2)) = {g00, g10, g01, g11} := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  cases hx0 : x 0 <;> cases hx1 : x 1
  · left
    funext i
    fin_cases i <;> simp [g00, hx0, hx1]
  · right; right; left
    funext i
    fin_cases i <;> simp [g01, hx0, hx1]
  · right; left
    funext i
    fin_cases i <;> simp [g10, hx0, hx1]
  · right; right; right
    funext i
    fin_cases i <;> simp [g11, hx0, hx1]

theorem sum_genotype2 (h : Genotype 2 → ℝ) :
    ∑ x : Genotype 2, h x = h g00 + h g10 + h g01 + h g11 := by
  rw [univ_genotype2_eq]
  have h01 : g00 ≠ g10 := by decide
  have h02 : g00 ≠ g01 := by decide
  have h03 : g00 ≠ g11 := by decide
  have h12 : g10 ≠ g01 := by decide
  have h13 : g10 ≠ g11 := by decide
  have h23 : g01 ≠ g11 := by decide
  simp [h01, h02, h03, h12, h13, h23]
  ring

theorem twoLocus_walshCoeff_interaction (f : FitnessLandscape 2) :
    walshCoeff f g11 = (f g00 - f g10 - f g01 + f g11) / 4 := by
  unfold walshCoeff
  rw [sum_genotype2]
  have hc00 : walshChar g11 g00 = 1 := by
    rw [walshChar_eq_prod, Fin.prod_univ_two]
    norm_num [g11, g00]
  have hc10 : walshChar g11 g10 = -1 := by
    rw [walshChar_eq_prod, Fin.prod_univ_two]
    norm_num [g11, g10]
  have hc01 : walshChar g11 g01 = -1 := by
    rw [walshChar_eq_prod, Fin.prod_univ_two]
    norm_num [g11, g01]
  have hc11 : walshChar g11 g11 = 1 := by
    rw [walshChar_eq_prod, Fin.prod_univ_two]
    norm_num [g11]
  rw [hc00, hc10, hc01, hc11]
  ring

theorem twoLocus_epistaticEnergy_eq (f : FitnessLandscape 2) :
    epistaticEnergy f = (walshCoeff f g11) ^ 2 := by
  unfold epistaticEnergy
  have hfilt :
      Finset.univ.filter (fun S : Genotype 2 => 2 ≤ hammingWeight S) = {g11} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have hcard :
        hammingWeight S = (if S 0 = true then 1 else 0) + (if S 1 = true then 1 else 0) := by
      unfold hammingWeight
      rw [Finset.card_filter, Fin.sum_univ_two]
    rw [hcard]
    cases h0 : S 0 <;> cases h1 : S 1
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      constructor
      · omega
      · intro h
        have := congrFun h 0
        simp [g11, h0] at this
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      constructor
      · omega
      · intro h
        have := congrFun h 0
        simp [g11, h0] at this
    · simp only [↓reduceIte, Bool.false_eq_true, add_zero]
      constructor
      · omega
      · intro h
        have := congrFun h 1
        simp [g11, h1] at this
    · simp only [↓reduceIte, Nat.reduceAdd, le_refl, true_iff]
      funext i
      fin_cases i <;> simp [g11, h0, h1]
  rw [hfilt, Finset.sum_singleton]

def walshCharRat {L : ℕ} (S x : Genotype L) : ℚ :=
  (-1 : ℚ) ^ (Finset.univ.filter (fun i : Fin L => S i && x i)).card

def walshCoeffRat (f : Genotype 2 → ℚ) (S : Genotype 2) : ℚ :=
  (1 / 4 : ℚ) *
    (f g00 * walshCharRat S g00 + f g10 * walshCharRat S g10 +
      f g01 * walshCharRat S g01 + f g11 * walshCharRat S g11)

def twoLocusWitnessRat : Genotype 2 → ℚ :=
  fun x =>
    match x 0, x 1 with
    | false, false => 1
    | true, false => 0
    | false, true => 0
    | true, true => 2

theorem witness_twoLocus_walsh_parseval_rat :
    walshCoeffRat twoLocusWitnessRat g11 = 3 / 4 ∧
    walshCoeffRat twoLocusWitnessRat g00 * walshCharRat g00 g00 +
      walshCoeffRat twoLocusWitnessRat g10 * walshCharRat g10 g00 +
      walshCoeffRat twoLocusWitnessRat g01 * walshCharRat g01 g00 +
      walshCoeffRat twoLocusWitnessRat g11 * walshCharRat g11 g00 =
        twoLocusWitnessRat g00 ∧
    walshCoeffRat twoLocusWitnessRat g00 * walshCharRat g00 g10 +
      walshCoeffRat twoLocusWitnessRat g10 * walshCharRat g10 g10 +
      walshCoeffRat twoLocusWitnessRat g01 * walshCharRat g01 g10 +
      walshCoeffRat twoLocusWitnessRat g11 * walshCharRat g11 g10 =
        twoLocusWitnessRat g10 ∧
    walshCoeffRat twoLocusWitnessRat g00 * walshCharRat g00 g01 +
      walshCoeffRat twoLocusWitnessRat g10 * walshCharRat g10 g01 +
      walshCoeffRat twoLocusWitnessRat g01 * walshCharRat g01 g01 +
      walshCoeffRat twoLocusWitnessRat g11 * walshCharRat g11 g01 =
        twoLocusWitnessRat g01 ∧
    walshCoeffRat twoLocusWitnessRat g00 * walshCharRat g00 g11 +
      walshCoeffRat twoLocusWitnessRat g10 * walshCharRat g10 g11 +
      walshCoeffRat twoLocusWitnessRat g01 * walshCharRat g01 g11 +
      walshCoeffRat twoLocusWitnessRat g11 * walshCharRat g11 g11 =
        twoLocusWitnessRat g11 ∧
    (1 / 4 : ℚ) *
      ((twoLocusWitnessRat g00) ^ 2 + (twoLocusWitnessRat g10) ^ 2 +
        (twoLocusWitnessRat g01) ^ 2 + (twoLocusWitnessRat g11) ^ 2) =
      (walshCoeffRat twoLocusWitnessRat g00) ^ 2 +
        (walshCoeffRat twoLocusWitnessRat g10) ^ 2 +
        (walshCoeffRat twoLocusWitnessRat g01) ^ 2 +
        (walshCoeffRat twoLocusWitnessRat g11) ^ 2 := by
  decide +kernel

end WalshHadamard

section BasicFlipLemmas

theorem flipLocus_self {L : ℕ} (x : Genotype L) (i : Fin L) :
    flipLocus (flipLocus x i) i = x := by
  funext j
  simp only [flipLocus]
  split_ifs with h <;> simp [h]

theorem flipLocus_ne {L : ℕ} (x : Genotype L) (i : Fin L) :
    flipLocus x i ≠ x := by
  intro h
  have hi := congrFun h i
  simp [flipLocus] at hi

theorem flipLocus_comm {L : ℕ} (x : Genotype L) (i j : Fin L) :
    flipLocus (flipLocus x i) j = flipLocus (flipLocus x j) i := by
  funext k
  simp only [flipLocus]
  by_cases hkj : k = j <;> by_cases hki : k = i
  · subst hkj
    have hij : i = k := hki.symm
    subst hij
    simp
  · have hji : j ≠ i := fun h => hki (hkj.trans h)
    simp [hkj, hji]
  · have hij : i ≠ j := fun h => hkj (hki.trans h)
    simp [hki, hij]
  · simp [hkj, hki]

theorem isMutationalNeighbor_symm {L : ℕ} {x y : Genotype L}
    (h : isMutationalNeighbor x y) : isMutationalNeighbor y x := by
  rcases h with ⟨i, rfl⟩
  exact ⟨i, (flipLocus_self x i).symm⟩

theorem no_adjacent_local_peaks {L : ℕ} {f : FitnessLandscape L} {x y : Genotype L}
    (hxy : isMutationalNeighbor x y) (hx : IsLocalPeak f x) : ¬ IsLocalPeak f y := by
  rcases hxy with ⟨i, rfl⟩
  intro hy
  have h1 := hx i
  have h2 := hy i
  rw [flipLocus_self] at h2
  linarith

theorem twoLocus_exhaust (x : Genotype 2) :
    x = g00 ∨ x = g10 ∨ x = g01 ∨ x = g11 := by
  cases h0 : x 0 <;> cases h1 : x 1
  · left
    funext i
    fin_cases i <;> simp [g00, h0, h1]
  · right; right; left
    funext i
    fin_cases i <;> simp [g01, h0, h1]
  · right; left
    funext i
    fin_cases i <;> simp [g10, h0, h1]
  · right; right; right
    funext i
    fin_cases i <;> simp [g11, h0, h1]

@[simp] theorem flipLocus_g00_0 : flipLocus g00 0 = g10 := by
  funext i; fin_cases i <;> rfl

@[simp] theorem flipLocus_g00_1 : flipLocus g00 1 = g01 := by
  funext i; fin_cases i <;> rfl

@[simp] theorem flipLocus_g10_0 : flipLocus g10 0 = g00 := by
  funext i; fin_cases i <;> rfl

@[simp] theorem flipLocus_g10_1 : flipLocus g10 1 = g11 := by
  funext i; fin_cases i <;> rfl

@[simp] theorem flipLocus_g01_0 : flipLocus g01 0 = g11 := by
  funext i; fin_cases i <;> rfl

@[simp] theorem flipLocus_g01_1 : flipLocus g01 1 = g00 := by
  funext i; fin_cases i <;> rfl

@[simp] theorem flipLocus_g11_0 : flipLocus g11 0 = g01 := by
  funext i; fin_cases i <;> rfl

@[simp] theorem flipLocus_g11_1 : flipLocus g11 1 = g10 := by
  funext i; fin_cases i <;> rfl

end BasicFlipLemmas

section PathsAndSignEpistasis

def IsMutationalPath {L n : ℕ} (p : Fin (n + 1) → Genotype L) : Prop :=
  ∀ k : Fin n, isMutationalNeighbor (p k.castSucc) (p k.succ)

def IsDirectPath {L : ℕ} (p : Fin (L + 1) → Genotype L) : Prop :=
  p 0 = zeroGenotype L ∧
  p (Fin.last L) = oneGenotype L ∧
  ∀ k : Fin L, ∃ i : Fin L,
    p k.castSucc i = false ∧ p k.succ = flipLocus (p k.castSucc) i

def IsAccessiblePath {L n : ℕ} (f : FitnessLandscape L)
    (p : Fin (n + 1) → Genotype L) : Prop :=
  IsMutationalPath p ∧ ∀ k : Fin n, f (p k.castSucc) < f (p k.succ)

def HasSignEpistasisAt {L : ℕ} (f : FitnessLandscape L) (x : Genotype L)
    (i j : Fin L) : Prop :=
  i ≠ j ∧
  (f (flipLocus x i) - f x) *
    (f (flipLocus (flipLocus x j) i) - f (flipLocus x j)) < 0

def HasSignEpistasis {L : ℕ} (f : FitnessLandscape L) : Prop :=
  ∃ x i j, HasSignEpistasisAt f x i j

def HasReciprocalSignEpistasisAt {L : ℕ} (f : FitnessLandscape L) (x : Genotype L)
    (i j : Fin L) : Prop :=
  HasSignEpistasisAt f x i j ∧ HasSignEpistasisAt f x j i

def HasReciprocalSignEpistasis {L : ℕ} (f : FitnessLandscape L) : Prop :=
  ∃ x i j, HasReciprocalSignEpistasisAt f x i j

end PathsAndSignEpistasis

section AdditiveUnimodality

theorem additive_flip_diff {L : ℕ} {f : FitnessLandscape L} {c : ℝ} {s : Fin L → ℝ}
    (hf : ∀ x : Genotype L, f x = c + ∑ k : Fin L, if x k then s k else 0)
    (x : Genotype L) (i : Fin L) :
    f (flipLocus x i) - f x = if x i then -s i else s i := by
  rw [hf (flipLocus x i), hf x, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp only [flipLocus, ↓reduceIte]
    cases hx : x i <;> simp
  · intro k _ hki
    simp [flipLocus, hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem additive_no_sign_epistasis {L : ℕ} {f : FitnessLandscape L}
    (hadd : IsAdditiveLandscape f) : ¬ HasSignEpistasis f := by
  rcases hadd with ⟨c, s, hf⟩
  rintro ⟨x, i, j, hij, hneg⟩
  rw [additive_flip_diff hf x i, additive_flip_diff hf (flipLocus x j) i] at hneg
  have hfl : flipLocus x j i = x i := by simp [flipLocus, hij]
  rw [hfl] at hneg
  exact absurd hneg (not_lt.mpr (mul_self_nonneg _))

theorem additive_landscape_unique_peak_all_paths_accessible {L : ℕ}
    {f : FitnessLandscape L}
    (h : ∃ (c : ℝ) (s : Fin L → ℝ), (∀ i : Fin L, 0 < s i) ∧
      ∀ x : Genotype L, f x = c + ∑ i : Fin L, if x i then s i else 0) :
    (∀ x : Genotype L, IsLocalPeak f x ↔ x = oneGenotype L) ∧
    (∀ p : Fin (L + 1) → Genotype L, IsDirectPath p → IsAccessiblePath f p) := by
  rcases h with ⟨c, s, hs, hf⟩
  refine ⟨fun x => ?_, fun p hp => ?_⟩
  · constructor
    · intro hx
      funext i
      have hlt := hx i
      have hdiff := additive_flip_diff hf x i
      cases hxi : x i
      · rw [hxi] at hdiff
        simp only [Bool.false_eq_true, ↓reduceIte] at hdiff
        have hsi := hs i
        linarith
      · rfl
    · rintro rfl i
      have hdiff := additive_flip_diff hf (oneGenotype L) i
      simp only [oneGenotype, ↓reduceIte] at hdiff
      have hsi := hs i
      linarith
  · rcases hp with ⟨_, _, hstep⟩
    refine ⟨fun k => ?_, fun k => ?_⟩
    · rcases hstep k with ⟨i, _, hflip⟩
      exact ⟨i, hflip⟩
    · rcases hstep k with ⟨i, hfalse, hflip⟩
      rw [hflip]
      have hdiff := additive_flip_diff hf (p k.castSucc) i
      rw [hfalse] at hdiff
      simp only [Bool.false_eq_true, ↓reduceIte] at hdiff
      have hsi := hs i
      linarith

theorem additive_unique_peak_of_nonzero {L : ℕ} {f : FitnessLandscape L}
    (h : ∃ (c : ℝ) (s : Fin L → ℝ), (∀ i : Fin L, s i ≠ 0) ∧
      ∀ x : Genotype L, f x = c + ∑ i : Fin L, if x i then s i else 0) :
    ∃! x : Genotype L, IsLocalPeak f x := by
  classical
  rcases h with ⟨c, s, hs, hf⟩
  refine ⟨fun i => decide (0 < s i), ?_, ?_⟩
  · intro i
    have hdiff := additive_flip_diff hf (fun j => decide (0 < s j)) i
    by_cases hpos : 0 < s i
    · simp only [hpos, decide_true, ↓reduceIte] at hdiff
      linarith
    · have hneg : s i < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hs i)
      simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte] at hdiff
      linarith
  · intro y hy
    funext i
    have hlt := hy i
    have hdiff := additive_flip_diff hf y i
    cases hyi : y i
    · rw [hyi] at hdiff
      simp only [Bool.false_eq_true, ↓reduceIte] at hdiff
      have hnotpos : ¬ 0 < s i := by linarith
      simp [hnotpos]
    · rw [hyi] at hdiff
      simp only [↓reduceIte] at hdiff
      have hpos : 0 < s i := by linarith
      simp [hpos]

end AdditiveUnimodality

section TwoLocusWeinreichWatsonChao

def twoLocusSignEpistasis0 (f : FitnessLandscape 2) : Prop :=
  (f g10 - f g00) * (f g11 - f g01) < 0

def twoLocusSignEpistasis1 (f : FitnessLandscape 2) : Prop :=
  (f g01 - f g00) * (f g11 - f g10) < 0

def HasSignEpistasisTwoLocus (f : FitnessLandscape 2) : Prop :=
  twoLocusSignEpistasis0 f ∨ twoLocusSignEpistasis1 f

def HasReciprocalSignEpistasisTwoLocus (f : FitnessLandscape 2) : Prop :=
  twoLocusSignEpistasis0 f ∧ twoLocusSignEpistasis1 f

theorem hasSignEpistasisAt_01_iff (f : FitnessLandscape 2) (x : Genotype 2) :
    HasSignEpistasisAt f x 0 1 ↔ twoLocusSignEpistasis0 f := by
  have hne : (0 : Fin 2) ≠ 1 := by decide
  rcases twoLocus_exhaust x with rfl | rfl | rfl | rfl
  · simp only [HasSignEpistasisAt, twoLocusSignEpistasis0, flipLocus_g00_0,
      flipLocus_g00_1, flipLocus_g01_0]
    exact and_iff_right hne
  · simp only [HasSignEpistasisAt, twoLocusSignEpistasis0, flipLocus_g10_0,
      flipLocus_g10_1, flipLocus_g11_0]
    have heq : (f g00 - f g10) * (f g01 - f g11) =
        (f g10 - f g00) * (f g11 - f g01) := by ring
    rw [heq]
    exact and_iff_right hne
  · simp only [HasSignEpistasisAt, twoLocusSignEpistasis0, flipLocus_g01_0,
      flipLocus_g01_1, flipLocus_g00_0]
    have heq : (f g11 - f g01) * (f g10 - f g00) =
        (f g10 - f g00) * (f g11 - f g01) := by ring
    rw [heq]
    exact and_iff_right hne
  · simp only [HasSignEpistasisAt, twoLocusSignEpistasis0, flipLocus_g11_0,
      flipLocus_g11_1, flipLocus_g10_0]
    have heq : (f g01 - f g11) * (f g00 - f g10) =
        (f g10 - f g00) * (f g11 - f g01) := by ring
    rw [heq]
    exact and_iff_right hne

theorem hasSignEpistasisAt_10_iff (f : FitnessLandscape 2) (x : Genotype 2) :
    HasSignEpistasisAt f x 1 0 ↔ twoLocusSignEpistasis1 f := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  rcases twoLocus_exhaust x with rfl | rfl | rfl | rfl
  · simp only [HasSignEpistasisAt, twoLocusSignEpistasis1, flipLocus_g00_1,
      flipLocus_g00_0, flipLocus_g10_1]
    exact and_iff_right hne
  · simp only [HasSignEpistasisAt, twoLocusSignEpistasis1, flipLocus_g10_1,
      flipLocus_g10_0, flipLocus_g00_1]
    have heq : (f g11 - f g10) * (f g01 - f g00) =
        (f g01 - f g00) * (f g11 - f g10) := by ring
    rw [heq]
    exact and_iff_right hne
  · simp only [HasSignEpistasisAt, twoLocusSignEpistasis1, flipLocus_g01_1,
      flipLocus_g01_0, flipLocus_g11_1]
    have heq : (f g00 - f g01) * (f g10 - f g11) =
        (f g01 - f g00) * (f g11 - f g10) := by ring
    rw [heq]
    exact and_iff_right hne
  · simp only [HasSignEpistasisAt, twoLocusSignEpistasis1, flipLocus_g11_1,
      flipLocus_g11_0, flipLocus_g01_1]
    have heq : (f g10 - f g11) * (f g00 - f g01) =
        (f g01 - f g00) * (f g11 - f g10) := by ring
    rw [heq]
    exact and_iff_right hne

theorem hasSignEpistasisTwoLocus_iff_general (f : FitnessLandscape 2) :
    HasSignEpistasisTwoLocus f ↔ HasSignEpistasis f := by
  constructor
  · rintro (h0 | h1)
    · exact ⟨g00, 0, 1, (hasSignEpistasisAt_01_iff f g00).mpr h0⟩
    · exact ⟨g00, 1, 0, (hasSignEpistasisAt_10_iff f g00).mpr h1⟩
  · rintro ⟨x, i, j, hij, hneg⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Or.inl ((hasSignEpistasisAt_01_iff f x).mp ⟨hij, hneg⟩)
    · exact Or.inr ((hasSignEpistasisAt_10_iff f x).mp ⟨hij, hneg⟩)
    · exact absurd rfl hij

theorem hasReciprocalSignEpistasisTwoLocus_iff_general (f : FitnessLandscape 2) :
    HasReciprocalSignEpistasisTwoLocus f ↔ HasReciprocalSignEpistasis f := by
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨g00, 0, 1, (hasSignEpistasisAt_01_iff f g00).mpr h0,
      (hasSignEpistasisAt_10_iff f g00).mpr h1⟩
  · rintro ⟨x, i, j, h1, h2⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl h1.1
    · exact ⟨(hasSignEpistasisAt_01_iff f x).mp h1,
        (hasSignEpistasisAt_10_iff f x).mp h2⟩
    · exact ⟨(hasSignEpistasisAt_01_iff f x).mp h2,
        (hasSignEpistasisAt_10_iff f x).mp h1⟩
    · exact absurd rfl h1.1

theorem isLocalPeak_g00_iff (f : FitnessLandscape 2) :
    IsLocalPeak f g00 ↔ f g10 < f g00 ∧ f g01 < f g00 := by
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1⟩
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · simpa using h0
    · simpa using h1

theorem isLocalPeak_g10_iff (f : FitnessLandscape 2) :
    IsLocalPeak f g10 ↔ f g00 < f g10 ∧ f g11 < f g10 := by
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1⟩
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · simpa using h0
    · simpa using h1

theorem isLocalPeak_g01_iff (f : FitnessLandscape 2) :
    IsLocalPeak f g01 ↔ f g11 < f g01 ∧ f g00 < f g01 := by
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1⟩
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · simpa using h0
    · simpa using h1

theorem isLocalPeak_g11_iff (f : FitnessLandscape 2) :
    IsLocalPeak f g11 ↔ f g01 < f g11 ∧ f g10 < f g11 := by
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1⟩
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · simpa using h0
    · simpa using h1

theorem twoLocus_two_peaks_iff_reciprocalSignEpistasis (f : FitnessLandscape 2) :
    (∃ x y : Genotype 2, x ≠ y ∧ IsLocalPeak f x ∧ IsLocalPeak f y) ↔
      HasReciprocalSignEpistasisTwoLocus f := by
  constructor
  · rintro ⟨x, y, hxy, hx, hy⟩
    rcases twoLocus_exhaust x with rfl | rfl | rfl | rfl <;>
      rcases twoLocus_exhaust y with rfl | rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact absurd hy (no_adjacent_local_peaks ⟨0, flipLocus_g00_0.symm⟩ hx)
    · exact absurd hy (no_adjacent_local_peaks ⟨1, flipLocus_g00_1.symm⟩ hx)
    · rw [isLocalPeak_g00_iff] at hx
      rw [isLocalPeak_g11_iff] at hy
      exact ⟨by unfold twoLocusSignEpistasis0; nlinarith,
        by unfold twoLocusSignEpistasis1; nlinarith⟩
    · exact absurd hy (no_adjacent_local_peaks ⟨0, flipLocus_g10_0.symm⟩ hx)
    · exact absurd rfl hxy
    · rw [isLocalPeak_g10_iff] at hx
      rw [isLocalPeak_g01_iff] at hy
      exact ⟨by unfold twoLocusSignEpistasis0; nlinarith,
        by unfold twoLocusSignEpistasis1; nlinarith⟩
    · exact absurd hy (no_adjacent_local_peaks ⟨1, flipLocus_g10_1.symm⟩ hx)
    · exact absurd hy (no_adjacent_local_peaks ⟨1, flipLocus_g01_1.symm⟩ hx)
    · rw [isLocalPeak_g01_iff] at hx
      rw [isLocalPeak_g10_iff] at hy
      exact ⟨by unfold twoLocusSignEpistasis0; nlinarith,
        by unfold twoLocusSignEpistasis1; nlinarith⟩
    · exact absurd rfl hxy
    · exact absurd hy (no_adjacent_local_peaks ⟨0, flipLocus_g01_0.symm⟩ hx)
    · rw [isLocalPeak_g11_iff] at hx
      rw [isLocalPeak_g00_iff] at hy
      exact ⟨by unfold twoLocusSignEpistasis0; nlinarith,
        by unfold twoLocusSignEpistasis1; nlinarith⟩
    · exact absurd hy (no_adjacent_local_peaks ⟨1, flipLocus_g11_1.symm⟩ hx)
    · exact absurd hy (no_adjacent_local_peaks ⟨0, flipLocus_g11_0.symm⟩ hx)
    · exact absurd rfl hxy
  · rintro ⟨h0, h1⟩
    rw [twoLocusSignEpistasis0, mul_neg_iff] at h0
    rw [twoLocusSignEpistasis1, mul_neg_iff] at h1
    rcases h0 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h1 with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · refine ⟨g10, g01, ?_, ?_, ?_⟩
      · intro h
        have h0' := congrFun h 0
        simp [g10, g01] at h0'
      · exact (isLocalPeak_g10_iff f).mpr ⟨by linarith, by linarith⟩
      · exact (isLocalPeak_g01_iff f).mpr ⟨by linarith, by linarith⟩
    · linarith
    · linarith
    · refine ⟨g00, g11, ?_, ?_, ?_⟩
      · intro h
        have h0' := congrFun h 0
        simp [g00, g11] at h0'
      · exact (isLocalPeak_g00_iff f).mpr ⟨by linarith, by linarith⟩
      · exact (isLocalPeak_g11_iff f).mpr ⟨by linarith, by linarith⟩

def directPath01 : Fin 3 → Genotype 2
  | 0 => g00
  | 1 => g10
  | 2 => g11

def directPath10 : Fin 3 → Genotype 2
  | 0 => g00
  | 1 => g01
  | 2 => g11

theorem directPath01_isDirectPath : IsDirectPath directPath01 := by
  refine ⟨rfl, rfl, fun k => ?_⟩
  fin_cases k
  · exact ⟨0, rfl, flipLocus_g00_0.symm⟩
  · exact ⟨1, rfl, flipLocus_g10_1.symm⟩

theorem directPath10_isDirectPath : IsDirectPath directPath10 := by
  refine ⟨rfl, rfl, fun k => ?_⟩
  fin_cases k
  · exact ⟨1, rfl, flipLocus_g00_1.symm⟩
  · exact ⟨0, rfl, flipLocus_g01_0.symm⟩

theorem twoLocus_directPath_exhaust (p : Fin 3 → Genotype 2) (hp : IsDirectPath p) :
    p = directPath01 ∨ p = directPath10 := by
  rcases hp with ⟨hp0, hp2, hstep⟩
  rcases hstep 0 with ⟨i, _, hflip⟩
  have h0 : p 0 = g00 := hp0
  have h2 : p 2 = g11 := hp2
  fin_cases i
  · left
    funext k
    fin_cases k
    · exact h0
    · simpa [directPath01, h0] using hflip
    · exact h2
  · right
    funext k
    fin_cases k
    · exact h0
    · simpa [directPath10, h0] using hflip
    · exact h2

theorem directPath01_accessible_iff (f : FitnessLandscape 2) :
    IsAccessiblePath f directPath01 ↔ f g00 < f g10 ∧ f g10 < f g11 := by
  constructor
  · rintro ⟨_, hinc⟩
    exact ⟨hinc 0, hinc 1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun k => ?_, fun k => ?_⟩
    · rcases directPath01_isDirectPath.2.2 k with ⟨i, _, hflip⟩
      exact ⟨i, hflip⟩
    · fin_cases k
      · exact h1
      · exact h2

theorem directPath10_accessible_iff (f : FitnessLandscape 2) :
    IsAccessiblePath f directPath10 ↔ f g00 < f g01 ∧ f g01 < f g11 := by
  constructor
  · rintro ⟨_, hinc⟩
    exact ⟨hinc 0, hinc 1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun k => ?_, fun k => ?_⟩
    · rcases directPath10_isDirectPath.2.2 k with ⟨i, _, hflip⟩
      exact ⟨i, hflip⟩
    · fin_cases k
      · exact h1
      · exact h2

theorem not_accessible_directPath01_iff_sign0 (f : FitnessLandscape 2)
    (h10 : f g10 < f g11) (h01 : f g01 < f g11) (hne10 : f g10 ≠ f g00) :
    ¬ IsAccessiblePath f directPath01 ↔ twoLocusSignEpistasis0 f := by
  rw [directPath01_accessible_iff, twoLocusSignEpistasis0]
  constructor
  · intro hnot
    have hle : f g10 ≤ f g00 := by
      by_contra hgt
      exact hnot ⟨lt_of_not_ge hgt, h10⟩
    have hlt : f g10 < f g00 := lt_of_le_of_ne hle hne10
    nlinarith
  · intro hneg ⟨hgt, _⟩
    nlinarith

theorem not_accessible_directPath10_iff_sign1 (f : FitnessLandscape 2)
    (h10 : f g10 < f g11) (h01 : f g01 < f g11) (hne01 : f g01 ≠ f g00) :
    ¬ IsAccessiblePath f directPath10 ↔ twoLocusSignEpistasis1 f := by
  rw [directPath10_accessible_iff, twoLocusSignEpistasis1]
  constructor
  · intro hnot
    have hle : f g01 ≤ f g00 := by
      by_contra hgt
      exact hnot ⟨lt_of_not_ge hgt, h01⟩
    have hlt : f g01 < f g00 := lt_of_le_of_ne hle hne01
    nlinarith
  · intro hneg ⟨hgt, _⟩
    nlinarith

theorem twoLocus_blocked_path_iff_signEpistasis (f : FitnessLandscape 2)
    (h10 : f g10 < f g11) (h01 : f g01 < f g11)
    (hne10 : f g10 ≠ f g00) (hne01 : f g01 ≠ f g00) :
    (¬ IsAccessiblePath f directPath01 ∨ ¬ IsAccessiblePath f directPath10) ↔
      HasSignEpistasisTwoLocus f := by
  rw [not_accessible_directPath01_iff_sign0 f h10 h01 hne10,
    not_accessible_directPath10_iff_sign1 f h10 h01 hne01]
  rfl

theorem twoLocus_all_paths_blocked_iff_reciprocalSignEpistasis (f : FitnessLandscape 2)
    (h10 : f g10 < f g11) (h01 : f g01 < f g11)
    (hne10 : f g10 ≠ f g00) (hne01 : f g01 ≠ f g00) :
    (¬ IsAccessiblePath f directPath01 ∧ ¬ IsAccessiblePath f directPath10) ↔
      HasReciprocalSignEpistasisTwoLocus f := by
  rw [not_accessible_directPath01_iff_sign0 f h10 h01 hne10,
    not_accessible_directPath10_iff_sign1 f h10 h01 hne01]
  rfl

theorem isAdditiveLandscape_twoLocus_epistasis_zero (f : FitnessLandscape 2)
    (hadd : IsAdditiveLandscape f) :
    f g00 - f g10 - f g01 + f g11 = 0 := by
  rcases hadd with ⟨c, s, hf⟩
  have h00 := hf g00
  have h10 := hf g10
  have h01 := hf g01
  have h11 := hf g11
  simp [Fin.sum_univ_two, g00, g10, g01, g11] at h00 h10 h01 h11
  linarith

theorem twoLocus_signEpistasis_implies_nonzero_epistasis (f : FitnessLandscape 2)
    (h : HasSignEpistasisTwoLocus f) :
    f g00 - f g10 - f g01 + f g11 ≠ 0 := by
  intro hzero
  rcases h with h0 | h1
  · unfold twoLocusSignEpistasis0 at h0
    have heq : f g11 - f g01 = f g10 - f g00 := by linarith
    rw [heq] at h0
    exact absurd h0 (not_lt.mpr (mul_self_nonneg _))
  · unfold twoLocusSignEpistasis1 at h1
    have heq : f g11 - f g10 = f g01 - f g00 := by linarith
    rw [heq] at h1
    exact absurd h1 (not_lt.mpr (mul_self_nonneg _))

end TwoLocusWeinreichWatsonChao

section ConcreteWitnesses

def rseTrapRat (x : Genotype 2) : ℚ :=
  match x 0, x 1 with
  | false, false => 1
  | true, false => 1 / 2
  | false, true => 3 / 5
  | true, true => 2

theorem witness_rse_double_peak_trap_rat :
    (∀ i : Fin 2, rseTrapRat (flipLocus g00 i) < rseTrapRat g00) ∧
    (∀ i : Fin 2, rseTrapRat (flipLocus g11 i) < rseTrapRat g11) ∧
    (rseTrapRat g10 - rseTrapRat g00) * (rseTrapRat g11 - rseTrapRat g01) < 0 ∧
    (rseTrapRat g01 - rseTrapRat g00) * (rseTrapRat g11 - rseTrapRat g10) < 0 ∧
    ¬ (∀ k : Fin 2,
      rseTrapRat (directPath01 k.castSucc) < rseTrapRat (directPath01 k.succ)) ∧
    ¬ (∀ k : Fin 2,
      rseTrapRat (directPath10 k.castSucc) < rseTrapRat (directPath10 k.succ)) := by
  decide +kernel

def rseTrapLandscape : FitnessLandscape 2 := fun x => (rseTrapRat x : ℝ)

theorem rseTrap_two_peaks_all_direct_blocked :
    IsLocalPeak rseTrapLandscape g00 ∧
    IsLocalPeak rseTrapLandscape g11 ∧
    HasReciprocalSignEpistasisTwoLocus rseTrapLandscape ∧
    ∀ p : Fin 3 → Genotype 2, IsDirectPath p → ¬ IsAccessiblePath rseTrapLandscape p := by
  rcases witness_rse_double_peak_trap_rat with ⟨hpk0, hpk1, hrse0, hrse1, hblk0, hblk1⟩
  refine ⟨fun i => ?_, fun i => ?_, ⟨?_, ?_⟩, fun p hp hacc => ?_⟩
  · exact Rat.cast_lt.mpr (hpk0 i)
  · exact Rat.cast_lt.mpr (hpk1 i)
  · unfold twoLocusSignEpistasis0 rseTrapLandscape
    exact_mod_cast hrse0
  · unfold twoLocusSignEpistasis1 rseTrapLandscape
    exact_mod_cast hrse1
  · rcases twoLocus_directPath_exhaust p hp with rfl | rfl
    · exact hblk0 (fun k => Rat.cast_lt.mp (hacc.2 k))
    · exact hblk1 (fun k => Rat.cast_lt.mp (hacc.2 k))

def magEpiRat (x : Genotype 2) : ℚ :=
  match x 0, x 1 with
  | false, false => 1
  | true, false => 6 / 5
  | false, true => 13 / 10
  | true, true => 3

theorem witness_magnitude_epistasis_accessible_rat :
    magEpiRat g00 - magEpiRat g10 - magEpiRat g01 + magEpiRat g11 = 3 / 2 ∧
    ¬ ((magEpiRat g10 - magEpiRat g00) * (magEpiRat g11 - magEpiRat g01) < 0) ∧
    ¬ ((magEpiRat g01 - magEpiRat g00) * (magEpiRat g11 - magEpiRat g10) < 0) ∧
    (∀ k : Fin 2,
      magEpiRat (directPath01 k.castSucc) < magEpiRat (directPath01 k.succ)) ∧
    (∀ k : Fin 2,
      magEpiRat (directPath10 k.castSucc) < magEpiRat (directPath10 k.succ)) := by
  decide +kernel

def magEpiLandscape : FitnessLandscape 2 := fun x => (magEpiRat x : ℝ)

theorem magEpi_nonadditive_no_sign_epistasis_all_accessible :
    ¬ IsAdditiveLandscape magEpiLandscape ∧
    ¬ HasSignEpistasisTwoLocus magEpiLandscape ∧
    ∀ p : Fin 3 → Genotype 2, IsDirectPath p → IsAccessiblePath magEpiLandscape p := by
  rcases witness_magnitude_epistasis_accessible_rat with
    ⟨hepi, hns0, hns1, hacc0, hacc1⟩
  refine ⟨?_, ?_, fun p hp => ?_⟩
  · intro hadd
    have hzero := isAdditiveLandscape_twoLocus_epistasis_zero magEpiLandscape hadd
    have hval : magEpiLandscape g00 - magEpiLandscape g10 -
        magEpiLandscape g01 + magEpiLandscape g11 = (3 / 2 : ℝ) := by
      have hcast := congrArg (fun q : ℚ => (q : ℝ)) hepi
      unfold magEpiLandscape
      push_cast at hcast
      exact hcast
    linarith
  · rintro (h0 | h1)
    · unfold twoLocusSignEpistasis0 magEpiLandscape at h0
      exact hns0 (by exact_mod_cast h0)
    · unfold twoLocusSignEpistasis1 magEpiLandscape at h1
      exact hns1 (by exact_mod_cast h1)
  · rcases twoLocus_directPath_exhaust p hp with rfl | rfl
    · refine ⟨fun k => ?_, fun k => Rat.cast_lt.mpr (hacc0 k)⟩
      rcases directPath01_isDirectPath.2.2 k with ⟨i, _, hflip⟩
      exact ⟨i, hflip⟩
    · refine ⟨fun k => ?_, fun k => Rat.cast_lt.mpr (hacc1 k)⟩
      rcases directPath10_isDirectPath.2.2 k with ⟨i, _, hflip⟩
      exact ⟨i, hflip⟩

end ConcreteWitnesses

section SpectralEpistasisBridge

theorem twoLocus_signEpistasis_implies_pos_epistaticEnergy (f : FitnessLandscape 2)
    (h : HasSignEpistasisTwoLocus f) : 0 < epistaticEnergy f := by
  rw [twoLocus_epistaticEnergy_eq, twoLocus_walshCoeff_interaction]
  have hne := twoLocus_signEpistasis_implies_nonzero_epistasis f h
  have hdiv : (f g00 - f g10 - f g01 + f g11) / 4 ≠ 0 := by
    intro h0
    apply hne
    linarith
  exact sq_pos_of_ne_zero hdiv

theorem twoLocus_signEpistasis_implies_pos_roughnessToSlope (f : FitnessLandscape 2)
    (h : HasSignEpistasisTwoLocus f) (hadd : 0 < additiveEnergy f) :
    0 < roughnessToSlope f := by
  unfold roughnessToSlope
  exact div_pos
    (Real.sqrt_pos.mpr (twoLocus_signEpistasis_implies_pos_epistaticEnergy f h))
    (Real.sqrt_pos.mpr hadd)

theorem twoLocus_reciprocalSignEpistasis_implies_nonadditive (f : FitnessLandscape 2)
    (h : HasReciprocalSignEpistasisTwoLocus f) : ¬ IsAdditiveLandscape f := by
  intro hadd
  have hzero := (epistaticEnergy_eq_zero_iff_additive f).mpr hadd
  have hpos := twoLocus_signEpistasis_implies_pos_epistaticEnergy f (Or.inl h.1)
  linarith

end SpectralEpistasisBridge

section NeutralNetworks

def isNeutralNeighbor {L : ℕ} {P : Type*} (φ : Genotype L → P) (x y : Genotype L) : Prop :=
  isMutationalNeighbor x y ∧ φ x = φ y

theorem isNeutralNeighbor_symm {L : ℕ} {P : Type*} {φ : Genotype L → P} {x y : Genotype L}
    (h : isNeutralNeighbor φ x y) : isNeutralNeighbor φ y x :=
  ⟨isMutationalNeighbor_symm h.1, h.2.symm⟩

def neutralNeighborLoci {L : ℕ} {P : Type*} [DecidableEq P]
    (φ : Genotype L → P) (x : Genotype L) : Finset (Fin L) :=
  Finset.univ.filter (fun i : Fin L => φ (flipLocus x i) = φ x)

def nonNeutralNeighborLoci {L : ℕ} {P : Type*} [DecidableEq P]
    (φ : Genotype L → P) (x : Genotype L) : Finset (Fin L) :=
  Finset.univ.filter (fun i : Fin L => φ (flipLocus x i) ≠ φ x)

def neutralDegree {L : ℕ} {P : Type*} [DecidableEq P]
    (φ : Genotype L → P) (x : Genotype L) : ℕ :=
  (neutralNeighborLoci φ x).card

def nonNeutralDegree {L : ℕ} {P : Type*} [DecidableEq P]
    (φ : Genotype L → P) (x : Genotype L) : ℕ :=
  (nonNeutralNeighborLoci φ x).card

noncomputable def neutralRobustness {L : ℕ} {P : Type*} [DecidableEq P]
    (φ : Genotype L → P) (x : Genotype L) : ℝ :=
  (neutralDegree φ x : ℝ) / (L : ℝ)

def neighborhoodPhenotypes {L : ℕ} {P : Type*} [DecidableEq P]
    (φ : Genotype L → P) (x : Genotype L) : Finset P :=
  (nonNeutralNeighborLoci φ x).image (fun i => φ (flipLocus x i))

def genotypeEvolvability {L : ℕ} {P : Type*} [DecidableEq P]
    (φ : Genotype L → P) (x : Genotype L) : ℕ :=
  (neighborhoodPhenotypes φ x).card

def neutralNetworkEvolvability {L : ℕ} {P : Type*} [DecidableEq P]
    (φ : Genotype L → P) (C : Finset (Genotype L)) : ℕ :=
  (C.biUnion (fun x => neighborhoodPhenotypes φ x)).card

theorem robustness_add_nonneutral_eq_L {L : ℕ} {P : Type*} [DecidableEq P]
    (φ : Genotype L → P) (x : Genotype L) :
    neutralDegree φ x + nonNeutralDegree φ x = L := by
  have hdisj : Disjoint (neutralNeighborLoci φ x) (nonNeutralNeighborLoci φ x) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [neutralNeighborLoci, nonNeutralNeighborLoci, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi1 hi2
    exact hi2 hi1
  have hunion : neutralNeighborLoci φ x ∪ nonNeutralNeighborLoci φ x = Finset.univ := by
    ext i
    simp only [neutralNeighborLoci, nonNeutralNeighborLoci, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    exact em _
  rw [neutralDegree, nonNeutralDegree, ← Finset.card_union_of_disjoint hdisj, hunion,
    Finset.card_fin]

theorem neutralRobustness_add_nonNeutralFrac_eq_one {L : ℕ} {P : Type*} [DecidableEq P]
    (φ : Genotype L → P) (x : Genotype L) (hL : 0 < L) :
    neutralRobustness φ x + (nonNeutralDegree φ x : ℝ) / (L : ℝ) = 1 := by
  unfold neutralRobustness
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  rw [← add_div]
  have hsum : (neutralDegree φ x : ℝ) + (nonNeutralDegree φ x : ℝ) = (L : ℝ) := by
    exact_mod_cast robustness_add_nonneutral_eq_L φ x
  rw [hsum, div_self hLne]

theorem neutralRobustness_mem_unit {L : ℕ} {P : Type*} [DecidableEq P]
    (φ : Genotype L → P) (x : Genotype L) :
    0 ≤ neutralRobustness φ x ∧ neutralRobustness φ x ≤ 1 := by
  unfold neutralRobustness
  constructor
  · positivity
  · rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp
    · have hle : neutralDegree φ x ≤ L := by
        have h := robustness_add_nonneutral_eq_L φ x
        omega
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
      exact (div_le_one hLpos).mpr (Nat.cast_le.mpr hle)

theorem genotypeEvolvability_le_nonNeutralDegree {L : ℕ} {P : Type*} [DecidableEq P]
    (φ : Genotype L → P) (x : Genotype L) :
    genotypeEvolvability φ x ≤ nonNeutralDegree φ x :=
  Finset.card_image_le

theorem robustness_add_genotypeEvolvability_le_L {L : ℕ} {P : Type*} [DecidableEq P]
    (φ : Genotype L → P) (x : Genotype L) :
    neutralDegree φ x + genotypeEvolvability φ x ≤ L := by
  have h1 := robustness_add_nonneutral_eq_L φ x
  have h2 := genotypeEvolvability_le_nonNeutralDegree φ x
  omega

theorem neutralRobustness_add_evolvabilityFrac_le_one {L : ℕ} {P : Type*} [DecidableEq P]
    (φ : Genotype L → P) (x : Genotype L) (hL : 0 < L) :
    neutralRobustness φ x + (genotypeEvolvability φ x : ℝ) / (L : ℝ) ≤ 1 := by
  unfold neutralRobustness
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [← add_div, div_le_one hLpos]
  exact_mod_cast robustness_add_genotypeEvolvability_le_L φ x

theorem neutralNetworkEvolvability_ge_member {L : ℕ} {P : Type*} [DecidableEq P]
    (φ : Genotype L → P) (C : Finset (Genotype L)) {x : Genotype L} (hx : x ∈ C) :
    genotypeEvolvability φ x ≤ neutralNetworkEvolvability φ C :=
  Finset.card_le_card (Finset.subset_biUnion_of_mem (fun y => neighborhoodPhenotypes φ y) hx)

def wagnerPhenotype (x : Genotype 3) : Fin 5 :=
  match x 0, x 1, x 2 with
  | false, false, false => 0
  | false, false, true => 0
  | true, false, false => 1
  | false, true, false => 2
  | true, false, true => 3
  | false, true, true => 4
  | true, true, false => 0
  | true, true, true => 0

def wagnerNeutralComponent : Finset (Genotype 3) :=
  {zeroGenotype 3, flipLocus (zeroGenotype 3) 2}

theorem wagner_neutral_network_breaks_genotype_bound :
    isNeutralNeighbor wagnerPhenotype (zeroGenotype 3) (flipLocus (zeroGenotype 3) 2) ∧
    (∀ x ∈ wagnerNeutralComponent,
      neutralDegree wagnerPhenotype x = 1 ∧ genotypeEvolvability wagnerPhenotype x = 2) ∧
    neutralNetworkEvolvability wagnerPhenotype wagnerNeutralComponent = 4 ∧
    (∀ x ∈ wagnerNeutralComponent,
      genotypeEvolvability wagnerPhenotype x <
        neutralNetworkEvolvability wagnerPhenotype wagnerNeutralComponent) ∧
    3 < neutralDegree wagnerPhenotype (zeroGenotype 3) +
      neutralNetworkEvolvability wagnerPhenotype wagnerNeutralComponent := by
  refine ⟨⟨⟨2, rfl⟩, by decide⟩, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def IsNeutralWalk {L n : ℕ} (f : FitnessLandscape L) (p : Fin (n + 1) → Genotype L) : Prop :=
  IsMutationalPath p ∧ ∀ k : Fin n, f (p k.castSucc) = f (p k.succ)

def IsWeaklyAccessiblePath {L n : ℕ} (f : FitnessLandscape L)
    (p : Fin (n + 1) → Genotype L) : Prop :=
  IsMutationalPath p ∧ ∀ k : Fin n, f (p k.castSucc) ≤ f (p k.succ)

theorem no_strict_path_of_no_strictly_fitter_neighbor {L n : ℕ}
    (f : FitnessLandscape L) (x : Genotype L)
    (hno : ∀ i : Fin L, f (flipLocus x i) ≤ f x)
    (p : Fin (n + 2) → Genotype L) (hp0 : p 0 = x) :
    ¬ IsAccessiblePath f p := by
  intro hp
  have hstep := hp.2 0
  rcases hp.1 0 with ⟨i, hi⟩
  have h0 : p (0 : Fin (n + 1)).castSucc = x := by simpa using hp0
  rw [hi, h0] at hstep
  exact not_lt_of_ge (hno i) hstep

private theorem isNeutralWalk_fitness_eq {L n : ℕ} {f : FitnessLandscape L}
    {p : Fin (n + 1) → Genotype L} (hwalk : IsNeutralWalk f p) (k : Fin (n + 1)) :
    f (p k) = f (p 0) := by
  rcases k with ⟨m, hm⟩
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_succ_lt_succ hm
    have hstep := hwalk.2 ⟨m, hm'⟩
    have hprev := ih (Nat.lt_trans hm' (Nat.lt_succ_self n))
    simpa [Fin.castSucc, Fin.succ] using hstep.symm.trans hprev

theorem weakly_accessible_escape_via_neutral_walk {L n : ℕ}
    (f : FitnessLandscape L) (x y : Genotype L) (i : Fin L)
    (p : Fin (n + 1) → Genotype L)
    (hwalk : IsNeutralWalk f p)
    (hp0 : p 0 = x) (hplast : p (Fin.last n) = y)
    (hstep : f y < f (flipLocus y i)) :
    ∃ q : Fin (n + 2) → Genotype L,
      IsWeaklyAccessiblePath f q ∧
      q 0 = x ∧
      q (Fin.last (n + 1)) = flipLocus y i ∧
      f (q 0) < f (q (Fin.last (n + 1))) := by
  refine ⟨Fin.snoc p (flipLocus y i), ?_, ?_, ?_, ?_⟩
  · constructor
    · intro k
      refine Fin.lastCases ?_ ?_ k
      · refine ⟨i, ?_⟩
        rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hplast]
      · intro j
        rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
        exact hwalk.1 j
    · intro k
      refine Fin.lastCases ?_ ?_ k
      · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hplast]
        exact le_of_lt hstep
      · intro j
        rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
        exact le_of_eq (hwalk.2 j)
  · have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
    rw [h0, Fin.snoc_castSucc, hp0]
  · simp [Fin.snoc_last]
  · have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
    rw [h0, Fin.snoc_castSucc, Fin.snoc_last]
    have hconst : f y = f (p 0) := by
      rw [← hplast]
      exact isNeutralWalk_fitness_eq hwalk (Fin.last n)
    linarith

def ridgeLandscapeRat (x : Genotype 3) : ℚ :=
  match x 0, x 1, x 2 with
  | false, false, false => 1
  | true, false, false => 1 / 2
  | false, true, false => 1 / 2
  | false, false, true => 1
  | true, false, true => 1 / 2
  | false, true, true => 3 / 2
  | true, true, false => 1 / 2
  | true, true, true => 2

noncomputable def ridgeLandscape : FitnessLandscape 3 :=
  fun x => (ridgeLandscapeRat x : ℝ)

def ridgePath : Fin 4 → Genotype 3
  | 0 => zeroGenotype 3
  | 1 => flipLocus (zeroGenotype 3) 2
  | 2 => flipLocus (flipLocus (zeroGenotype 3) 2) 1
  | 3 => oneGenotype 3

theorem witness_neutral_ridge_bypass_rat :
    (∀ i : Fin 3,
      ridgeLandscapeRat (flipLocus (zeroGenotype 3) i) ≤ ridgeLandscapeRat (zeroGenotype 3)) ∧
    (∀ k : Fin 3, ∃ i : Fin 3, ridgePath k.succ = flipLocus (ridgePath k.castSucc) i) ∧
    (∀ k : Fin 3,
      ridgeLandscapeRat (ridgePath k.castSucc) ≤ ridgeLandscapeRat (ridgePath k.succ)) ∧
    ridgePath 0 = zeroGenotype 3 ∧
    ridgePath 3 = oneGenotype 3 ∧
    (∀ i : Fin 3,
      ridgeLandscapeRat (flipLocus (oneGenotype 3) i) < ridgeLandscapeRat (oneGenotype 3)) ∧
    ridgeLandscapeRat (zeroGenotype 3) < ridgeLandscapeRat (oneGenotype 3) := by
  decide +kernel

theorem ridgeLandscape_blocks_all_strict_paths {n : ℕ}
    (p : Fin (n + 2) → Genotype 3) (hp0 : p 0 = zeroGenotype 3) :
    ¬ IsAccessiblePath ridgeLandscape p := by
  refine no_strict_path_of_no_strictly_fitter_neighbor ridgeLandscape (zeroGenotype 3) ?_ p hp0
  intro i
  dsimp only [ridgeLandscape]
  exact_mod_cast witness_neutral_ridge_bypass_rat.1 i

theorem ridgeLandscape_neutral_ridge_reaches_peak :
    IsWeaklyAccessiblePath ridgeLandscape ridgePath ∧
    ridgePath 0 = zeroGenotype 3 ∧
    ridgePath 3 = oneGenotype 3 ∧
    IsLocalPeak ridgeLandscape (oneGenotype 3) ∧
    ridgeLandscape (zeroGenotype 3) < ridgeLandscape (oneGenotype 3) := by
  rcases witness_neutral_ridge_bypass_rat with ⟨_, hmut, hmono, h0, h3, hpeak, hlt⟩
  refine ⟨⟨hmut, fun k => ?_⟩, h0, h3, fun i => ?_, ?_⟩
  · dsimp only [ridgeLandscape]
    exact_mod_cast hmono k
  · dsimp only [ridgeLandscape]
    exact_mod_cast hpeak i
  · dsimp only [ridgeLandscape]
    exact_mod_cast hlt

end NeutralNetworks

end Rhone.Statistics.FitnessLandscapes
