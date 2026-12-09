module

public import Rhone.MarkovChain.HouseOfCards.EffectiveSpectrum

/-! # Diploid overlap ibd -/

@[expose] public section
noncomputable section
namespace Rhone.MarkovChain.DiploidOverlapIbd
open Finset EffectiveSpectrum

variable {N : ℕ} {A : Type*} [DecidableEq A]

def same {A : Type*} [DecidableEq A] (x y : A) : ℝ := if x = y then 1 else 0

def adultPairMass (g : Fin N → Fin 2 → A) (i j : Fin N) : ℝ :=
  ∑ a : Fin 2, ∑ b : Fin 2, same (g i a) (g j b)

def within (g : Fin N → Fin 2 → A) : ℝ :=
  (∑ i, same (g i 0) (g i 1)) / N

def between (g : Fin N → Fin 2 → A) : ℝ :=
  (∑ i, ∑ j, if i ≠ j then adultPairMass g i j else 0) /
    (4 * (N : ℝ) * (N-1 : ℝ))

def freshPair (g : Fin N → Fin 2 → A) : ℝ :=
  (∑ i, ∑ j, adultPairMass g i j) / (2*(N : ℝ))^2

private theorem adultPairMass_diag (g : Fin N → Fin 2 → A) (i : Fin N) :
    adultPairMass g i i = 2+2*same (g i 0) (g i 1) := by
  simp only [adultPairMass, Fin.sum_univ_two, same]
  by_cases h : g i 0 = g i 1
  · norm_num [h]
  · have h' : g i 1 ≠ g i 0 := Ne.symm h
    norm_num [h, h']

theorem freshPair_eq (hN : 1 < N) (g : Fin N → Fin 2 → A) :
    freshPair g = 1/(2*(N : ℝ)) + within g/(2*N) + (2*N-2)/(2*N)*between g := by
  have hs : (∑ i, ∑ j, adultPairMass g i j) =
      (∑ i, adultPairMass g i i) + ∑ i, ∑ j, if i ≠ j then adultPairMass g i j else 0 := by
    have h (i j : Fin N) : adultPairMass g i j =
        (if j = i then adultPairMass g i j else 0) +
          (if i ≠ j then adultPairMass g i j else 0) := by
      by_cases hh : i = j <;> simp [hh, eq_comm]
    conv_lhs =>
      rw [sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => h i j))]
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hNm : (N : ℝ)-1 ≠ 0 := by
    exact ne_of_gt (sub_pos.mpr (by exact_mod_cast hN))
  unfold freshPair within between
  rw [hs]
  simp only [adultPairMass_diag, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

def expectedIbd (survivors newborn k : ℕ) (retained fresh : ℝ) : ℝ :=
  ∑ a ∈ range (k+1), hyp survivors newborn k a *
    (if a = k then retained else fresh)

private theorem expectedIbd_eq (s b k : ℕ) (hk : k ≤ s+b) (old fresh : ℝ) :
    expectedIbd s b k old fresh =
      hyp s b k k * old + (1-hyp s b k k)*fresh := by
  have h (a : ℕ) : (if a = k then old else fresh) =
      (if a = k then old-fresh else 0)+fresh := by
    split_ifs <;> ring
  unfold expectedIbd
  simp_rw [h, mul_add, sum_add_distrib, ← sum_mul, hyp_sum _ _ _ hk]
  have hh (a : ℕ) : hyp s b k a * (if a = k then old-fresh else 0) =
      if a = k then hyp s b k a*(old-fresh) else 0 := by
    split_ifs <;> simp
  simp_rw [hh]
  rw [sum_ite_eq', ite_eq_left (mem_range.mpr (Nat.lt_succ_self k))]
  ring

theorem survivor_probability_one (s b : ℕ) (h : 1 ≤ s+b) :
    hyp s b 1 1 = (s : ℝ)/(s+b : ℕ) := by
  have hmean := hyp_mean s b 1 h
  simpa [sum_range_succ] using hmean

theorem survivor_probability_two (s b : ℕ) (h : 2 ≤ s+b) :
    hyp s b 2 2 = (s : ℝ)*((s : ℝ)-1) / (((s+b : ℕ) : ℝ)*(((s+b : ℕ) : ℝ)-1)) := by
  have hf := hyp_fact2 s b 2 h
  norm_num [sum_range_succ] at hf
  simp only [Nat.cast_add]
  rw [mul_div_assoc] at hf
  linarith

theorem adult_overlap_ibd (s b : ℕ) (h : 1 < s+b) (g : Fin (s+b) → Fin 2 → A) :
    let M : ℝ := 2*((s+b : ℕ) : ℝ)
    let T := 1/M+within g/M+(M-2)/M*between g
    let q : ℝ := (s : ℝ)/(s+b : ℕ)
    let q₂ : ℝ := (s : ℝ)*((s : ℝ)-1) / (((s+b : ℕ) : ℝ)*(((s+b : ℕ) : ℝ)-1))
    (expectedIbd s b 1 (within g) (freshPair g),
      expectedIbd s b 2 (between g) (freshPair g)) =
      (q*within g+(1-q)*T, q₂*between g+(1-q₂)*T) := by
  dsimp
  rw [expectedIbd_eq _ _ _ (by omega), expectedIbd_eq _ _ _ (by omega),
      survivor_probability_one _ _ (by omega), survivor_probability_two _ _ (by omega),
      freshPair_eq h]

end Rhone.MarkovChain.DiploidOverlapIbd
