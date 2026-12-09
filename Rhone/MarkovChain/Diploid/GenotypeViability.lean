module

public import Rhone.MarkovChain.WrightFisher
public import Rhone.MarkovChain.FinChain
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Finset.Powerset

/-! # Exact criterion for an allele-count kernel under realized diploid viability -/

@[expose] public section

namespace Rhone.MarkovChain.DiploidGenotypeViability

open Finset

structure Census (N : ℕ) where
  AA : ℕ
  Aa : ℕ
  aa : ℕ
  total : AA + Aa + aa = N

def Census.copies {N : ℕ} (x : Census N) : ℕ := 2 * x.AA + x.Aa

def weight {N : ℕ} (a b c : ℝ) (x : Census N) : ℝ :=
  a * x.AA + b * x.Aa + c * x.aa

noncomputable def gamete {N : ℕ} (a b c : ℝ) (x : Census N) : ℝ :=
  (a * x.AA + b * x.Aa / 2) / weight a b c x

theorem weight_pos {N : ℕ} (hN : 0 < N) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (x : Census N) : 0 < weight a b c x := by
  have h := x.total
  unfold weight
  by_cases hA : x.AA = 0
  · by_cases hH : x.Aa = 0
    · have hc' : 0 < x.aa := by omega
      simp [hA, hH, hc, hc']
    · have hH' : 0 < x.Aa := by omega
      have hh : 0 < b * x.Aa := by positivity
      positivity
  · have hA' : 0 < x.AA := by omega
    have hh : 0 < a * x.AA := by positivity
    positivity

noncomputable def copyRow {N : ℕ} (a b c : ℝ) (x : Census N) (j : ℕ) : ℝ :=
  binomRow (2 * N) (gamete a b c x) j

def CountCompatible (N : ℕ) (a b c : ℝ) : Prop :=
  ∀ x y : Census N, x.copies = y.copies → ∀ j ≤ 2 * N, copyRow a b c x j = copyRow a b c y j

theorem row_iff_gamete {N : ℕ} (hN : 0 < N) (a b c : ℝ) (x y : Census N) :
    (∀ j ≤ 2 * N, copyRow a b c x j = copyRow a b c y j) ↔
      gamete a b c x = gamete a b c y := by
  refine ⟨fun h => ?_, fun h _ _ => by simp only [copyRow, h]⟩
  have he := sum_congr (rfl : range (2 * N + 1) = _) (g := fun j => copyRow a b c y j * (j : ℝ))
    (fun j hj => congrArg (fun r : ℝ => r * j) (h j (by simpa using Nat.lt_succ_iff.mp (mem_range.mp hj))))
  simp only [copyRow, sum_binomRow_mul] at he
  exact mul_left_cancel₀ (by positivity : ((2 * N : ℕ) : ℝ) ≠ 0) he

private theorem first_witness {N : ℕ} (hN : 2 ≤ N) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : CountCompatible N a b c) :
    a * b + a * c * ((N : ℝ) - 2) - b * c * ((N : ℝ) - 1) = 0 := by
  let x : Census N := ⟨1, 0, N - 1, by omega⟩
  let y : Census N := ⟨0, 2, N - 2, by omega⟩
  have hN' : 0 < N := by omega
  have he := (row_iff_gamete hN' a b c x y).mp (h x y rfl)
  have hp := (div_eq_div_iff (weight_pos hN' ha hb hc x).ne'
    (weight_pos hN' ha hb hc y).ne').mp he
  simp [x, y, weight, Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_sub hN] at hp
  linear_combination hp

private theorem second_witness {N : ℕ} (hN : 2 ≤ N) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : CountCompatible N a b c) :
    c * b + c * a * ((N : ℝ) - 2) - b * a * ((N : ℝ) - 1) = 0 := by
  let x : Census N := ⟨N - 1, 0, 1, by omega⟩
  let y : Census N := ⟨N - 2, 2, 0, by omega⟩
  have hN' : 0 < N := by omega
  have he := (row_iff_gamete hN' a b c x y).mp (h x y (by
    change 2 * (N - 1) + 0 = 2 * (N - 2) + 2
    omega))
  have hp := (div_eq_div_iff (weight_pos hN' ha hb hc x).ne'
    (weight_pos hN' ha hb hc y).ne').mp he
  simp [x, y, weight, Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_sub hN] at hp
  linear_combination -hp

theorem countCompatible_iff {N : ℕ} (hN : 0 < N) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    CountCompatible N a b c ↔ N = 1 ∨ (N = 2 ∧ a = c) ∨ (a = b ∧ b = c) := by
  constructor
  · intro h
    by_cases h1 : N = 1
    · exact Or.inl h1
    · right
      have h2 : 2 ≤ N := by omega
      have hF := first_witness h2 ha hb hc h
      have hS := second_witness h2 ha hb hc h
      have hfac : ((N : ℝ) * b) * (a - c) = 0 := by linear_combination hF - hS
      have hac : a = c := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (by positivity))
      rcases eq_or_lt_of_le h2 with he | he
      · exact Or.inl ⟨he.symm, hac⟩
      · right
        have hfac' : (a * ((N : ℝ) - 2)) * (a - b) = 0 := by
          rw [← hac] at hF
          linear_combination hF
        have hn : (2 : ℝ) < N := by exact_mod_cast he
        have hab : a = b := sub_eq_zero.mp ((mul_eq_zero.mp hfac').resolve_left (by positivity))
        exact ⟨hab, hab.symm.trans hac⟩
  · rintro (h1 | ⟨h2, hac⟩ | ⟨hab, hbc⟩) x y hxy
    · have hx := x.total
      have hy := y.total
      have hh : x = y := by
        cases x
        cases y
        simp only [Census.copies] at hxy
        congr <;> omega
      simp [hh]
    · apply (row_iff_gamete hN a b c x y).mpr
      have hx := x.total
      have hy := y.total
      unfold Census.copies at hxy
      by_cases hA : x.AA = y.AA
      · have hH : x.Aa = y.Aa := by omega
        have hC : x.aa = y.aa := by omega
        simp [gamete, weight, hA, hH, hC]
      · have ht : (x.AA = 1 ∧ x.Aa = 0 ∧ x.aa = 1 ∧ y.AA = 0 ∧ y.Aa = 2 ∧ y.aa = 0) ∨
            (y.AA = 1 ∧ y.Aa = 0 ∧ y.aa = 1 ∧ x.AA = 0 ∧ x.Aa = 2 ∧ x.aa = 0) := by omega
        rcases ht with ⟨h1,h2,h3,h4,h5,h6⟩ | ⟨h1,h2,h3,h4,h5,h6⟩
        all_goals rw [← hac]; (simp [gamete, weight, h1,h2,h3,h4,h5,h6]; field_simp; ring)
    · apply (row_iff_gamete hN a b c x y).mpr
      have hx : (x.AA : ℝ) + x.Aa + x.aa = N := by exact_mod_cast x.total
      have hy : (y.AA : ℝ) + y.Aa + y.aa = N := by exact_mod_cast y.total
      have hcxy : 2 * (x.AA : ℝ) + x.Aa = 2 * (y.AA : ℝ) + y.Aa := by
        unfold Census.copies at hxy
        exact_mod_cast hxy
      have hnum : a * x.AA + a * x.Aa / 2 = a * y.AA + a * y.Aa / 2 := by
        linear_combination (a / 2) * hcxy
      have hden : a * x.AA + a * x.Aa + a * x.aa = a * y.AA + a * y.Aa + a * y.aa := by
        linear_combination a * hx - a * hy
      rw [← hbc, ← hab]
      simp only [gamete, weight, hnum, hden]

def placementWeight (m : ℕ) (p : ℝ) (A : Finset (Fin m)) : ℝ :=
  p ^ A.card * (1 - p) ^ (m - A.card)

theorem placement_factorization {m : ℕ} (p : ℝ) (A : Finset (Fin m)) :
    placementWeight m p A = binomRow m p A.card / (m.choose A.card : ℝ) := by
  have hle : A.card ≤ m := by simpa using card_le_univ A
  have hn : (m.choose A.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hle).ne'
  unfold placementWeight binomRow
  field_simp

theorem placement_conditional_uniform {m : ℕ} (p : ℝ) (A : Finset (Fin m))
    (h : binomRow m p A.card ≠ 0) :
    placementWeight m p A / binomRow m p A.card = ((m.choose A.card : ℝ))⁻¹ := by
  rw [placement_factorization]
  field_simp

theorem placement_mixture_factorization {I : Type*} [Fintype I] {m : ℕ}
    (w p : I → ℝ) (A : Finset (Fin m)) :
    (∑ i, w i * placementWeight m (p i) A) =
      (∑ i, w i * binomRow m (p i) A.card) / (m.choose A.card : ℝ) := by
  simp only [placement_factorization, mul_div_assoc, sum_div]

theorem placement_fibre_sum (m j : ℕ) (p : ℝ) :
    (∑ A ∈ (univ : Finset (Fin m)).powersetCard j, placementWeight m p A) = binomRow m p j := by
  calc
    _ = ∑ _A ∈ (univ : Finset (Fin m)).powersetCard j, p ^ j * (1 - p) ^ (m - j) :=
      sum_congr rfl fun A hA => by rw [placementWeight, (mem_powersetCard.mp hA).2]
    _ = _ := by simp [binomRow, mul_assoc]

theorem placement_total (m : ℕ) (p : ℝ) :
    (∑ A : Finset (Fin m), placementWeight m p A) = 1 := by
  have hf (j : ℕ) : ((univ : Finset (Finset (Fin m))).filter fun A => A.card = j) =
      (univ : Finset (Fin m)).powersetCard j := by
    ext A
    simp
  rw [← sum_fiberwise_of_maps_to
    (s := (univ : Finset (Finset (Fin m)))) (t := range (m+1)) (g := Finset.card)
    (fun A _ => mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ A)))]
  simp_rw [hf, placement_fibre_sum]
  exact sum_binomRow _ _

noncomputable def placementChain {m : ℕ} (p : Finset (Fin m) → ℝ)
    (hp : ∀ A, p A ∈ Set.Icc 0 1) : FinChain (Finset (Fin m)) where
  P A B := placementWeight m (p A) B
  nonneg A _B := mul_nonneg (pow_nonneg (hp A).1 _) (pow_nonneg (sub_nonneg.mpr (hp A).2) _)
  row_sum A := placement_total m (p A)

theorem gamete_bounds {N : ℕ} (hN : 0 < N) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (x : Census N) :
    gamete a b c x ∈ Set.Icc 0 1 := by
  have hw := weight_pos hN ha hb hc x
  unfold gamete
  refine ⟨div_nonneg (by positivity) hw.le, (div_le_one hw).mpr ?_⟩
  have hB : 0 ≤ b * x.Aa := by positivity
  have hC : 0 ≤ c * x.aa := by positivity
  unfold weight
  linarith

def pairedCensus {N : ℕ} (e : Fin N × Bool ≃ Fin (2 * N))
    (A : Finset (Fin (2 * N))) : Census N where
  AA := ∑ i, if e (i, false) ∈ A ∧ e (i, true) ∈ A then 1 else 0
  Aa := ∑ i, if (e (i, false) ∈ A) ≠ (e (i, true) ∈ A) then 1 else 0
  aa := ∑ i, if e (i, false) ∉ A ∧ e (i, true) ∉ A then 1 else 0
  total := by
    simp only [← sum_add_distrib]
    calc
      _ = ∑ _i : Fin N, (1 : ℕ) := by
        apply sum_congr rfl
        intro i _
        by_cases hF : e (i, false) ∈ A <;> by_cases hT : e (i, true) ∈ A <;> simp [hF, hT]
      _ = N := by simp

theorem pairedCensus_copies {N : ℕ} (e : Fin N × Bool ≃ Fin (2 * N))
    (A : Finset (Fin (2 * N))) : (pairedCensus e A).copies = A.card := by
  have hcard : (∑ j : Fin (2 * N), if j ∈ A then (1 : ℕ) else 0) = A.card := by simp
  rw [← hcard, ← e.sum_comp, Fintype.sum_prod_type]
  unfold Census.copies pairedCensus
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  by_cases hF : e (i, false) ∈ A <;> by_cases hT : e (i, true) ∈ A <;> simp [hF, hT]

noncomputable def pairedViabilityChain {N : ℕ} (hN : 0 < N)
    (e : Fin N × Bool ≃ Fin (2 * N)) (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    FinChain (Finset (Fin (2 * N))) :=
  placementChain (fun A => gamete a b c (pairedCensus e A))
    (fun A => gamete_bounds hN ha hb hc (pairedCensus e A))

theorem pairedViabilityChain_projection {N : ℕ} (hN : 0 < N)
    (e : Fin N × Bool ≃ Fin (2 * N)) (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (A : Finset (Fin (2 * N))) (j : ℕ) :
    (∑ B ∈ (univ : Finset (Fin (2 * N))).powersetCard j,
        (pairedViabilityChain hN e a b c ha hb hc).P A B) =
      copyRow a b c (pairedCensus e A) j :=
  placement_fibre_sum _ _ _

theorem neutral_copyRow_eq_wf {N : ℕ} (hN : 0 < N) {a : ℝ} (ha : 0 < a)
    (x : Census N) (j : Fin (2 * N + 1)) :
    copyRow a a a x j = wf (2 * N) ⟨x.copies, by
      have h := x.total
      unfold Census.copies
      omega⟩ j := by
  have ht : (x.AA : ℝ) + x.Aa + x.aa = N := by exact_mod_cast x.total
  have hden : weight a a a x = a * N := by
    unfold weight
    linear_combination a * ht
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [copyRow, wf_apply, wfRow]
  congr 1
  simp only [gamete, hden, Census.copies, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [ha.ne', hn]

theorem two_diploid_counterexample :
    ∃ x y : Census 2, x.copies = y.copies ∧ copyRow 3 1 1 x 4 = 81 / 256 ∧
      copyRow 3 1 1 y 4 = 1 / 16 := by
  refine ⟨⟨1, 0, 1, by decide⟩, ⟨0, 2, 0, by decide⟩, rfl, ?_, ?_⟩ <;>
    norm_num [copyRow, gamete, weight, binomRow]

end Rhone.MarkovChain.DiploidGenotypeViability
