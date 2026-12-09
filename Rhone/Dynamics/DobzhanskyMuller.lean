/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Dynamics.MultiAlleleSelection
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Dobzhansky–Muller incompatibilities and speciation

Source: barton_hewitt1981_hybrid_inviability; burger2000; burger2013_migration_selection. -/

@[expose] public section

namespace Rhone.Dynamics.DobzhanskyMuller

abbrev Haplotype : Type := Bool × Bool

def ab : Haplotype := (false, false)

def Ab : Haplotype := (true, false)

def aB : Haplotype := (false, true)

def AB : Haplotype := (true, true)

/-- Source: burger2000, ch. 2; burger2013_migration_selection, sec. 7. -/
def dmiFit (sA sB γ : ℝ) : Haplotype → ℝ
  | (false, false) => 1
  | (true, false) => 1 + sA
  | (false, true) => 1 + sB
  | (true, true) => 1 + sA + sB - γ

/-- Source: burger2000, ch. 2. -/
theorem dmiFit_epistasis (sA sB γ : ℝ) :
    dmiFit sA sB γ AB - dmiFit sA sB γ Ab - dmiFit sA sB γ aB + dmiFit sA sB γ ab = -γ := by
  simp only [dmiFit, AB, Ab, aB, ab]
  ring

/-- Source: barton_hewitt1981_hybrid_inviability; burger2000, ch. 2. -/
theorem dmiFit_ridge {sA sB γ : ℝ} (hA : 0 ≤ sA) (hB : 0 ≤ sB) (hγ : sA + sB < γ) :
    dmiFit sA sB γ ab ≤ dmiFit sA sB γ Ab ∧
    dmiFit sA sB γ ab ≤ dmiFit sA sB γ aB ∧
    dmiFit sA sB γ AB < dmiFit sA sB γ ab := by
  simp only [dmiFit, ab, Ab, aB, AB]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Source: barton_hewitt1981_hybrid_inviability; burger2000, ch. 2. -/
theorem neutral_ridge_exists {γ : ℝ} (hγ : 0 < γ) :
    ∃ sA sB : ℝ,
      dmiFit sA sB γ ab ≤ dmiFit sA sB γ Ab ∧
      dmiFit sA sB γ ab ≤ dmiFit sA sB γ aB ∧
      dmiFit sA sB γ AB < dmiFit sA sB γ ab :=
  ⟨0, 0, dmiFit_ridge le_rfl le_rfl (by linarith)⟩

/-- Source: barton_hewitt1981_hybrid_inviability; burger2000, ch. 2. -/
def diploidDmiFit (h1 h2 γ : ℝ) (g₁ g₂ : Haplotype) : ℝ :=
  let nA := g₁.1.toNat + g₂.1.toNat
  let nB := g₁.2.toNat + g₂.2.toNat
  if nA = 0 ∨ nB = 0 then 1
  else if nA = 1 ∧ nB = 1 then 1 - h1 * γ
  else if nA = 2 ∧ nB = 2 then 1 - γ
  else 1 - h2 * γ

/-- Source: barton_hewitt1981_hybrid_inviability. -/
theorem diploidDmiFit_symm (h1 h2 γ : ℝ) (g₁ g₂ : Haplotype) :
    diploidDmiFit h1 h2 γ g₁ g₂ = diploidDmiFit h1 h2 γ g₂ g₁ := by
  rcases g₁ with ⟨a₁, b₁⟩
  rcases g₂ with ⟨a₂, b₂⟩
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> rfl

/-- Source: barton_hewitt1981_hybrid_inviability; burger2000, ch. 2. -/
noncomputable def f1GameteFreq (r : ℝ) : Haplotype → ℝ
  | (false, false) => r / 2
  | (true, false) => (1 - r) / 2
  | (false, true) => (1 - r) / 2
  | (true, true) => r / 2

/-- Source: burger2000, ch. 2. -/
theorem f1GameteFreq_sum (r : ℝ) : ∑ g : Haplotype, f1GameteFreq r g = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, f1GameteFreq]
  ring

/-- Source: barton_hewitt1981_hybrid_inviability. -/
def f1MeanFit (h1 h2 γ : ℝ) : ℝ := diploidDmiFit h1 h2 γ Ab aB

/-- Source: barton_hewitt1981_hybrid_inviability. -/
theorem f1MeanFit_eq (h1 h2 γ : ℝ) : f1MeanFit h1 h2 γ = 1 - h1 * γ := by
  simp only [f1MeanFit, diploidDmiFit, Ab, aB, Bool.toNat_true, Bool.toNat_false]
  norm_num

/-- Source: barton_hewitt1981_hybrid_inviability; burger2000, ch. 2. -/
noncomputable def f2MeanFit (h1 h2 γ r : ℝ) : ℝ :=
  multiMeanFit (diploidDmiFit h1 h2 γ) (f1GameteFreq r)

/-- Source: barton_hewitt1981_hybrid_inviability; burger2000, ch. 2. -/
theorem f2MeanFit_eq (h1 h2 γ r : ℝ) :
    f2MeanFit h1 h2 γ r =
      1 - γ * (r ^ 2 / 4 + r * (1 - r) * h2 + (r ^ 2 + (1 - r) ^ 2) / 2 * h1) := by
  rw [f2MeanFit, multiMeanFit_eq_sum]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, f1GameteFreq, diploidDmiFit,
    Bool.toNat_true, Bool.toNat_false]
  norm_num
  ring

/-- Source: barton_hewitt1981_hybrid_inviability. -/
theorem f2_recessive_breakdown {γ r : ℝ} (hγ : 0 < γ) (hr : 0 < r) :
    f1MeanFit 0 0 γ = 1 ∧
    f2MeanFit 0 0 γ r = 1 - r ^ 2 / 4 * γ ∧
    f2MeanFit 0 0 γ r < 1 := by
  have hf1 : f1MeanFit 0 0 γ = 1 := by
    rw [f1MeanFit_eq]
    ring
  have hf2 : f2MeanFit 0 0 γ r = 1 - r ^ 2 / 4 * γ := by
    rw [f2MeanFit_eq]
    ring
  have hpos : 0 < r ^ 2 / 4 * γ := by positivity
  exact ⟨hf1, hf2, by linarith⟩

/-- Source: barton_hewitt1981_hybrid_inviability. -/
theorem f2_recessive_unlinked (γ : ℝ) : f2MeanFit 0 0 γ (1 / 2) = 1 - γ / 16 := by
  rw [f2MeanFit_eq]
  ring

/-- Source: burger2000, ch. 2. -/
def orrIncompatibilities (p : ℝ) (K : ℕ) : ℝ := p * (Nat.choose K 2 : ℝ)

/-- Source: burger2000, ch. 2. -/
theorem orr_snowball_diff (p : ℝ) (K : ℕ) :
    orrIncompatibilities p (K + 1) - orrIncompatibilities p K = p * (K : ℝ) := by
  unfold orrIncompatibilities
  have h : Nat.choose (K + 1) 2 = K + Nat.choose K 2 := by
    simpa only [Nat.choose_one_right] using Nat.choose_succ_succ K 1
  rw [h, Nat.cast_add]
  ring

/-- Source: burger2000, ch. 2. -/
theorem orr_snowball_second_diff (p : ℝ) (K : ℕ) :
    (orrIncompatibilities p (K + 2) - orrIncompatibilities p (K + 1)) -
      (orrIncompatibilities p (K + 1) - orrIncompatibilities p K) = p := by
  rw [orr_snowball_diff, orr_snowball_diff, Nat.cast_add, Nat.cast_one]
  ring

/-- Source: burger2000, ch. 2. -/
theorem orrIncompatibilities_eq_quad (p : ℝ) (K : ℕ) :
    orrIncompatibilities p K = p * (K : ℝ) * ((K : ℝ) - 1) / 2 := by
  induction K with
  | zero =>
    simp only [orrIncompatibilities, Nat.choose_zero_succ, Nat.cast_zero, mul_zero]
    ring
  | succ k ih =>
    have hd := orr_snowball_diff p k
    have hstep : orrIncompatibilities p (k + 1) = orrIncompatibilities p k + p * (k : ℝ) := by
      linarith
    rw [hstep, ih, Nat.cast_add, Nat.cast_one]
    ring

/-- Source: burger2000, ch. 2. -/
def orrMultiIncompatibilities (p : ℝ) (n K : ℕ) : ℝ := p * (Nat.choose K n : ℝ)

/-- Source: burger2000, ch. 2. -/
theorem orrMultiIncompatibilities_two (p : ℝ) (K : ℕ) :
    orrMultiIncompatibilities p 2 K = orrIncompatibilities p K := rfl

/-- Source: burger2000, ch. 2. -/
theorem orr_multi_locus_diff (p : ℝ) (n K : ℕ) :
    orrMultiIncompatibilities p (n + 1) (K + 1) - orrMultiIncompatibilities p (n + 1) K =
      orrMultiIncompatibilities p n K := by
  unfold orrMultiIncompatibilities
  rw [Nat.choose_succ_succ, Nat.cast_add]
  ring

/-- Source: burger2000, ch. 2. -/
theorem orr_multi_locus_total (p : ℝ) (K : ℕ) :
    ∑ n ∈ Finset.Icc 2 K, orrMultiIncompatibilities p n K =
      p * ((2 : ℝ) ^ K - (K : ℝ) - 1) := by
  unfold orrMultiIncompatibilities
  rw [← Finset.mul_sum]
  congr 1
  have hsum : (∑ n ∈ Finset.range (K + 1), (Nat.choose K n : ℝ)) = (2 : ℝ) ^ K := by
    exact_mod_cast Nat.sum_range_choose K
  cases K with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (by decide : 0 < 2), Finset.sum_empty, pow_zero,
      Nat.cast_zero]
    ring
  | succ k =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, Finset.Icc_eq_empty_of_lt (by decide : 1 < 2), Finset.sum_empty,
        pow_one, Nat.cast_one]
      ring
    | succ m =>
      have hsplit : Finset.range (m + 2 + 1) =
          insert 0 (insert 1 (Finset.Icc 2 (m + 2))) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert, Finset.sum_insert] at hsum
      · simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one] at hsum
        linarith
      · simp only [Finset.mem_Icc]
        omega
      · simp only [Finset.mem_insert, Finset.mem_Icc]
        omega

/-- Source: burger2000, ch. 2. -/
def bernoulliWeight {α : Type*} (U : Finset α) (p : ℝ) (S : Finset α) : ℝ :=
  p ^ S.card * (1 - p) ^ (U.card - S.card)

/-- Source: burger2000, ch. 2. -/
theorem sum_bernoulliWeight {α : Type*} (U : Finset α) (p : ℝ) :
    ∑ S ∈ U.powerset, bernoulliWeight U p S = 1 := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    simp only [Finset.powerset_empty, Finset.sum_singleton, bernoulliWeight, Finset.card_empty,
      Nat.sub_self, pow_zero, mul_one]
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ S ∈ s.powerset, bernoulliWeight (insert a s) p S =
          (1 - p) * ∑ S ∈ s.powerset, bernoulliWeight s p S := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S hS
        have hle : S.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        simp only [bernoulliWeight, Finset.card_insert_of_notMem ha,
          Nat.succ_sub hle, pow_succ]
        ring
      have h2 : ∑ S ∈ s.powerset.image (insert a), bernoulliWeight (insert a s) p S =
          p * ∑ S ∈ s.powerset, bernoulliWeight s p S := by
        rw [Finset.sum_image, Finset.mul_sum]
        · apply Finset.sum_congr rfl
          intro S hS
          have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
          simp only [bernoulliWeight, Finset.card_insert_of_notMem ha,
            Finset.card_insert_of_notMem haS, Nat.succ_sub_succ_eq_sub, pow_succ]
          ring
        · intro S₁ hS₁ S₂ hS₂ heq
          have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
          have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
          have h := congrArg (fun t => t.erase a) heq
          simpa only [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using h
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨S, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a S))

/-- Source: burger2000, ch. 2. -/
theorem sum_bernoulliWeight_card {α : Type*} (U : Finset α) (p : ℝ) :
    ∑ S ∈ U.powerset, bernoulliWeight U p S * (S.card : ℝ) = p * (U.card : ℝ) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, Nat.cast_zero,
      mul_zero]
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ S ∈ s.powerset, bernoulliWeight (insert a s) p S * (S.card : ℝ) =
          (1 - p) * ∑ S ∈ s.powerset, bernoulliWeight s p S * (S.card : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S hS
        have hle : S.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        simp only [bernoulliWeight, Finset.card_insert_of_notMem ha,
          Nat.succ_sub hle, pow_succ]
        ring
      have h2 : ∑ S ∈ s.powerset.image (insert a),
            bernoulliWeight (insert a s) p S * (S.card : ℝ) =
          p * (∑ S ∈ s.powerset, bernoulliWeight s p S * (S.card : ℝ) +
            ∑ S ∈ s.powerset, bernoulliWeight s p S) := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_add_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro S hS
          have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
          simp only [bernoulliWeight, Finset.card_insert_of_notMem ha,
            Finset.card_insert_of_notMem haS, Nat.succ_sub_succ_eq_sub, pow_succ,
            Nat.cast_add, Nat.cast_one]
          ring
        · intro S₁ hS₁ S₂ hS₂ heq
          have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
          have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
          have h := congrArg (fun t => t.erase a) heq
          simpa only [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using h
      rw [h1, h2, ih, sum_bernoulliWeight, Finset.card_insert_of_notMem ha,
        Nat.cast_add, Nat.cast_one]
      ring
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨S, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a S))

/-- Source: burger2000, ch. 2. -/
theorem orr_snowball_expected_count (p : ℝ) (K : ℕ) :
    ∑ S ∈ (Finset.powersetCard 2 (Finset.univ : Finset (Fin K))).powerset,
      bernoulliWeight (Finset.powersetCard 2 (Finset.univ : Finset (Fin K))) p S *
        (S.card : ℝ) =
    orrIncompatibilities p K := by
  rw [sum_bernoulliWeight_card, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rfl

/-- Source: burger2013_migration_selection, sec. 7. -/
def IsSimplex4 (x : Fin 4 → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i : Fin 4, x i = 1

/-- Source: burger2013_migration_selection, sec. 7. -/
def dmiFitnessVec (α β γ : ℝ) : Fin 4 → ℝ := ![0, α, β, α + β - γ]

/-- Source: burger2013_migration_selection, sec. 7. -/
def dmiSign : Fin 4 → ℝ := ![1, -1, -1, 1]

/-- Source: burger2013_migration_selection, sec. 7. -/
def dmiMeanFit (α β γ : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, x i * dmiFitnessVec α β γ i

/-- Source: burger2013_migration_selection, sec. 7. -/
def dmiLD (x : Fin 4 → ℝ) : ℝ := x 0 * x 3 - x 1 * x 2

/-- Source: burger2013_migration_selection, sec. 7. -/
def dmiRhs (α β γ r m : ℝ) (x y : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  x i * (dmiFitnessVec α β γ i - dmiMeanFit α β γ x) -
    dmiSign i * r * dmiLD x + m * (y i - x i)

/-- Source: burger2013_migration_selection, sec. 7. -/
theorem dmiRhs_sum_zero {α β γ r m : ℝ} {x y : Fin 4 → ℝ}
    (hx : ∑ i : Fin 4, x i = 1) (hy : ∑ i : Fin 4, y i = 1) :
    ∑ i : Fin 4, dmiRhs α β γ r m x y i = 0 := by
  simp only [Fin.sum_univ_four] at hx hy ⊢
  simp only [dmiRhs, dmiFitnessVec, dmiMeanFit, dmiSign, dmiLD, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination
    (-(x 1 * α + x 2 * β + x 3 * (α + β - γ)) - m) * hx + m * hy

/-- Source: burger2013_migration_selection, sec. 7. -/
theorem two_deme_neutral_dmi_cancellation (γ r m : ℝ) {x y : Fin 4 → ℝ}
    (hx : ∑ i : Fin 4, x i = 1) (hy : ∑ i : Fin 4, y i = 1) :
    ((dmiRhs 0 0 γ r m x y 1 + dmiRhs 0 0 γ r m x y 3) +
      (dmiRhs 0 0 γ r m y x 1 + dmiRhs 0 0 γ r m y x 3) =
      -γ * (x 3 * (x 0 + x 2) + y 3 * (y 0 + y 2))) ∧
    ((dmiRhs 0 0 γ r m x y 2 + dmiRhs 0 0 γ r m x y 3) +
      (dmiRhs 0 0 γ r m y x 2 + dmiRhs 0 0 γ r m y x 3) =
      -γ * (x 3 * (x 0 + x 1) + y 3 * (y 0 + y 1))) := by
  simp only [Fin.sum_univ_four] at hx hy
  simp only [dmiRhs, dmiFitnessVec, dmiMeanFit, dmiSign, dmiLD, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · linear_combination (γ * x 3) * hx + (γ * y 3) * hy
  · linear_combination (γ * x 3) * hx + (γ * y 3) * hy

/-- Source: burger2013_migration_selection, sec. 7. -/
theorem no_neutral_two_deme_dmi_equilibrium {γ r m : ℝ} {x y : Fin 4 → ℝ}
    (hγ : 0 < γ) (hr : 0 < r) (hm : 0 < m)
    (hx : IsSimplex4 x) (hy : IsSimplex4 y)
    (heqx : ∀ i, dmiRhs 0 0 γ r m x y i = 0)
    (heqy : ∀ i, dmiRhs 0 0 γ r m y x i = 0) :
    ¬ (0 < x 1 ∧ 0 < y 2) := by
  rintro ⟨hx1, hy2⟩
  have hcan := two_deme_neutral_dmi_cancellation γ r m hx.2 hy.2
  have hA : x 3 * (x 0 + x 2) + y 3 * (y 0 + y 2) = 0 := by
    have h1 := hcan.1
    rw [heqx 1, heqx 3, heqy 1, heqy 3] at h1
    nlinarith
  have hB : x 3 * (x 0 + x 1) + y 3 * (y 0 + y 1) = 0 := by
    have h2 := hcan.2
    rw [heqx 2, heqx 3, heqy 2, heqy 3] at h2
    nlinarith
  have hx0 : 0 ≤ x 0 := hx.1 0
  have hx2 : 0 ≤ x 2 := hx.1 2
  have hx3 : 0 ≤ x 3 := hx.1 3
  have hy0 : 0 ≤ y 0 := hy.1 0
  have hy1 : 0 ≤ y 1 := hy.1 1
  have hy3 : 0 ≤ y 3 := hy.1 3
  have hx3_zero : x 3 = 0 := by
    have hterm : x 3 * (x 0 + x 1) = 0 := by
      have hnn1 : 0 ≤ x 3 * (x 0 + x 1) := by positivity
      have hnn2 : 0 ≤ y 3 * (y 0 + y 1) := by positivity
      linarith
    rcases mul_eq_zero.mp hterm with h | h
    · exact h
    · linarith
  have hy3_zero : y 3 = 0 := by
    have hterm : y 3 * (y 0 + y 2) = 0 := by
      have hnn1 : 0 ≤ x 3 * (x 0 + x 2) := by positivity
      have hnn2 : 0 ≤ y 3 * (y 0 + y 2) := by positivity
      linarith
    rcases mul_eq_zero.mp hterm with h | h
    · exact h
    · linarith
  have hx2_zero : x 2 = 0 := by
    have h3 := heqx 3
    simp only [dmiRhs, dmiFitnessVec, dmiMeanFit, dmiSign, dmiLD, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hx3_zero, hy3_zero] at h3
    have hprod : r * (x 1 * x 2) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hr0 | h12
    · linarith
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · linarith
      · exact h2
  have h2 := heqx 2
  simp only [dmiRhs, dmiFitnessVec, dmiMeanFit, dmiSign, dmiLD, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hx3_zero, hx2_zero] at h2
  have hm_y2 : m * y 2 = 0 := by linarith
  nlinarith [mul_pos hm hy2]

/-- Source: burger2013_migration_selection, sec. 7. -/
def leVec (p q : ℝ) : Fin 4 → ℝ :=
  ![(1 - p) * (1 - q), p * (1 - q), (1 - p) * q, p * q]

/-- Source: burger2013_migration_selection, sec. 7. -/
def continentAb : Fin 4 → ℝ := ![0, 1, 0, 0]

/-- Source: burger2013_migration_selection, sec. 7. -/
theorem leVec_simplex {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsSimplex4 (leVec p q) := by
  have hp' : 0 ≤ 1 - p := by linarith
  have hq' : 0 ≤ 1 - q := by linarith
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · change 0 ≤ (1 - p) * (1 - q); positivity
    · change 0 ≤ p * (1 - q); positivity
    · change 0 ≤ (1 - p) * q; positivity
    · change 0 ≤ p * q; positivity
  · simp only [Fin.sum_univ_four, leVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring

/-- Source: burger2013_migration_selection, sec. 7. -/
theorem leVec_ld (p q : ℝ) : dmiLD (leVec p q) = 0 := by
  simp only [dmiLD, leVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Source: burger2013_migration_selection, sec. 7. -/
def leContIslandP (γ m p q : ℝ) : ℝ := (1 - p) * (m - γ * p * q)

/-- Source: burger2013_migration_selection, sec. 7. -/
def leContIslandQ (β γ m p q : ℝ) : ℝ := q * ((1 - q) * (β - γ * p) - m)

/-- Source: burger2013_migration_selection, sec. 7. -/
theorem dmiRhs_continent_island_le (β γ r m p q : ℝ) :
    dmiRhs 0 β γ r m (leVec p q) continentAb 1 +
      dmiRhs 0 β γ r m (leVec p q) continentAb 3 = leContIslandP γ m p q ∧
    dmiRhs 0 β γ r m (leVec p q) continentAb 2 +
      dmiRhs 0 β γ r m (leVec p q) continentAb 3 = leContIslandQ β γ m p q := by
  simp only [dmiRhs, dmiFitnessVec, dmiMeanFit, dmiSign, dmiLD, leVec, continentAb,
    leContIslandP, leContIslandQ, Fin.sum_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> ring

/-- Source: burger2013_migration_selection, sec. 7. -/
noncomputable def contIslandQPlus (β m : ℝ) : ℝ :=
  (β + Real.sqrt (β ^ 2 - 4 * β * m)) / (2 * β)

/-- Source: burger2013_migration_selection, sec. 7. -/
noncomputable def contIslandQMinus (β m : ℝ) : ℝ :=
  (β - Real.sqrt (β ^ 2 - 4 * β * m)) / (2 * β)

/-- Source: burger2013_migration_selection, sec. 7. -/
noncomputable def contIslandPPlus (β γ m : ℝ) : ℝ :=
  (β - Real.sqrt (β ^ 2 - 4 * β * m)) / (2 * γ)

/-- Source: burger2013_migration_selection, sec. 7. -/
theorem contIsland_root_mem_and_eq {β γ m : ℝ}
    (hβ : 0 < β) (hγ : β / 2 < γ) (hm0 : 0 < m) (hm1 : m ≤ β / 4) :
    0 < contIslandPPlus β γ m ∧ contIslandPPlus β γ m < 1 ∧
    0 < contIslandQPlus β m ∧ contIslandQPlus β m < 1 ∧
    leContIslandP γ m (contIslandPPlus β γ m) (contIslandQPlus β m) = 0 ∧
    leContIslandQ β γ m (contIslandPPlus β γ m) (contIslandQPlus β m) = 0 := by
  have hγpos : 0 < γ := by linarith
  have hdisc0 : 0 ≤ β ^ 2 - 4 * β * m := by nlinarith
  have hdisc1 : β ^ 2 - 4 * β * m < β ^ 2 := by nlinarith [mul_pos hβ hm0]
  have hs0 : 0 ≤ Real.sqrt (β ^ 2 - 4 * β * m) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt (β ^ 2 - 4 * β * m) < β := by
    have hlt := Real.sqrt_lt_sqrt hdisc0 hdisc1
    simpa only [Real.sqrt_sq hβ.le] using hlt
  have hsq : Real.sqrt (β ^ 2 - 4 * β * m) ^ 2 = β ^ 2 - 4 * β * m :=
    Real.sq_sqrt hdisc0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_pos (by linarith) (by positivity)
  · exact (div_lt_one (by positivity)).mpr (by linarith)
  · exact div_pos (by linarith) (by positivity)
  · exact (div_lt_one (by positivity)).mpr (by linarith)
  · unfold leContIslandP contIslandPPlus contIslandQPlus
    generalize Real.sqrt (β ^ 2 - 4 * β * m) = s at hsq
    field_simp [hβ.ne', hγpos.ne']
    linear_combination (2 * γ - (β - s)) * hsq
  · unfold leContIslandQ contIslandPPlus contIslandQPlus
    generalize Real.sqrt (β ^ 2 - 4 * β * m) = s at hsq
    field_simp [hβ.ne', hγpos.ne']
    linear_combination -(β + s) * hsq

/-- Source: burger2013_migration_selection, sec. 7. -/
theorem continent_island_le_maintenance_iff {β γ m : ℝ} (hβ : 0 < β) (hγ : β / 2 < γ) :
    (∃ p q : ℝ, 0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧
      leContIslandP γ m p q = 0 ∧ leContIslandQ β γ m p q = 0) ↔
    0 < m ∧ m ≤ β / 4 := by
  have hγpos : 0 < γ := by linarith
  constructor
  · rintro ⟨p, q, hp0, hp1, hq0, _, heqp, heqq⟩
    unfold leContIslandP at heqp
    unfold leContIslandQ at heqq
    have h1mp : 1 - p ≠ 0 := by linarith
    have hm_eq : m = γ * p * q := by
      have h := (mul_eq_zero.mp heqp).resolve_left h1mp
      linarith
    have hm0 : 0 < m := by
      rw [hm_eq]
      positivity
    have hq_eq : (1 - q) * (β - γ * p) - m = 0 :=
      (mul_eq_zero.mp heqq).resolve_left hq0.ne'
    have hquad : β * q ^ 2 - β * q + m = 0 := by
      have hmul : q * ((1 - q) * (β - γ * p) - m) = 0 := heqq
      nlinarith [hm_eq]
    have hsq : 0 ≤ β * (q - 1 / 2) ^ 2 := by positivity
    exact ⟨hm0, by linarith⟩
  · rintro ⟨hm0, hm1⟩
    exact ⟨contIslandPPlus β γ m, contIslandQPlus β m,
      contIsland_root_mem_and_eq hβ hγ hm0 hm1⟩

/-- Source: burger2013_migration_selection, sec. 7. -/
def leSymTwoDemeRhs (α m p : ℝ) : ℝ := (2 * p - 1) * (α * p * (1 - p) - m)

/-- Source: burger2013_migration_selection, sec. 7. -/
noncomputable def symTwoDemeRoot (α m : ℝ) : ℝ :=
  (α + Real.sqrt (α ^ 2 - 4 * α * m)) / (2 * α)

/-- Source: burger2013_migration_selection, sec. 7. -/
theorem dmiRhs_symmetric_two_deme_le (α r m p : ℝ) :
    (dmiRhs α α (2 * α) r m (leVec p (1 - p)) (leVec (1 - p) p) 1 +
      dmiRhs α α (2 * α) r m (leVec p (1 - p)) (leVec (1 - p) p) 3 =
      leSymTwoDemeRhs α m p) ∧
    (dmiRhs α α (2 * α) r m (leVec p (1 - p)) (leVec (1 - p) p) 2 +
      dmiRhs α α (2 * α) r m (leVec p (1 - p)) (leVec (1 - p) p) 3 =
      -leSymTwoDemeRhs α m p) ∧
    (dmiRhs α α (2 * α) r m (leVec (1 - p) p) (leVec p (1 - p)) 1 +
      dmiRhs α α (2 * α) r m (leVec (1 - p) p) (leVec p (1 - p)) 3 =
      -leSymTwoDemeRhs α m p) ∧
    (dmiRhs α α (2 * α) r m (leVec (1 - p) p) (leVec p (1 - p)) 2 +
      dmiRhs α α (2 * α) r m (leVec (1 - p) p) (leVec p (1 - p)) 3 =
      leSymTwoDemeRhs α m p) := by
  simp only [dmiRhs, dmiFitnessVec, dmiMeanFit, dmiSign, dmiLD, leVec, leSymTwoDemeRhs,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- Source: burger2013_migration_selection, sec. 7. -/
theorem symTwoDemeRoot_mem_and_eq {α m : ℝ} (hα : 0 < α) (hm0 : 0 < m) (hm1 : m < α / 4) :
    1 / 2 < symTwoDemeRoot α m ∧ symTwoDemeRoot α m < 1 ∧
    leSymTwoDemeRhs α m (symTwoDemeRoot α m) = 0 := by
  have hdisc0 : 0 < α ^ 2 - 4 * α * m := by nlinarith
  have hdisc1 : α ^ 2 - 4 * α * m < α ^ 2 := by nlinarith [mul_pos hα hm0]
  have hs0 : 0 < Real.sqrt (α ^ 2 - 4 * α * m) := Real.sqrt_pos.mpr hdisc0
  have hs1 : Real.sqrt (α ^ 2 - 4 * α * m) < α := by
    have hlt := Real.sqrt_lt_sqrt hdisc0.le hdisc1
    simpa only [Real.sqrt_sq hα.le] using hlt
  have hsq : Real.sqrt (α ^ 2 - 4 * α * m) ^ 2 = α ^ 2 - 4 * α * m :=
    Real.sq_sqrt hdisc0.le
  refine ⟨?_, ?_, ?_⟩
  · unfold symTwoDemeRoot
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity)]
    linarith
  · exact (div_lt_one (by positivity)).mpr (by linarith)
  · unfold leSymTwoDemeRhs symTwoDemeRoot
    generalize Real.sqrt (α ^ 2 - 4 * α * m) = s at hsq
    field_simp [hα.ne']
    linear_combination -s * hsq

/-- Source: burger2013_migration_selection, sec. 7. -/
theorem symmetric_two_deme_le_root_unique {α m p : ℝ} (hα : 0 < α)
    (hp0 : 1 / 2 < p) (heq : leSymTwoDemeRhs α m p = 0) :
    p = symTwoDemeRoot α m := by
  unfold leSymTwoDemeRhs at heq
  have h2p : 2 * p - 1 ≠ 0 := by linarith
  have hquad : α * p * (1 - p) - m = 0 := (mul_eq_zero.mp heq).resolve_left h2p
  have hsq : (α * (2 * p - 1)) ^ 2 = α ^ 2 - 4 * α * m := by nlinarith
  have hpos : 0 ≤ α * (2 * p - 1) := by nlinarith
  have hrt : Real.sqrt (α ^ 2 - 4 * α * m) = α * (2 * p - 1) := by
    rw [← hsq, Real.sqrt_sq hpos]
  unfold symTwoDemeRoot
  rw [hrt]
  field_simp [hα.ne']
  ring

/-- Source: burger2013_migration_selection, sec. 7. -/
theorem symmetric_two_deme_le_maintenance_iff {α m : ℝ} (hα : 0 < α) :
    (∃ p : ℝ, 1 / 2 < p ∧ p < 1 ∧ leSymTwoDemeRhs α m p = 0) ↔
    0 < m ∧ m < α / 4 := by
  constructor
  · rintro ⟨p, hp0, hp1, heq⟩
    unfold leSymTwoDemeRhs at heq
    have h2p : 2 * p - 1 ≠ 0 := by linarith
    have hm_eq : m = α * p * (1 - p) := by
      have h := (mul_eq_zero.mp heq).resolve_left h2p
      linarith
    have hp_pos : 0 < p := by linarith
    have h1mp : 0 < 1 - p := by linarith
    have hm0 : 0 < m := by
      rw [hm_eq]
      positivity
    have hsq : 0 < (p - 1 / 2) ^ 2 := sq_pos_of_pos (by linarith)
    exact ⟨hm0, by nlinarith⟩
  · rintro ⟨hm0, hm1⟩
    exact ⟨symTwoDemeRoot α m, symTwoDemeRoot_mem_and_eq hα hm0 hm1⟩

end Rhone.Dynamics.DobzhanskyMuller
