/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.FinChain
public import Rhone.MarkovChain.JumpProcesses.GeometricHoldingLimit
public import Mathlib.Algebra.BigOperators.Fin

/-! # Finite Mendelian pair kernels conditional on a diploid pedigree -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

noncomputable section

open Finset Matrix Rhone.MarkovChain

abbrev GeneSlot (I : Type*) := I × Fin 2
abbrev GenePair (I : Type*) := GeneSlot I × GeneSlot I
abbrev PedigreeLayer (I : Type*) := GeneSlot I → I

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Source: diamantidis_fan_birkner_wakeley2024. -/
def mendelPairStep (P : PedigreeLayer I) (x : GenePair I) (c : Fin 2 × Fin 2) : GenePair I :=
  ((P x.1, c.1), (P x.2, if x.1 = x.2 then c.1 else c.2))

/-- Source: diamantidis_fan_birkner_wakeley2024. -/
def mendelPairChain (P : PedigreeLayer I) : FinChain (GenePair I) where
  P := Matrix.of fun x y => ∑ c : Fin 2 × Fin 2, if mendelPairStep P x c = y then 1 / 4 else 0
  nonneg := by
    intro x y
    change 0 ≤ ∑ c : Fin 2 × Fin 2, if mendelPairStep P x c = y then (1 : ℝ) / 4 else 0
    apply sum_nonneg
    intro c _
    split_ifs <;> norm_num
  row_sum := by
    intro x
    change (∑ y : GenePair I, ∑ c : Fin 2 × Fin 2,
      if mendelPairStep P x c = y then (1 : ℝ) / 4 else 0) = 1
    rw [sum_comm]
    simp [Fintype.card_prod, Fintype.card_fin]

/-- Source: diamantidis_fan_birkner_wakeley2024. -/
def pairSurvives (x : GenePair I) : ℝ := if x.1 = x.2 then 0 else 1

/-- Source: diamantidis_fan_birkner_wakeley2024. -/
theorem mendelPairChain_expect_eq_coinAverage (P : PedigreeLayer I)
    (f : GenePair I → ℝ) (x : GenePair I) :
    (mendelPairChain P).expect f x =
      (1 / 4 : ℝ) * ∑ c : Fin 2 × Fin 2, f (mendelPairStep P x c) := by
  rw [FinChain.expect_apply]
  change (∑ y : GenePair I, (∑ c : Fin 2 × Fin 2,
    if mendelPairStep P x c = y then (1 : ℝ) / 4 else 0) * f y) = _
  simp_rw [sum_mul, ite_mul, zero_mul]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun c _ => by simp

/-- Source: diamantidis_fan_birkner_wakeley2024. -/
theorem mendelPairChain_expect_survives (P : PedigreeLayer I) (x : GenePair I) :
    (mendelPairChain P).expect pairSurvives x =
      if x.1 = x.2 then 0 else if P x.1 = P x.2 then 1 / 2 else 1 := by
  rw [mendelPairChain_expect_eq_coinAverage]
  by_cases hx : x.1 = x.2
  · simp [pairSurvives, mendelPairStep, hx]
  by_cases hp : P x.1 = P x.2
  · simp only [pairSurvives, mendelPairStep, hx, hp, ↓reduceIte, Prod.mk.injEq, true_and,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  · simp [pairSurvives, mendelPairStep, hx, hp, Fintype.card_prod, Fintype.card_fin]

/-- Source: diamantidis_fan_birkner_wakeley2024, eq. (16). -/
def pedigreePairSteps (G : ℕ → PedigreeLayer I) (start : ℕ) : ℕ → Matrix (GenePair I) (GenePair I) ℝ
  | 0 => 1
  | t + 1 => (mendelPairChain (G start)).P * pedigreePairSteps G (start + 1) t

/-- Source: diamantidis_fan_birkner_wakeley2024, eq. (16). -/
def pedigreePairSurvival (G : ℕ → PedigreeLayer I) (start t : ℕ) (x : GenePair I) : ℝ :=
  (pedigreePairSteps G start t *ᵥ pairSurvives) x

/-- Source: diamantidis_fan_birkner_wakeley2024, eq. (16). -/
def segregationAverage (G : ℕ → PedigreeLayer I) (f : GenePair I → ℝ)
    (start : ℕ) : ℕ → GenePair I → ℝ
  | 0, x => f x
  | t + 1, x => (1 / 4 : ℝ) * ∑ c : Fin 2 × Fin 2,
      segregationAverage G f (start + 1) t (mendelPairStep (G start) x c)

/-- Source: diamantidis_fan_birkner_wakeley2024, eq. (16). -/
theorem pedigreePairSteps_mulVec_eq_segregationAverage
    (G : ℕ → PedigreeLayer I) (f : GenePair I → ℝ) (start t : ℕ) :
    pedigreePairSteps G start t *ᵥ f = segregationAverage G f start t := by
  induction t generalizing start with
  | zero => simp [pedigreePairSteps, segregationAverage]
  | succ t ih =>
    ext x
    rw [pedigreePairSteps, ← mulVec_mulVec, ih]
    exact mendelPairChain_expect_eq_coinAverage _ _ _

/-- Source: diamantidis_fan_birkner_wakeley2024, eq. (16). -/
theorem pedigreePairSurvival_eq_segregationAverage
    (G : ℕ → PedigreeLayer I) (start t : ℕ) (x : GenePair I) :
    pedigreePairSurvival G start t x = segregationAverage G pairSurvives start t x :=
  congrFun (pedigreePairSteps_mulVec_eq_segregationAverage G pairSurvives start t) x

/-- Source: diamantidis_fan_birkner_wakeley2024, eq. (16). -/
theorem pedigreePairSurvival_succ (G : ℕ → PedigreeLayer I) (start t : ℕ) (x : GenePair I) :
    pedigreePairSurvival G start (t + 1) x =
      (1 / 4 : ℝ) * ∑ c : Fin 2 × Fin 2,
        pedigreePairSurvival G (start + 1) t (mendelPairStep (G start) x c) := by
  simp only [pedigreePairSurvival_eq_segregationAverage, segregationAverage]

/-- Source: diamantidis_fan_birkner_wakeley2024, eq. (16). -/
theorem pedigreePairSurvival_of_equal (G : ℕ → PedigreeLayer I) (start t : ℕ)
    (x : GenePair I) (h : x.1 = x.2) : pedigreePairSurvival G start t x = 0 := by
  induction t generalizing start x with
  | zero => simp [pedigreePairSurvival_eq_segregationAverage, segregationAverage, pairSurvives, h]
  | succ t ih =>
    rw [pedigreePairSurvival_succ]
    rw [sum_eq_zero (fun c _ => ih _ _ (by simp [mendelPairStep, h])), mul_zero]

/-- Source: diamantidis_fan_birkner_wakeley2024. -/
def uniformAverage {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card A : ℝ)

private theorem uniformAverage_comp_equiv {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (f : B → ℝ) : uniformAverage (fun a => f (e a)) = uniformAverage f := by
  rw [uniformAverage, uniformAverage, Fintype.card_congr e, Equiv.sum_comp e]

private theorem uniformAverage_prod {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B → ℝ) :
    uniformAverage (fun p : A × B => f p.1 p.2) =
      uniformAverage (fun a => uniformAverage (f a)) := by
  simp only [uniformAverage, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  rw [← sum_div, div_div, mul_comm (Fintype.card B : ℝ)]

private theorem uniformAverage_const {A : Type*} [Fintype A] [Nonempty A] (c : ℝ) :
    uniformAverage (fun _ : A => c) = c := by
  have hc : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [uniformAverage, sum_const, card_univ, nsmul_eq_mul]
  field_simp

private theorem uniformAverage_eval {S A : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [Nonempty A] (i : S) (f : A → ℝ) :
    uniformAverage (fun P : S → A => f (P i)) = uniformAverage f := by
  let e := Equiv.funSplitAt i A
  rw [← uniformAverage_comp_equiv e.symm (fun P : S → A => f (P i))]
  have h (p : A × ({j : S // j ≠ i} → A)) : e.symm p i = p.1 := by
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
  have he : (fun p => f (e.symm p i)) = (fun p => f p.1) := by
    funext p
    rw [h]
  rw [he, uniformAverage_prod (fun a (_ : {j : S // j ≠ i} → A) => f a)]
  simp only [uniformAverage_const]

/-- Source: diamantidis_fan_birkner_wakeley2024. -/
theorem uniformAverage_eval_pair {S A : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [Nonempty A] {i j : S} (hji : j ≠ i) (f : A → A → ℝ) :
    uniformAverage (fun P : S → A => f (P i) (P j)) =
      uniformAverage (fun a => uniformAverage (f a)) := by
  let e := Equiv.funSplitAt i A
  rw [← uniformAverage_comp_equiv e.symm (fun P : S → A => f (P i) (P j))]
  have hi (p : A × ({k : S // k ≠ i} → A)) : e.symm p i = p.1 := by
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
  have hj (p : A × ({k : S // k ≠ i} → A)) :
      e.symm p j = p.2 ⟨j, hji⟩ := by
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hji]
  have he : (fun p => f (e.symm p i) (e.symm p j)) = (fun p => f p.1 (p.2 ⟨j, hji⟩)) := by
    funext p
    rw [hi, hj]
  rw [he, uniformAverage_prod (fun a (q : {k : S // k ≠ i} → A) => f a (q ⟨j, hji⟩))]
  simp only [uniformAverage_eval]

private theorem uniformAverage_nonneg {A : Type*} [Fintype A] (f : A → ℝ)
    (hf : ∀ a, 0 ≤ f a) : 0 ≤ uniformAverage f :=
  div_nonneg (sum_nonneg fun a _ => hf a) (Nat.cast_nonneg _)

private theorem sum_uniformAverage_comm {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B → ℝ) :
    (∑ a, uniformAverage (f a)) = uniformAverage (fun b => ∑ a, f a b) := by
  unfold uniformAverage
  rw [← sum_div, sum_comm]

private theorem uniformAverage_mul_const {A : Type*} [Fintype A] (f : A → ℝ) (r : ℝ) :
    uniformAverage (fun a => f a * r) = uniformAverage f * r := by
  rw [uniformAverage, uniformAverage, ← sum_mul]
  ring

variable [Nonempty I]

/-- Source: diamantidis_fan_birkner_wakeley2024. -/
def annealedMendelPairChain : FinChain (GenePair I) where
  P := Matrix.of fun x y => uniformAverage fun P : PedigreeLayer I => (mendelPairChain P).P x y
  nonneg := by
    intro x y
    exact uniformAverage_nonneg _ fun P => (mendelPairChain P).nonneg x y
  row_sum := by
    intro x
    change ∑ y, uniformAverage (fun P : PedigreeLayer I => (mendelPairChain P).P x y) = 1
    rw [sum_uniformAverage_comm]
    simp only [FinChain.row_sum, uniformAverage_const]

/-- Source: diamantidis_fan_birkner_wakeley2024. -/
theorem annealedMendelPairChain_expect (f : GenePair I → ℝ) (x : GenePair I) :
    annealedMendelPairChain.expect f x =
      uniformAverage fun P : PedigreeLayer I => (mendelPairChain P).expect f x := by
  simp only [FinChain.expect_apply, annealedMendelPairChain, Matrix.of_apply]
  simp_rw [← uniformAverage_mul_const, sum_uniformAverage_comm]

private theorem uniformAverage_pair_survival_parent_eq (i : I) :
    uniformAverage (fun j : I => if i = j then (1 : ℝ) / 2 else 1) =
      1 - 1 / (2 * (Fintype.card I : ℝ)) := by
  have h (j : I) :
      (if i = j then (1 : ℝ) / 2 else 1) = 1 - if i = j then (1 : ℝ) / 2 else 0 := by
    split_ifs <;> norm_num
  simp only [uniformAverage, h, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    mul_one, sum_ite_eq, mem_univ, ↓reduceIte]
  have hm : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- Source: diamantidis_fan_birkner_wakeley2024, eq. (5). -/
theorem annealedMendelPairChain_expect_survives :
    annealedMendelPairChain.expect (pairSurvives (I := I)) =
      (1 - 1 / (2 * (Fintype.card I : ℝ))) • pairSurvives := by
  ext x
  rw [annealedMendelPairChain_expect]
  simp_rw [mendelPairChain_expect_survives]
  by_cases h : x.1 = x.2
  · simp [h, pairSurvives, uniformAverage_const]
  simp only [h, ↓reduceIte, Pi.smul_apply, smul_eq_mul, pairSurvives, mul_one]
  rw [uniformAverage_eval_pair (Ne.symm h) (fun i j => if i = j then (1 : ℝ) / 2 else 1)]
  simp only [uniformAverage_pair_survival_parent_eq, uniformAverage_const]

/-- Source: diamantidis_fan_birkner_wakeley2024, eq. (5). -/
theorem annealedMendelPairChain_expectN_survives (t : ℕ) :
    annealedMendelPairChain.expectN t (pairSurvives (I := I)) =
      (1 - 1 / (2 * (Fintype.card I : ℝ))) ^ t • pairSurvives := by
  induction t with
  | zero => simp only [FinChain.expectN_zero, pow_zero, one_smul]
  | succ t ih =>
    rw [FinChain.expectN_succ', annealedMendelPairChain_expect_survives, FinChain.expectN_smul,
      ih, smul_smul, pow_succ']

omit [Fintype I] [Nonempty I] in
private theorem segregationAverage_shift (G : ℕ → PedigreeLayer I)
    (f : GenePair I → ℝ) (start t : ℕ) :
    segregationAverage (fun g => G (g + 1)) f start t =
      segregationAverage G f (start + 1) t := by
  induction t generalizing start with
  | zero => rfl
  | succ t ih =>
    ext x
    simp only [segregationAverage, ih]

private theorem uniformAverage_const_mul {A : Type*} [Fintype A] (f : A → ℝ) (r : ℝ) :
    uniformAverage (fun a => r * f a) = r * uniformAverage f := by
  simpa only [mul_comm r] using uniformAverage_mul_const f r

/-- Source: diamantidis_fan_birkner_wakeley2024, eq. (5), (16). -/
def extendPedigree {t : ℕ} (G : Fin t → PedigreeLayer I) (j : ℕ) : PedigreeLayer I :=
  if hj : j < t then G ⟨j, hj⟩ else fun _ => Classical.choice ‹Nonempty I›

omit [Fintype I] [DecidableEq I] in
private theorem extendPedigree_cons_head {t : ℕ} (h : PedigreeLayer I)
    (G : Fin t → PedigreeLayer I) :
    extendPedigree (Fin.cons h G) 0 = h := by
  simp [extendPedigree]

omit [Fintype I] [DecidableEq I] in
private theorem extendPedigree_cons_tail {t : ℕ} (h : PedigreeLayer I)
    (G : Fin t → PedigreeLayer I) :
    (fun j => extendPedigree (Fin.cons h G) (j + 1)) = extendPedigree G := by
  funext j
  unfold extendPedigree
  by_cases hj : j < t
  · rw [dite_eq_left (by omega : j + 1 < t + 1), dite_eq_left hj]
    change Fin.cons (α := fun _ => PedigreeLayer I) h G (Fin.succ ⟨j, hj⟩) = G ⟨j, hj⟩
    rw [Fin.cons_succ]
  · rw [dite_eq_right (by omega : ¬j + 1 < t + 1), dite_eq_right hj]

/-- Source: diamantidis_fan_birkner_wakeley2024, eq. (5), (16). -/
theorem uniform_average_pedigreePairSurvival (t : ℕ) (x : GenePair I) :
    uniformAverage (fun G : Fin t → PedigreeLayer I =>
      pedigreePairSurvival (extendPedigree G) 0 t x) =
      annealedMendelPairChain.expectN t pairSurvives x := by
  induction t generalizing x with
  | zero =>
    simp only [pedigreePairSurvival_eq_segregationAverage, segregationAverage,
      uniformAverage_const, FinChain.expectN_zero]
  | succ t ih =>
    let e := Fin.consEquiv (fun _ : Fin (t + 1) => PedigreeLayer I)
    rw [← uniformAverage_comp_equiv e
      (fun G : Fin (t + 1) → PedigreeLayer I =>
        pedigreePairSurvival (extendPedigree G) 0 (t + 1) x)]
    change (uniformAverage fun p : PedigreeLayer I × (Fin t → PedigreeLayer I) =>
      pedigreePairSurvival (extendPedigree (Fin.cons p.1 p.2)) 0 (t + 1) x) = _
    rw [uniformAverage_prod (fun P G => pedigreePairSurvival
      (extendPedigree (Fin.cons P G)) 0 (t + 1) x)]
    have htail (P : PedigreeLayer I) (G : Fin t → PedigreeLayer I) (y : GenePair I) :
        pedigreePairSurvival (extendPedigree (Fin.cons P G)) 1 t y =
          pedigreePairSurvival (extendPedigree G) 0 t y := by
      simp only [pedigreePairSurvival_eq_segregationAverage]
      have hs := segregationAverage_shift (extendPedigree (Fin.cons P G)) pairSurvives 0 t
      rw [extendPedigree_cons_tail, zero_add] at hs
      exact (congrFun hs y).symm
    have hinner (P : PedigreeLayer I) :
        uniformAverage (fun G : Fin t → PedigreeLayer I =>
          pedigreePairSurvival (extendPedigree (Fin.cons P G)) 0 (t + 1) x) =
          (mendelPairChain P).expect (annealedMendelPairChain.expectN t pairSurvives) x := by
      simp_rw [pedigreePairSurvival_succ, extendPedigree_cons_head, htail]
      rw [uniformAverage_const_mul, ← sum_uniformAverage_comm,
        mendelPairChain_expect_eq_coinAverage]
      simp only [ih]
    simp_rw [hinner]
    rw [← annealedMendelPairChain_expect, FinChain.expectN_succ]

/-- Source: diamantidis_fan_birkner_wakeley2024, eq. (5), (16). -/
theorem uniform_average_pedigreePairSurvival_eq_geometric (t : ℕ) (x : GenePair I)
    (hx : x.1 ≠ x.2) :
    uniformAverage (fun G : Fin t → PedigreeLayer I =>
      pedigreePairSurvival (extendPedigree G) 0 t x) =
      (1 - 1 / (2 * (Fintype.card I : ℝ))) ^ t := by
  rw [uniform_average_pedigreePairSurvival]
  have h := congrFun (annealedMendelPairChain_expectN_survives (I := I) t) x
  simpa only [pairSurvives, ite_eq_right hx, Pi.smul_apply, smul_eq_mul, mul_one] using h

/-- Source: diamantidis_fan_birkner_wakeley2024. -/
def mendelPairStepMask (P : PedigreeLayer I) (x : GenePair I) (M : GeneSlot I → Fin 2) :
    GenePair I := ((P x.1, M x.1), (P x.2, M x.2))

omit [Nonempty I] in
/-- Source: diamantidis_fan_birkner_wakeley2024. -/
theorem mendelPairChain_expect_eq_maskAverage (P : PedigreeLayer I)
    (f : GenePair I → ℝ) (x : GenePair I) :
    (mendelPairChain P).expect f x =
      uniformAverage (fun M : GeneSlot I → Fin 2 => f (mendelPairStepMask P x M)) := by
  rw [mendelPairChain_expect_eq_coinAverage]
  have hcoin :
      (1 / 4 : ℝ) * ∑ c : Fin 2 × Fin 2, f (mendelPairStep P x c) =
        uniformAverage (fun c : Fin 2 × Fin 2 => f (mendelPairStep P x c)) := by
    simp only [uniformAverage, Fintype.card_prod, Fintype.card_fin, div_eq_mul_inv, Nat.cast_mul,
      Nat.cast_ofNat]
    ring
  rw [hcoin]
  by_cases hx : x.1 = x.2
  · let eval : Fin 2 → ℝ := fun c => f ((P x.1, c), (P x.2, c))
    have hmask (M : GeneSlot I → Fin 2) :
        f (mendelPairStepMask P x M) = eval (M x.1) := by
      simp [eval, mendelPairStepMask, hx]
    have htwo (c : Fin 2 × Fin 2) : f (mendelPairStep P x c) = eval c.1 := by
      simp [eval, mendelPairStep, hx]
    simp_rw [hmask, htwo]
    rw [uniformAverage_eval x.1, uniformAverage_prod (fun c (_ : Fin 2) => eval c)]
    simp only [uniformAverage_const]
  let eval : Fin 2 → Fin 2 → ℝ := fun a b => f ((P x.1, a), (P x.2, b))
  have hmask (M : GeneSlot I → Fin 2) :
      f (mendelPairStepMask P x M) = eval (M x.1) (M x.2) := rfl
  have htwo (c : Fin 2 × Fin 2) : f (mendelPairStep P x c) = eval c.1 c.2 := by
    simp [eval, mendelPairStep, hx]
  simp_rw [hmask, htwo]
  rw [uniformAverage_eval_pair (Ne.symm hx) eval, uniformAverage_prod eval]

private theorem pedigree_replica_recursion_error_bound
    (N : ℝ) (hN : 2 ≤ N) (a b : ℕ → ℝ) (ha0 : a 0 = 1) (hb0 : b 0 ≤ 1)
    (ha : ∀ t, a (t + 1) = (1 - 1 / (2 * N)) ^ 2 * a t +
      (1 / (4 * N) - (1 / (2 * N)) ^ 2) * b t)
    (hb : ∀ t, b (t + 1) ≤ (5 / 8 : ℝ) * b t + 6 / N) (t : ℕ) :
    a t - (1 - 1 / (2 * N)) ^ (2 * t) ≤ 2 / (3 * N) + 4 * (t : ℝ) / N ^ 2 := by
  let q : ℝ := (1 - 1 / (2 * N)) ^ 2
  let c : ℝ := 1 / (4 * N) - (1 / (2 * N)) ^ 2
  let r : ℝ := 5 / 8
  have hNpos : 0 < N := by linarith
  have hr0 : 0 ≤ r := by norm_num [r]
  have hr1 : r ≤ 1 := by norm_num [r]
  have hq0 : 0 ≤ q := sq_nonneg _
  have hq1 : q ≤ 1 := by
    have hp0 : 0 ≤ 1 / (2 * N) := by positivity
    have hp1 : 1 / (2 * N) ≤ 1 := div_le_one (by positivity) |>.mpr (by linarith)
    exact pow_le_one₀ (by linarith) (by linarith)
  have hc0 : 0 ≤ c := by
    dsimp [c]
    field_simp
    nlinarith
  have hc1 : c ≤ 1 / (4 * N) := sub_le_self _ (sq_nonneg _)
  have hb' (s : ℕ) : b s ≤ r ^ s + 16 / N := by
    induction s with
    | zero =>
      rw [pow_zero]
      linarith [show (0 : ℝ) ≤ 16 / N by positivity]
    | succ s ih =>
      calc
        b (s + 1) ≤ r * b s + 6 / N := hb s
        _ ≤ r * (r ^ s + 16 / N) + 6 / N :=
          add_le_add (mul_le_mul_of_nonneg_left ih hr0) le_rfl
        _ = r ^ (s + 1) + 16 / N := by rw [pow_succ']; dsimp [r]; ring
  let U (s : ℕ) := (8 / 3 : ℝ) * (1 - r ^ s) + 16 * (s : ℝ) / N
  have hU0 (s : ℕ) : 0 ≤ U s := by
    have hp : r ^ s ≤ 1 := pow_le_one₀ hr0 hr1
    exact add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hp)) (by positivity)
  have hU_succ (s : ℕ) : U (s + 1) = U s + (r ^ s + 16 / N) := by
    dsimp only [U]
    push_cast
    rw [pow_succ']
    dsimp [r]
    ring
  have hadd (s : ℕ) : a s - q ^ s ≤ c * U s := by
    induction s with
    | zero => simp [ha0, U]
    | succ s ih =>
      calc
        _ = q * (a s - q ^ s) + c * b s := by rw [ha, pow_succ']; dsimp [q,c]; ring
        _ ≤ q * (c * U s) + c * (r ^ s + 16 / N) :=
          add_le_add (mul_le_mul_of_nonneg_left ih hq0) (mul_le_mul_of_nonneg_left (hb' s) hc0)
        _ ≤ c * U s + c * (r ^ s + 16 / N) :=
          add_le_add (mul_le_of_le_one_left (mul_nonneg hc0 (hU0 s)) hq1) le_rfl
        _ = c * U (s + 1) := by rw [hU_succ]; ring
  rw [pow_mul]
  calc
    _ ≤ c * U t := hadd t
    _ ≤ (1 / (4 * N)) * U t := mul_le_mul_of_nonneg_right hc1 (hU0 t)
    _ ≤ (1 / (4 * N)) * ((8 / 3 : ℝ) + 16 * (t : ℝ) / N) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp only [U]
      linarith [pow_nonneg hr0 t]
    _ = _ := by field_simp; ring

private theorem uniformAverage_add {A : Type*} [Fintype A] (f g : A → ℝ) :
    uniformAverage (fun a => f a + g a) = uniformAverage f + uniformAverage g := by
  simp only [uniformAverage, sum_add_distrib, add_div]

private theorem uniformAverage_sub {A : Type*} [Fintype A] (f g : A → ℝ) :
    uniformAverage (fun a => f a - g a) = uniformAverage f - uniformAverage g := by
  simp only [uniformAverage, sum_sub_distrib, sub_div]

private theorem uniformAverage_eq_indicator {A : Type*} [Fintype A] [DecidableEq A] (u : A) :
    uniformAverage (fun a : A => if a = u then (1 : ℝ) else 0) =
      1 / (Fintype.card A : ℝ) := by
  simp [uniformAverage]

private def parentCoincides {S A : Type*} [DecidableEq A] (P : S → A) (i j : S) : ℝ :=
  if P i = P j then 1 else 0

private theorem parentCoincides_comm {S A : Type*} [DecidableEq A] (P : S → A) (i j : S) :
    parentCoincides P i j = parentCoincides P j i := by
  simp only [parentCoincides, eq_comm]

private theorem parentCoincides_sq {S A : Type*} [DecidableEq A] (P : S → A) (i j : S) :
    parentCoincides P i j * parentCoincides P i j = parentCoincides P i j := by
  unfold parentCoincides
  split_ifs <;> norm_num

private theorem uniformAverage_parentCoincides {S A : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] [Nonempty A] {i j : S} (hij : i ≠ j) :
    uniformAverage (fun P : S → A => parentCoincides P i j) = 1 / (Fintype.card A : ℝ) := by
  unfold parentCoincides
  rw [uniformAverage_eval_pair (Ne.symm hij) (fun a b : A => if a = b then (1 : ℝ) else 0)]
  have h (a : A) : uniformAverage (fun b : A => if a = b then (1 : ℝ) else 0) =
      1 / (Fintype.card A : ℝ) := by
    simpa only [eq_comm (a := a)] using uniformAverage_eq_indicator a
  simp_rw [h, uniformAverage_const]

private theorem uniformAverage_parentCoincides_mul_of_pivot
    {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] [Nonempty A]
    {i j k l : S} (hji : j ≠ i) (hki : k ≠ i) (hli : l ≠ i) (hkl : k ≠ l) :
    uniformAverage (fun P : S → A => parentCoincides P i j * parentCoincides P k l) =
      (1 / (Fintype.card A : ℝ)) ^ 2 := by
  let R := {s : S // s ≠ i} → A
  let e : R × A ≃ (S → A) := (Equiv.prodComm R A).trans (Equiv.funSplitAt i A).symm
  have hsame (p : R × A) : e p i = p.2 := by
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
  have hother (p : R × A) (s : S) (hs : s ≠ i) : e p s = p.1 ⟨s, hs⟩ := by
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hs]
  let J : {s : S // s ≠ i} := ⟨j, hji⟩
  let K : {s : S // s ≠ i} := ⟨k, hki⟩
  let L : {s : S // s ≠ i} := ⟨l, hli⟩
  have hKL : K ≠ L := fun h => hkl (congrArg Subtype.val h)
  let f (Q : R) (u : A) : ℝ :=
    (if u = Q J then 1 else 0) * parentCoincides Q K L
  rw [← uniformAverage_comp_equiv e
    (fun P : S → A => parentCoincides P i j * parentCoincides P k l)]
  have hf : (fun p : R × A => parentCoincides (e p) i j * parentCoincides (e p) k l) =
      fun p : R × A => f p.1 p.2 := by
    funext p
    simp only [parentCoincides, hsame, hother p j hji, hother p k hki, hother p l hli, f,
      J, K, L]
  rw [hf, uniformAverage_prod]
  have havg (Q : R) : uniformAverage (f Q) =
      (1 / (Fintype.card A : ℝ)) * parentCoincides Q K L := by
    unfold f
    rw [uniformAverage_mul_const, uniformAverage_eq_indicator]
  simp_rw [havg]
  rw [uniformAverage_const_mul, uniformAverage_parentCoincides hKL, pow_two]

private theorem uniformAverage_parentCoincides_mul
    {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] [Nonempty A]
    {i j k l : S} (hij : i ≠ j) (hkl : k ≠ l)
    (hpair : ¬((i = k ∧ j = l) ∨ (i = l ∧ j = k))) :
    uniformAverage (fun P : S → A => parentCoincides P i j * parentCoincides P k l) =
      (1 / (Fintype.card A : ℝ)) ^ 2 := by
  by_cases h₁ : i ≠ k ∧ i ≠ l
  · exact uniformAverage_parentCoincides_mul_of_pivot (Ne.symm hij) (Ne.symm h₁.1)
      (Ne.symm h₁.2) hkl
  have h₂ : j ≠ k ∧ j ≠ l := by
    by_cases hik : i = k
    · subst k
      exact ⟨Ne.symm hij, fun h => hpair (Or.inl ⟨rfl, h⟩)⟩
    · have hil : i = l := by by_contra h; exact h₁ ⟨hik, h⟩
      subst l
      exact ⟨fun h => hpair (Or.inr ⟨rfl, h⟩), Ne.symm hij⟩
  simp_rw [parentCoincides_comm (i := i) (j := j)]
  exact uniformAverage_parentCoincides_mul_of_pivot hij (Ne.symm h₂.1) (Ne.symm h₂.2) hkl

/-- Source: diamantidis_fan_birkner_wakeley2024, eq. (22)–(37). -/
def replicaDoubleOverlap (x y : GenePair I) : Prop :=
  (x.1 = y.1 ∧ x.2 = y.2) ∨ (x.1 = y.2 ∧ x.2 = y.1)

instance (x y : GenePair I) : Decidable (replicaDoubleOverlap x y) :=
  inferInstanceAs (Decidable ((x.1 = y.1 ∧ x.2 = y.2) ∨ (x.1 = y.2 ∧ x.2 = y.1)))

/-- Source: diamantidis_fan_birkner_wakeley2024, eq. (22)–(37). -/
theorem uniformAverage_jointMendelianSurvival (x y : GenePair I) :
    uniformAverage (fun P : PedigreeLayer I => (mendelPairChain P).expect pairSurvives x *
      (mendelPairChain P).expect pairSurvives y) =
      (1 - 1 / (2 * (Fintype.card I : ℝ))) ^ 2 * (pairSurvives x * pairSurvives y) +
        (if replicaDoubleOverlap x y then
          (1 / (4 * (Fintype.card I : ℝ)) - (1 / (2 * (Fintype.card I : ℝ))) ^ 2) *
            (pairSurvives x * pairSurvives y) else 0) := by
  by_cases hx : x.1 = x.2
  · simp only [mendelPairChain_expect_survives, hx, ↓reduceIte, zero_mul, uniformAverage_const,
      pairSurvives]
    split_ifs <;> ring
  by_cases hy : y.1 = y.2
  · simp only [mendelPairChain_expect_survives, hy, ↓reduceIte, mul_zero, uniformAverage_const,
      pairSurvives]
    split_ifs <;> ring
  have h₁ (P : PedigreeLayer I) :
      (mendelPairChain P).expect pairSurvives x = 1 - (1 / 2 : ℝ) * parentCoincides P x.1 x.2 := by
    simp only [mendelPairChain_expect_survives, hx, ↓reduceIte, parentCoincides]
    split_ifs <;> norm_num
  have h₂ (P : PedigreeLayer I) :
      (mendelPairChain P).expect pairSurvives y = 1 - (1 / 2 : ℝ) * parentCoincides P y.1 y.2 := by
    simp only [mendelPairChain_expect_survives, hy, ↓reduceIte, parentCoincides]
    split_ifs <;> norm_num
  have hcalc (u v : ℝ) :
      (1 - (1 / 2 : ℝ) * u) * (1 - (1 / 2 : ℝ) * v) =
        1 - (1 / 2 : ℝ) * u - (1 / 2 : ℝ) * v + (1 / 4 : ℝ) * (u * v) := by ring
  simp_rw [h₁, h₂, hcalc, uniformAverage_add, uniformAverage_sub, uniformAverage_const_mul,
    uniformAverage_const, uniformAverage_parentCoincides hx, uniformAverage_parentCoincides hy]
  simp only [pairSurvives, hx, hy, ↓reduceIte, mul_one]
  by_cases hb : replicaDoubleOverlap x y
  · have he (P : PedigreeLayer I) : parentCoincides P y.1 y.2 = parentCoincides P x.1 x.2 := by
      rcases hb with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [h₁, h₂]
      · rw [h₁, h₂, parentCoincides_comm]
    simp_rw [he, parentCoincides_sq, uniformAverage_parentCoincides hx]
    rw [ite_eq_left hb]
    ring
  · rw [ite_eq_right hb, uniformAverage_parentCoincides_mul hx hy hb]
    ring

private def doubleAlive (x y : GenePair I) : ℝ :=
  if x.1 ≠ x.2 ∧ y.1 ≠ y.2 ∧ replicaDoubleOverlap x y then 1 else 0

private def crossCoincides (P : PedigreeLayer I) (u v : GeneSlot I) : ℝ :=
  if u = v then 0 else parentCoincides P u v

omit [Fintype I] [Nonempty I] in
private theorem doubleAlive_nonneg (x y : GenePair I) : 0 ≤ doubleAlive x y := by
  unfold doubleAlive
  split_ifs <;> norm_num

omit [Fintype I] [Nonempty I] in
private theorem doubleAlive_le_one (x y : GenePair I) : doubleAlive x y ≤ 1 := by
  unfold doubleAlive
  split_ifs <;> norm_num

omit [Fintype I] [Nonempty I] in
private theorem crossCoincides_nonneg (P : PedigreeLayer I) (u v : GeneSlot I) :
    0 ≤ crossCoincides P u v := by
  unfold crossCoincides parentCoincides
  split_ifs <;> norm_num

omit [Fintype I] [Nonempty I] in
private theorem crossCoincides_of_eq (P : PedigreeLayer I) {u v : GeneSlot I}
    (huv : u ≠ v) (h : P u = P v) : crossCoincides P u v = 1 := by
  simp [crossCoincides, parentCoincides, huv, h]

private theorem uniformAverage_crossCoincides_le (u v : GeneSlot I) :
    uniformAverage (fun P : PedigreeLayer I => crossCoincides P u v) ≤
      1 / (Fintype.card I : ℝ) := by
  by_cases h : u = v
  · simp only [crossCoincides, h, ↓reduceIte, uniformAverage_const]
    positivity
  · simp only [crossCoincides, h, ↓reduceIte, uniformAverage_parentCoincides h, le_refl]

private theorem uniformAverage_mono {A : Type*} [Fintype A] (f g : A → ℝ)
    (hfg : ∀ a, f a ≤ g a) : uniformAverage f ≤ uniformAverage g :=
  div_le_div_of_nonneg_right (sum_le_sum fun a _ => hfg a) (Nat.cast_nonneg _)

private theorem uniformAverage_le_const {A : Type*} [Fintype A] [Nonempty A]
    (f : A → ℝ) (c : ℝ) (hf : ∀ a, f a ≤ c) : uniformAverage f ≤ c := by
  simpa only [uniformAverage_const] using uniformAverage_mono f (fun _ => c) hf

omit [Fintype I] [Nonempty I] in
private theorem doubleAlive_step_le_cross
    (P : PedigreeLayer I) (x y : GenePair I) (hc : ¬replicaDoubleOverlap x y)
    (c d : Fin 2 × Fin 2) :
    doubleAlive (mendelPairStep P x c) (mendelPairStep P y d) ≤
      crossCoincides P x.1 y.1 + crossCoincides P x.1 y.2 +
        crossCoincides P x.2 y.1 + crossCoincides P x.2 y.2 := by
  have H11 := crossCoincides_nonneg P x.1 y.1
  have H12 := crossCoincides_nonneg P x.1 y.2
  have H21 := crossCoincides_nonneg P x.2 y.1
  have H22 := crossCoincides_nonneg P x.2 y.2
  unfold doubleAlive
  split_ifs with H
  · rcases H.2.2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · by_cases h : x.1 = y.1
      · have H' := crossCoincides_of_eq P (fun hh => hc (Or.inl ⟨h, hh⟩)) (congrArg Prod.fst h₂)
        linarith
      · have H' := crossCoincides_of_eq P h (congrArg Prod.fst h₁)
        linarith
    · by_cases h : x.1 = y.2
      · have H' := crossCoincides_of_eq P (fun hh => hc (Or.inr ⟨h, hh⟩)) (congrArg Prod.fst h₂)
        linarith
      · have H' := crossCoincides_of_eq P h (congrArg Prod.fst h₁)
        linarith
  · linarith

omit [Fintype I] [Nonempty I] in
private theorem doubleAlive_same_sources (P : PedigreeLayer I)
    (x : GenePair I) (hp : P x.1 ≠ P x.2) (c d : Fin 2 × Fin 2) :
    doubleAlive (mendelPairStep P x c) (mendelPairStep P x d) =
      if c = d then 1 else 0 := by
  have hx : x.1 ≠ x.2 := fun h => hp (congrArg P h)
  simp [doubleAlive, replicaDoubleOverlap, mendelPairStep, hx, hp, Prod.ext_iff]

omit [Fintype I] [Nonempty I] in
private theorem doubleAlive_swapped_sources (P : PedigreeLayer I)
    (x : GenePair I) (hp : P x.1 ≠ P x.2) (c d : Fin 2 × Fin 2) :
    doubleAlive (mendelPairStep P x c) (mendelPairStep P x.swap d) =
      if d = c.swap then 1 else 0 := by
  have hx : x.1 ≠ x.2 := fun h => hp (congrArg P h)
  simp [doubleAlive, replicaDoubleOverlap, mendelPairStep, hx, Ne.symm hx, hp,
    Prod.ext_iff, eq_comm, and_comm]

omit [Fintype I] [Nonempty I] in
private theorem doubleAlive_coinAverage_of_parent_ne (P : PedigreeLayer I)
    (x y : GenePair I) (hb : replicaDoubleOverlap x y) (hp : P x.1 ≠ P x.2) :
    uniformAverage (fun c : Fin 2 × Fin 2 => uniformAverage (fun d : Fin 2 × Fin 2 =>
      doubleAlive (mendelPairStep P x c) (mendelPairStep P y d))) = 1 / 4 := by
  rcases hb with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · obtain rfl : x = y := Prod.ext h₁ h₂
    simp_rw [doubleAlive_same_sources P x hp]
    have h (c : Fin 2 × Fin 2) :
        uniformAverage (fun d : Fin 2 × Fin 2 => if c = d then (1 : ℝ) else 0) = 1 / 4 := by
      simpa [eq_comm (a := c), Fintype.card_prod, Fintype.card_fin] using
        uniformAverage_eq_indicator c
    simp_rw [h, uniformAverage_const]
  · have he : y = x.swap := Prod.ext h₂.symm h₁.symm
    rw [he]
    simp_rw [doubleAlive_swapped_sources P x hp, uniformAverage_eq_indicator, uniformAverage_const]
    norm_num [Fintype.card_prod, Fintype.card_fin]

private def replicaOverlapStep (x y : GenePair I) : ℝ :=
  uniformAverage fun P : PedigreeLayer I =>
    uniformAverage fun c : Fin 2 × Fin 2 =>
      uniformAverage fun d : Fin 2 × Fin 2 =>
        doubleAlive (mendelPairStep P x c) (mendelPairStep P y d)

private theorem replicaOverlapStep_le_of_not_double (x y : GenePair I)
    (hb : ¬replicaDoubleOverlap x y) :
    replicaOverlapStep x y ≤ 4 / (Fintype.card I : ℝ) := by
  calc
    _ ≤ uniformAverage (fun P : PedigreeLayer I =>
      crossCoincides P x.1 y.1 + crossCoincides P x.1 y.2 +
        crossCoincides P x.2 y.1 + crossCoincides P x.2 y.2) := by
      apply uniformAverage_mono
      intro P
      apply uniformAverage_le_const
      intro c
      exact uniformAverage_le_const _ _ (doubleAlive_step_le_cross P x y hb c)
    _ ≤ _ := by
      simp only [uniformAverage_add]
      rw [show (4 : ℝ) / (Fintype.card I : ℝ) = 4 * (1 / (Fintype.card I : ℝ)) by ring]
      linarith [uniformAverage_crossCoincides_le x.1 y.1,
        uniformAverage_crossCoincides_le x.1 y.2, uniformAverage_crossCoincides_le x.2 y.1,
        uniformAverage_crossCoincides_le x.2 y.2]

private theorem replicaOverlapStep_le_of_double (x y : GenePair I)
    (hx : x.1 ≠ x.2) (hb : replicaDoubleOverlap x y) :
    replicaOverlapStep x y ≤ 1 / 4 + (3 / 4 : ℝ) / (Fintype.card I : ℝ) := by
  calc
    _ ≤ uniformAverage (fun P : PedigreeLayer I =>
      (1 / 4 : ℝ) + (3 / 4 : ℝ) * parentCoincides P x.1 x.2) := by
      apply uniformAverage_mono
      intro P
      by_cases hp : P x.1 = P x.2
      · have he : 1 / 4 + (3 / 4 : ℝ) * parentCoincides P x.1 x.2 = 1 := by
          norm_num [parentCoincides, hp]
        rw [he]
        apply uniformAverage_le_const
        intro c
        exact uniformAverage_le_const _ _ fun d => doubleAlive_le_one _ _
      · rw [doubleAlive_coinAverage_of_parent_ne P x y hb hp]
        norm_num [parentCoincides, hp]
    _ = _ := by
      rw [uniformAverage_add, uniformAverage_const, uniformAverage_const_mul,
        uniformAverage_parentCoincides hx]
      ring

private def replicaSurvival {S : Type*} (f : S → ℝ) (x : S × S) : ℝ := f x.1 * f x.2

private def productChain {S : Type*} [Fintype S] (C : FinChain S) : FinChain (S × S) where
  P := Matrix.of fun x y => C.P x.1 y.1 * C.P x.2 y.2
  nonneg := fun x y => mul_nonneg (C.nonneg x.1 y.1) (C.nonneg x.2 y.2)
  row_sum := by
    intro x
    change ∑ y : S × S, C.P x.1 y.1 * C.P x.2 y.2 = 1
    simp only [Fintype.sum_prod_type, ← mul_sum, C.row_sum, mul_one]

private theorem productChain_expect {S : Type*} [Fintype S] (C : FinChain S)
    (f : S × S → ℝ) (x : S × S) :
    (productChain C).expect f x =
      C.expect (fun u => C.expect (fun v => f (u, v)) x.2) x.1 := by
  simp only [FinChain.expect_apply, productChain, of_apply, Fintype.sum_prod_type]
  simp_rw [mul_sum, mul_assoc]

private theorem productChain_expect_replicaSurvival {S : Type*} [Fintype S] (C : FinChain S)
    (f : S → ℝ) :
    (productChain C).expect (replicaSurvival f) = replicaSurvival (C.expect f) := by
  ext x
  rw [productChain_expect]
  simp only [FinChain.expect_apply, replicaSurvival]
  calc
    _ = ∑ u : S, (∑ v : S, C.P x.1 u * f u * (C.P x.2 v * f v)) := by
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      ring
    _ = _ := by simp only [← mul_sum, ← sum_mul]

private def uniformChain {A S : Type*} [Fintype A] [Nonempty A] [Fintype S]
    (C : A → FinChain S) : FinChain S where
  P := Matrix.of fun x y => uniformAverage fun a => (C a).P x y
  nonneg := fun x y => uniformAverage_nonneg _ fun a => (C a).nonneg x y
  row_sum := by
    intro x
    change ∑ y, uniformAverage (fun a => (C a).P x y) = 1
    rw [sum_uniformAverage_comm]
    simp only [FinChain.row_sum, uniformAverage_const]

private theorem uniformChain_expect {A S : Type*} [Fintype A] [Nonempty A] [Fintype S]
    (C : A → FinChain S) (f : S → ℝ) (x : S) :
    (uniformChain C).expect f x = uniformAverage (fun a => (C a).expect f x) := by
  simp only [FinChain.expect_apply, uniformChain, Matrix.of_apply]
  simp_rw [← uniformAverage_mul_const, sum_uniformAverage_comm]

private def finiteChainExpectation {A S : Type*} [Fintype S] (C : A → FinChain S)
    (f : S → ℝ) : (t : ℕ) → (Fin t → A) → S → ℝ
  | 0, _ => f
  | t + 1, P => (C (P 0)).expect (finiteChainExpectation C f t (fun j => P j.succ))

private theorem uniformAverage_finiteChainExpectation
    {A S : Type*} [Fintype A] [Nonempty A] [Fintype S] [DecidableEq S]
    (C : A → FinChain S) (f : S → ℝ) (t : ℕ) (x : S) :
    uniformAverage (fun G : Fin t → A => finiteChainExpectation C f t G x) =
      (uniformChain C).expectN t f x := by
  induction t generalizing x with
  | zero => simp only [finiteChainExpectation, uniformAverage_const, FinChain.expectN_zero]
  | succ t ih =>
    let e := Fin.consEquiv (fun _ : Fin (t + 1) => A)
    rw [← uniformAverage_comp_equiv e
      (fun G : Fin (t + 1) → A => finiteChainExpectation C f (t + 1) G x)]
    change uniformAverage (fun p : A × (Fin t → A) =>
      finiteChainExpectation C f (t + 1) (Fin.cons p.1 p.2) x) = _
    rw [uniformAverage_prod (fun a G => finiteChainExpectation C f (t + 1) (Fin.cons a G) x)]
    simp_rw [finiteChainExpectation, Fin.cons_zero, Fin.cons_succ, FinChain.expect_apply,
      ← sum_uniformAverage_comm, uniformAverage_const_mul, ih]
    rw [FinChain.expectN_succ, uniformChain_expect]
    simp only [FinChain.expect_apply, sum_uniformAverage_comm]

private theorem finiteChainExpectation_pedigreePairSurvival {t : ℕ}
    (G : Fin t → PedigreeLayer I) (x : GenePair I) :
    finiteChainExpectation mendelPairChain pairSurvives t G x =
      pedigreePairSurvival (extendPedigree G) 0 t x := by
  induction t generalizing x with
  | zero => simp only [finiteChainExpectation, pedigreePairSurvival_eq_segregationAverage,
      segregationAverage]
  | succ t ih =>
    let R : Fin t → PedigreeLayer I := fun j => G j.succ
    have hg : Fin.cons (G 0) R = G := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp
      · simp [R]
    have htail : (fun g => extendPedigree G (g + 1)) = extendPedigree R := by
      rw [← hg, extendPedigree_cons_tail]
    have hhead : extendPedigree G 0 = G 0 := by
      rw [← hg, extendPedigree_cons_head]
      simp
    have hs := segregationAverage_shift (extendPedigree G) pairSurvives 0 t
    rw [htail, zero_add] at hs
    rw [finiteChainExpectation, pedigreePairSurvival_succ, hhead,
      mendelPairChain_expect_eq_coinAverage]
    congr 1
    apply sum_congr rfl
    intro c _
    rw [show (fun j : Fin t => G j.succ) = R by rfl, ih,
      pedigreePairSurvival_eq_segregationAverage, pedigreePairSurvival_eq_segregationAverage, hs]

private theorem finiteChainExpectation_replica {A S : Type*} [Fintype S]
    (C : A → FinChain S) (f : S → ℝ) (t : ℕ) (G : Fin t → A) :
    finiteChainExpectation (fun a => productChain (C a)) (replicaSurvival f) t G =
      replicaSurvival (finiteChainExpectation C f t G) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [finiteChainExpectation, ih, productChain_expect_replicaSurvival]

private def wrightFisherReplicaChain : FinChain (GenePair I × GenePair I) :=
  uniformChain (fun P : PedigreeLayer I => productChain (mendelPairChain P))

private def aliveReplica : GenePair I × GenePair I → ℝ := replicaSurvival pairSurvives

private def overlapReplica (x : GenePair I × GenePair I) : ℝ := doubleAlive x.1 x.2

private theorem wrightFisherReplicaChain_expect_alive (x : GenePair I × GenePair I) :
    wrightFisherReplicaChain.expect aliveReplica x =
      (1 - 1 / (2 * (Fintype.card I : ℝ))) ^ 2 * aliveReplica x +
      (1 / (4 * (Fintype.card I : ℝ)) - (1 / (2 * (Fintype.card I : ℝ))) ^ 2) *
        overlapReplica x := by
  rw [wrightFisherReplicaChain, uniformChain_expect]
  simp_rw [aliveReplica, productChain_expect_replicaSurvival, replicaSurvival,
    uniformAverage_jointMendelianSurvival]
  unfold overlapReplica doubleAlive pairSurvives
  split_ifs <;> simp_all

private theorem uniformAverage_coins (f : Fin 2 × Fin 2 → ℝ) :
    (1 / 4 : ℝ) * ∑ c, f c = uniformAverage f := by
  simp only [uniformAverage, Fintype.card_prod, Fintype.card_fin, div_eq_mul_inv, Nat.cast_mul,
    Nat.cast_ofNat]
  ring

private theorem wrightFisherReplicaChain_expect_overlap_eq_step (x y : GenePair I) :
    wrightFisherReplicaChain.expect overlapReplica (x, y) = replicaOverlapStep x y := by
  simp_rw [wrightFisherReplicaChain, uniformChain_expect, productChain_expect,
    mendelPairChain_expect_eq_coinAverage, uniformAverage_coins]
  rfl

private theorem wrightFisherReplicaChain_expect_overlap_le
    (hN : 2 ≤ Fintype.card I) (x : GenePair I × GenePair I) :
    wrightFisherReplicaChain.expect overlapReplica x ≤
      (5 / 8 : ℝ) * overlapReplica x + 6 / (Fintype.card I : ℝ) := by
  rw [← (Prod.mk.eta : (x.1, x.2) = x), wrightFisherReplicaChain_expect_overlap_eq_step]
  have hm : (2 : ℝ) ≤ (Fintype.card I : ℝ) := by exact_mod_cast hN
  have hn : 0 < (Fintype.card I : ℝ) := by linarith
  have h0 : 0 ≤ 6 / (Fintype.card I : ℝ) := by positivity
  by_cases hb : replicaDoubleOverlap x.1 x.2
  · by_cases heq : x.1.1 = x.1.2
    · have ho : replicaOverlapStep x.1 x.2 = 0 := by
        unfold replicaOverlapStep
        simp [doubleAlive, mendelPairStep, heq, uniformAverage_const]
      simpa [ho, overlapReplica, doubleAlive, heq] using h0
    · have hy : x.2.1 ≠ x.2.2 := by
        rcases hb with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact fun h => heq (h₁.trans (h.trans h₂.symm))
        · exact fun h => heq (h₁.trans (h.symm.trans h₂.symm))
      have hc : (3 / 4 : ℝ) / (Fintype.card I : ℝ) ≤ 3 / 8 := by
        apply (div_le_iff₀ hn).mpr
        linarith
      have h := replicaOverlapStep_le_of_double x.1 x.2 heq hb
      simp [overlapReplica, doubleAlive, heq, hy, hb]
      linarith
  · have h := replicaOverlapStep_le_of_not_double x.1 x.2 hb
    simpa [overlapReplica, doubleAlive, hb] using
      h.trans (div_le_div_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 6) hn.le)

/-- Source: diamantidis_fan_birkner_wakeley2024, eq. (22)–(37). -/
private theorem uniform_average_pedigreePairSurvival_sq (t : ℕ) (x : GenePair I) :
    uniformAverage (fun G : Fin t → PedigreeLayer I =>
      pedigreePairSurvival (extendPedigree G) 0 t x ^ 2) =
      wrightFisherReplicaChain.expectN t aliveReplica (x, x) := by
  have hG (G : Fin t → PedigreeLayer I) :
      finiteChainExpectation (fun P => productChain (mendelPairChain P)) aliveReplica t G (x, x) =
        pedigreePairSurvival (extendPedigree G) 0 t x ^ 2 := by
    simp only [aliveReplica, finiteChainExpectation_replica, replicaSurvival,
      finiteChainExpectation_pedigreePairSurvival, pow_two]
  simp_rw [← hG]
  exact uniformAverage_finiteChainExpectation _ _ _ _

/-- Source: diamantidis_fan_birkner_wakeley2024, eq. (22)–(37). -/
theorem uniform_average_pedigreePairSurvival_variance_bound
    (hN : 2 ≤ Fintype.card I) (t : ℕ) (x : GenePair I) (hx : x.1 ≠ x.2) :
    uniformAverage (fun G : Fin t → PedigreeLayer I =>
      pedigreePairSurvival (extendPedigree G) 0 t x ^ 2) -
        (1 - 1 / (2 * (Fintype.card I : ℝ))) ^ (2 * t) ≤
      2 / (3 * (Fintype.card I : ℝ)) + 4 * (t : ℝ) / (Fintype.card I : ℝ) ^ 2 := by
  let N : ℝ := Fintype.card I
  let q : ℝ := (1 - 1 / (2 * N)) ^ 2
  let c : ℝ := 1 / (4 * N) - (1 / (2 * N)) ^ 2
  let C : FinChain (GenePair I × GenePair I) := wrightFisherReplicaChain
  let a (s : ℕ) := C.expectN s aliveReplica (x, x)
  let b (s : ℕ) := C.expectN s overlapReplica (x, x)
  have ha0 : a 0 = 1 := by
    simp [a, aliveReplica, replicaSurvival, pairSurvives, hx]
  have hb0 : b 0 ≤ 1 := by
    simp [b, overlapReplica, doubleAlive, replicaDoubleOverlap, hx]
  have halive : C.expect aliveReplica = q • aliveReplica + c • overlapReplica := by
    funext y
    exact wrightFisherReplicaChain_expect_alive y
  have ha (s : ℕ) : a (s + 1) = q * a s + c * b s := by
    simp only [a, b, FinChain.expectN_succ', halive, FinChain.expectN_add_fun,
      FinChain.expectN_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hb (s : ℕ) : b (s + 1) ≤ (5 / 8 : ℝ) * b s + 6 / N := by
    change C.expectN (s + 1) overlapReplica (x, x) ≤ _
    rw [FinChain.expectN_succ']
    have hstep (y : GenePair I × GenePair I) :
        C.expect overlapReplica y ≤
          ((5 / 8 : ℝ) • (overlapReplica (I := I)) +
            (fun _ : GenePair I × GenePair I => 6 / N)) y :=
      wrightFisherReplicaChain_expect_overlap_le hN y
    have h := C.expectN_mono s hstep (x, x)
    simpa only [FinChain.expectN_add_fun, FinChain.expectN_smul, FinChain.expectN_const,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, b] using h
  have h : 2 ≤ N := by
    dsimp [N]
    exact_mod_cast hN
  rw [uniform_average_pedigreePairSurvival_sq]
  exact pedigree_replica_recursion_error_bound N h a b ha0 hb0 ha hb t

private theorem uniformAverage_centered_sq {A : Type*} [Fintype A] [Nonempty A]
    (f : A → ℝ) (m : ℝ) (hm : uniformAverage f = m) :
    uniformAverage (fun a => (f a - m) ^ 2) = uniformAverage (fun a => f a ^ 2) - m ^ 2 := by
  simp_rw [sub_sq, uniformAverage_add, uniformAverage_sub, mul_assoc,
    uniformAverage_const_mul, uniformAverage_mul_const, hm, uniformAverage_const]
  ring

/-- Source: diamantidis_fan_birkner_wakeley2024, eq. (22)–(37). -/
theorem uniform_average_pedigreePairSurvival_deviation_bound
    (hN : 2 ≤ Fintype.card I) (t : ℕ) (x : GenePair I) (hx : x.1 ≠ x.2)
    (ε : ℝ) (hε : 0 < ε) :
    uniformAverage (fun G : Fin t → PedigreeLayer I =>
      if ε ≤ |pedigreePairSurvival (extendPedigree G) 0 t x -
          (1 - 1 / (2 * (Fintype.card I : ℝ))) ^ t| then (1 : ℝ) else 0) ≤
      (2 / (3 * (Fintype.card I : ℝ)) + 4 * (t : ℝ) / (Fintype.card I : ℝ) ^ 2) / ε ^ 2 := by
  let f (G : Fin t → PedigreeLayer I) := pedigreePairSurvival (extendPedigree G) 0 t x
  let m : ℝ := (1 - 1 / (2 * (Fintype.card I : ℝ))) ^ t
  let event (G : Fin t → PedigreeLayer I) : ℝ := if ε ≤ |f G - m| then 1 else 0
  have h : ∀ G, ε ^ 2 * event G ≤ (f G - m) ^ 2 := by
    intro G
    dsimp [event]
    split_ifs with hg
    · rw [mul_one, ← sq_abs (f G - m)]
      exact pow_le_pow_left₀ hε.le hg _
    · simp only [mul_zero, sq_nonneg]
  have havg := uniformAverage_mono _ _ h
  rw [uniformAverage_const_mul, uniformAverage_centered_sq f m
    (uniform_average_pedigreePairSurvival_eq_geometric t x hx)] at havg
  have hm : m ^ 2 = (1 - 1 / (2 * (Fintype.card I : ℝ))) ^ (2 * t) := by
    unfold m
    rw [← pow_mul, Nat.mul_comm]
  rw [hm] at havg
  apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
  change uniformAverage event * ε ^ 2 ≤ _
  rw [mul_comm]
  exact havg.trans (uniform_average_pedigreePairSurvival_variance_bound hN t x hx)

section ScaledLimits

open Filter Topology

private theorem tendsto_mendelian_pair_geometric (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun N : ℕ =>
      (1 - 1 / (2 * ((N + 2 : ℕ) : ℝ))) ^ ⌊s * ((N + 2 : ℕ) : ℝ)⌋₊)
      atTop (𝓝 (Real.exp (-s / 2))) := by
  have hc : ∀ᶠ N : ℕ in atTop, 0 < 1 / ((N + 2 : ℕ) : ℝ) :=
    Filter.Eventually.of_forall fun N => by positivity
  have hc0 : Tendsto (fun N : ℕ => 1 / ((N + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)
  have hq : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 (1 / 2)) := tendsto_const_nhds
  have hrate : -((1 / 2 : ℝ) * s) = -s / 2 := by ring
  rw [← hrate]
  refine (tendsto_geometric_holding_survival hc hc0 hq hs).congr' ?_
  filter_upwards [] with N
  have hbase : 1 / ((N + 2 : ℕ) : ℝ) * (1 / 2) = 1 / (2 * ((N + 2 : ℕ) : ℝ)) := by
    ring
  have htime : s / (1 / ((N + 2 : ℕ) : ℝ)) = s * ((N + 2 : ℕ) : ℝ) := by
    simp only [one_div, div_inv_eq_mul]
  rw [hbase, htime]

/-- Source: diamantidis_fan_birkner_wakeley2024, eq. (22)–(37). -/
theorem tendsto_uniform_average_pedigreePairSurvival_deviation
    (s : ℝ) (hs : 0 ≤ s) (ε : ℝ) (hε : 0 < ε)
    (x : (N : ℕ) → GenePair (Fin (N + 2))) (hx : ∀ N, (x N).1 ≠ (x N).2) :
    Tendsto (fun N : ℕ =>
      let t := ⌊s * ((N + 2 : ℕ) : ℝ)⌋₊
      uniformAverage (fun G : Fin t → PedigreeLayer (Fin (N + 2)) =>
        if ε ≤ |pedigreePairSurvival (extendPedigree G) 0 t (x N) - Real.exp (-s / 2)|
          then (1 : ℝ) else 0)) atTop (𝓝 0) := by
  have hU : Tendsto (fun N : ℕ => ((2 / 3 : ℝ) + 4 * s) *
      (1 / ((N + 2 : ℕ) : ℝ)) / (ε / 2) ^ 2) atTop (𝓝 0) := by
    have hN : Tendsto (fun N : ℕ => 1 / ((N + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)
    simpa only [mul_zero, zero_div] using (hN.const_mul ((2 / 3 : ℝ) + 4 * s)).div_const _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · exact Filter.Eventually.of_forall fun N =>
      uniformAverage_nonneg _ fun G => by split_ifs <;> norm_num
  · have hnear := (Metric.tendsto_nhds.mp (tendsto_mendelian_pair_geometric s hs))
      (ε / 2) (half_pos hε)
    filter_upwards [hnear] with N hnearN
    let M : ℝ := (N + 2 : ℕ)
    let t := ⌊s * M⌋₊
    let m : ℝ := (1 - 1 / (2 * M)) ^ t
    have hN : 0 < M := by dsimp [M]; positivity
    have hN₂ : 2 ≤ Fintype.card (Fin (N + 2)) := by simp
    have ht : (t : ℝ) ≤ s * M := Nat.floor_le (mul_nonneg hs hN.le)
    have hnear' : |m - Real.exp (-s / 2)| < ε / 2 := by
      simpa only [Real.dist_eq] using hnearN
    let f (G : Fin t → PedigreeLayer (Fin (N + 2))) :=
      pedigreePairSurvival (extendPedigree G) 0 t (x N)
    have hmono :
        uniformAverage (fun G => if ε ≤ |f G - Real.exp (-s / 2)| then (1 : ℝ) else 0) ≤
          uniformAverage (fun G => if ε / 2 ≤ |f G - m| then (1 : ℝ) else 0) := by
      apply uniformAverage_mono
      intro G
      by_cases hG : ε ≤ |f G - Real.exp (-s / 2)|
      · have htriangle := abs_sub_le (f G) m (Real.exp (-s / 2))
        have h : ε / 2 ≤ |f G - m| := by linarith
        simp [hG, h]
      · simp [hG, apply_ite (fun r : ℝ => 0 ≤ r), zero_le_one]
    have hbound := uniform_average_pedigreePairSurvival_deviation_bound hN₂ t (x N)
      (hx N) (ε / 2) (half_pos hε)
    have hbound' :
        uniformAverage (fun G => if ε / 2 ≤ |f G - m| then (1 : ℝ) else 0) ≤
          (2 / (3 * M) + 4 * (t : ℝ) / M ^ 2) / (ε / 2) ^ 2 := by
      simpa only [Fintype.card_fin] using hbound
    exact hmono.trans (hbound'.trans (by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      calc
        _ ≤ 2 / (3 * M) + 4 * (s * M) / M ^ 2 :=
          add_le_add_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg M)) _
        _ = _ := by
          change _ = ((2 / 3 : ℝ) + 4 * s) * (1 / M)
          field_simp))

omit [Nonempty I] in
/-- Source: diamantidis_fan_birkner_wakeley2024, eq. (16). -/
theorem pedigreePairSurvival_antitone (G : ℕ → PedigreeLayer I) (start : ℕ) (x : GenePair I) :
    Antitone (fun t => pedigreePairSurvival G start t x) := by
  apply antitone_nat_of_succ_le
  intro t
  induction t generalizing start x with
  | zero =>
    simp only [pedigreePairSurvival_eq_segregationAverage, segregationAverage]
    rw [← mendelPairChain_expect_eq_coinAverage, mendelPairChain_expect_survives]
    by_cases hx : x.1 = x.2
    · simp [pairSurvives, hx]
    · by_cases hp : G start x.1 = G start x.2 <;> norm_num [pairSurvives, hx, hp]
  | succ t ih =>
    rw [pedigreePairSurvival_succ, pedigreePairSurvival_succ G start t]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => ih _ _) (by norm_num)

omit [Nonempty I] in
theorem pedigreePairSurvival_congr_layers
    (G H : ℕ → PedigreeLayer I) (start t : ℕ) (x : GenePair I)
    (h : ∀ j < t, G (start + j) = H (start + j)) :
    pedigreePairSurvival G start t x = pedigreePairSurvival H start t x := by
  induction t generalizing start x with
  | zero => simp only [pedigreePairSurvival_eq_segregationAverage, segregationAverage]
  | succ t ih =>
    have hstart : G start = H start := by simpa using h 0 (by omega)
    rw [pedigreePairSurvival_succ, pedigreePairSurvival_succ, hstart]
    congr 1
    apply sum_congr rfl
    intro c _
    apply ih
    intro j hj
    simpa only [Nat.add_assoc, Nat.add_comm 1 j] using h (j + 1) (by omega)

private theorem uniformAverage_restrictFin {A : Type*} [Fintype A] [Nonempty A]
    {t T : ℕ} (ht : t ≤ T) (f : (Fin t → A) → ℝ) :
    uniformAverage (fun G : Fin T → A => f (fun j => G (Fin.castLE ht j))) =
      uniformAverage f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  let e := ((finSumFinEquiv (m := t) (n := k)).arrowCongr (Equiv.refl A)).symm.trans
    (Equiv.sumArrowEquivProdArrow (Fin t) (Fin k) A)
  have h (G : Fin (t + k) → A) : (e G).1 = fun j => G (Fin.castLE ht j) := by
    funext j
    rfl
  simp_rw [← h]
  rw [uniformAverage_comp_equiv e (fun p => f p.1),
    uniformAverage_prod (fun a (_ : Fin k → A) => f a)]
  simp_rw [uniformAverage_const]

private theorem uniformAverage_pedigreePairSurvival_prefix {t T : ℕ}
    (ht : t ≤ T) (x : GenePair I) (f : ℝ → ℝ) :
    uniformAverage (fun G : Fin T → PedigreeLayer I =>
      f (pedigreePairSurvival (extendPedigree G) 0 t x)) =
    uniformAverage (fun G : Fin t → PedigreeLayer I =>
      f (pedigreePairSurvival (extendPedigree G) 0 t x)) := by
  rw [← uniformAverage_restrictFin ht (fun G => f (pedigreePairSurvival (extendPedigree G) 0 t x))]
  congr 1
  funext G
  congr 1
  apply pedigreePairSurvival_congr_layers
  intro j hj
  simp only [zero_add, extendPedigree, dite_eq_left (Nat.lt_of_lt_of_le hj ht), dite_eq_left hj]
  rfl

private theorem exp_survival_sub_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    Real.exp (-u / 2) - Real.exp (-v / 2) ≤ (v - u) / 2 := by
  have hexp₁ := Real.one_sub_le_exp_neg ((v - u) / 2)
  rw [← neg_div] at hexp₁
  have hnonneg : 0 ≤ 1 - Real.exp (-(v - u) / 2) := by
    rw [sub_nonneg, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hone : Real.exp (-u / 2) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have he : -v / 2 = -u / 2 + (-(v - u) / 2) := by ring
  rw [he, Real.exp_add, ← mul_one_sub]
  exact (mul_le_of_le_one_left hnonneg hone).trans (by linarith)

private theorem geometric_survival_bias {M S s : ℝ} (hM : 1 ≤ M) (hs : 0 ≤ s) (hsS : s ≤ S) :
    |(1 - 1 / (2 * M)) ^ ⌊s * M⌋₊ - Real.exp (-s / 2)| ≤ (S / 4 + 1 / 2) / M := by
  have hMpos : 0 < M := by linarith
  let p : ℝ := 1 / (2 * M)
  let t : ℕ := ⌊s * M⌋₊
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp₁ : p ≤ 1 := by
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * M)).2 (by linarith)
  have h₀ := Real.one_sub_le_exp_neg p
  have h₁ : Real.exp (-p) ≤ (p + 1)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) (Real.add_one_le_exp p)
  have hStep : |(1 - p) - Real.exp (-p)| ≤ p ^ 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr h₀), neg_sub]
    calc
      Real.exp (-p) - (1 - p) ≤ (p + 1)⁻¹ - (1 - p) := sub_le_sub_right h₁ _
      _ = p ^ 2 / (p + 1) := by field_simp; ring
      _ ≤ p ^ 2 := div_le_self (sq_nonneg p) (by linarith)
  have hExpOne : Real.exp (-p) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hPow : |(1 - p) ^ t - (Real.exp (-p)) ^ t| ≤ p ^ 2 * t := by
    have hmax : max |1 - p| |Real.exp (-p)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hp₁), abs_of_pos (Real.exp_pos _)]
      exact max_le (by linarith) hExpOne
    calc
      _ ≤ |1 - p - Real.exp (-p)| * (t : ℝ) *
          max |1 - p| |Real.exp (-p)| ^ (t - 1) := abs_pow_sub_pow_le _ _ _
      _ ≤ |1 - p - Real.exp (-p)| * (t : ℝ) := by
        apply mul_le_of_le_one_right (by positivity)
        exact pow_le_one₀ (by positivity) hmax
      _ ≤ _ := mul_le_mul_of_nonneg_right hStep (Nat.cast_nonneg _)
  have ht : (t : ℝ) ≤ s * M := Nat.floor_le (mul_nonneg hs hMpos.le)
  have ht' : s * M < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hscaled : (t : ℝ) / M ≤ s := (div_le_iff₀ hMpos).mpr ht
  have hscaled' : s - (t : ℝ) / M ≤ 1 / M := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hMpos]
    simpa only [add_comm] using ht'.le
  have he : (Real.exp (-p)) ^ t = Real.exp (-((t : ℝ) / M) / 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [p]
    ring
  have hDisc : |(Real.exp (-p)) ^ t - Real.exp (-s / 2)| ≤ 1 / (2 * M) := by
    rw [he, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
    calc
      _ ≤ (s - (t : ℝ) / M) / 2 := exp_survival_sub_le (by positivity) hscaled
      _ ≤ _ := by linarith [show 1 / M / 2 = 1 / (2 * M) by ring]
  change |(1 - p) ^ t - Real.exp (-s / 2)| ≤ _
  calc
    _ ≤ |(1 - p) ^ t - (Real.exp (-p)) ^ t| +
      |(Real.exp (-p)) ^ t - Real.exp (-s / 2)| := abs_sub_le _ _ _
    _ ≤ p ^ 2 * (t : ℝ) + 1 / (2 * M) := add_le_add hPow hDisc
    _ ≤ p ^ 2 * (S * M) + 1 / (2 * M) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (ht.trans (mul_le_mul_of_nonneg_right hsS hMpos.le)) (sq_nonneg _)) le_rfl
    _ = _ := by dsimp [p]; field_simp; ring

private theorem survival_grid_quantitative (S : ℝ) (hS : 0 ≤ S) (d : ℝ) (hd : 0 < d) :
    ∃ grid : Finset ℝ, grid.card ≤ ⌊S / d⌋₊ + 2 ∧ (∀ u ∈ grid, u ∈ Set.Icc 0 S) ∧
      ∀ (f : ℝ → ℝ) (b : ℝ), Antitone f →
        (∀ u ∈ grid, |f u - Real.exp (-u / 2)| < b) →
        ∀ s ∈ Set.Icc 0 S, |f s - Real.exp (-s / 2)| < b + d / 2 := by
  let point (j : ℕ) := min S ((j : ℝ) * d)
  let grid := (Finset.range (⌊S / d⌋₊ + 2)).image point
  have hpoint (j : ℕ) : point j ∈ Set.Icc 0 S :=
    ⟨le_min hS (mul_nonneg (Nat.cast_nonneg j) hd.le), min_le_left _ _⟩
  refine ⟨grid, Finset.card_image_le.trans (Finset.card_range _).le, ?_, ?_⟩
  · intro u hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    exact hpoint j
  · intro f b hf hgrid s hs
    let j := ⌊s / d⌋₊
    have hj : (j : ℝ) * d ≤ s :=
      (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hs.1 hd.le))
    have hj' : s < ((j : ℝ) + 1) * d :=
      (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (s / d))
    have hcount : j ≤ ⌊S / d⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right hs.2 hd.le)
    have hu : point j ∈ grid := Finset.mem_image.mpr
      ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
    have hv : point (j + 1) ∈ grid := Finset.mem_image.mpr
      ⟨j + 1, Finset.mem_range.mpr (by omega), rfl⟩
    have hju : point j ≤ s := (min_le_right _ _).trans hj
    have hjv : s ≤ point (j + 1) := le_min hs.2 (by push_cast; exact hj'.le)
    have hdistu : s - point j ≤ d := by
      rw [show point j = (j : ℝ) * d from min_eq_right (hj.trans hs.2)]
      linarith [add_mul (j : ℝ) 1 d]
    have hdistv : point (j + 1) - s ≤ d := by
      have hstep : point (j + 1) ≤ ((j : ℝ) + 1) * d := by
        dsimp only [point]
        push_cast
        exact min_le_right _ _
      linarith [add_mul (j : ℝ) 1 d]
    have heu := exp_survival_sub_le (hpoint j).1 hju
    have hev := exp_survival_sub_le hs.1 hjv
    exact abs_lt.mpr ⟨by linarith [hf hjv, (abs_lt.mp (hgrid _ hv)).1],
      by linarith [hf hju, (abs_lt.mp (hgrid _ hu)).2]⟩

private theorem sum_uniformAverage_finset_comm {A B : Type*} [Fintype A]
    (grid : Finset B) (f : B → A → ℝ) :
    (∑ u ∈ grid, uniformAverage (f u)) = uniformAverage (fun G => ∑ u ∈ grid, f u G) := by
  unfold uniformAverage
  rw [← sum_div, sum_comm]

open scoped Classical in
/-- Source: diamantidis_fan_birkner_wakeley2024, eq. (16), eq. (22)–(37). -/
theorem uniform_average_pedigreePairSurvival_compact_deviation_bound
    (hN : 2 ≤ Fintype.card I) (S : ℝ) (hS : 0 ≤ S) (ε : ℝ) (hε : 0 < ε)
    (x : GenePair I) (hx : x.1 ≠ x.2) :
    let M : ℝ := Fintype.card I
    let T := ⌊S * M⌋₊
    uniformAverage (fun G : Fin T → PedigreeLayer I =>
      if ∃ s ∈ Set.Icc 0 S, ε + (S / 4 + 1 / 2) / M ≤
          |pedigreePairSurvival (extendPedigree G) 0 ⌊s * M⌋₊ x - Real.exp (-s / 2)|
        then (1 : ℝ) else 0) ≤
      ((⌊S / ε⌋₊ : ℝ) + 2) * (2 / (3 * M) + 4 * S / M) / (ε / 2) ^ 2 := by
  set M : ℝ := (Fintype.card I : ℝ)
  let time (s : ℝ) : ℕ := ⌊s * M⌋₊
  let bias := (S / 4 + 1 / 2) / M
  let surv (G : Fin (time S) → PedigreeLayer I) (s : ℝ) :=
    pedigreePairSurvival (extendPedigree G) 0 (time s) x
  let mean (u : ℝ) : ℝ := (1 - 1 / (2 * M)) ^ time u
  let bad (u : ℝ) (G : Fin (time S) → PedigreeLayer I) : ℝ :=
    if ε / 2 ≤ |surv G u - mean u| then 1 else 0
  let fail (G : Fin (time S) → PedigreeLayer I) : Prop :=
    ∃ s ∈ Set.Icc (0 : ℝ) S, ε + bias ≤ |surv G s - Real.exp (-s / 2)|
  have hM₂ : 2 ≤ M := by
    dsimp [M]
    exact_mod_cast hN
  have hM : 0 < M := by linarith
  have htime : Monotone time :=
    fun _ _ hab => Nat.floor_mono (mul_le_mul_of_nonneg_right hab hM.le)
  obtain ⟨grid, hcard, hgrid, hcontrol⟩ := survival_grid_quantitative S hS ε hε
  have hpoint (u : ℝ) (hu : u ∈ grid) :
      uniformAverage (bad u) ≤ (2 / (3 * M) + 4 * S / M) / (ε / 2) ^ 2 := by
    have huS := hgrid u hu
    have ht : (time u : ℝ) ≤ S * M :=
      (Nat.floor_le (mul_nonneg huS.1 hM.le)).trans
        (mul_le_mul_of_nonneg_right huS.2 hM.le)
    change uniformAverage (fun G : Fin (time S) → PedigreeLayer I =>
      if ε / 2 ≤ |pedigreePairSurvival (extendPedigree G) 0 (time u) x - mean u|
      then (1 : ℝ) else 0) ≤ _
    rw [uniformAverage_pedigreePairSurvival_prefix (htime huS.2) x
      (fun r => if ε / 2 ≤ |r - mean u| then (1 : ℝ) else 0)]
    refine (uniform_average_pedigreePairSurvival_deviation_bound hN (time u) x hx
      (ε / 2) (half_pos hε)).trans ?_
    have h := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg M)
    have hRewrite : 4 * (S * M) / M ^ 2 = 4 * S / M := by
      field_simp
    rw [hRewrite] at h
    exact div_le_div_of_nonneg_right (add_le_add le_rfl h) (sq_nonneg _)
  have hnonneg (u : ℝ) (G : Fin (time S) → PedigreeLayer I) : 0 ≤ bad u G := by
    dsimp [bad]
    split_ifs <;> norm_num
  change uniformAverage (fun G => if fail G then (1 : ℝ) else 0) ≤ _
  calc
    _ ≤ ∑ u ∈ grid, uniformAverage (bad u) := by
      rw [sum_uniformAverage_finset_comm]
      apply uniformAverage_mono
      intro G
      by_cases hG : fail G
      · obtain ⟨u, hu, hdev⟩ : ∃ u ∈ grid, ε / 2 ≤ |surv G u - mean u| := by
          by_contra! h
          have hanti := (pedigreePairSurvival_antitone (extendPedigree G) 0 x).comp_monotone htime
          have hg (u : ℝ) (hu : u ∈ grid) : |surv G u - Real.exp (-u / 2)| < ε / 2 + bias := by
            have hu' := hgrid u hu
            have hb := geometric_survival_bias (by linarith : 1 ≤ M) hu'.1 hu'.2
            exact (abs_sub_le (surv G u) (mean u) (Real.exp (-u / 2))).trans_lt
              (add_lt_add_of_lt_of_le (h u hu) hb)
          obtain ⟨s, hs, hdev⟩ := hG
          exact hdev.not_gt
            ((hcontrol (surv G) (ε / 2 + bias) hanti hg s hs).trans_le (by linarith))
        rw [ite_eq_left hG]
        simpa only [bad, ite_eq_left hdev] using
          (single_le_sum (fun j _ => hnonneg j G) hu : bad u G ≤ ∑ j ∈ grid, bad j G)
      · exact (ite_eq_right hG).trans_le (sum_nonneg fun j _ => hnonneg j G)
    _ ≤ ∑ _ ∈ grid, (2 / (3 * M) + 4 * S / M) / (ε / 2) ^ 2 := sum_le_sum hpoint
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)) (sq_nonneg _)

open scoped Classical in
/-- Source: diamantidis_fan_birkner_wakeley2024, eq. (16), eq. (22)–(37). -/
theorem tendsto_uniform_average_pedigreePairSurvival_compact_deviation
    (S : ℝ) (hS : 0 ≤ S) (ε : ℝ) (hε : 0 < ε)
    (x : (N : ℕ) → GenePair (Fin (N + 2))) (hx : ∀ N, (x N).1 ≠ (x N).2) :
    Tendsto (fun N : ℕ =>
      let T := ⌊S * ((N + 2 : ℕ) : ℝ)⌋₊
      uniformAverage (fun G : Fin T → PedigreeLayer (Fin (N + 2)) =>
        if ∃ s ∈ Set.Icc 0 S, ε ≤
          |pedigreePairSurvival (extendPedigree G) 0 ⌊s * ((N + 2 : ℕ) : ℝ)⌋₊ (x N) -
            Real.exp (-s / 2)| then (1 : ℝ) else 0)) atTop (𝓝 0) := by
  obtain ⟨grid, _, hgrid, hcontrol⟩ := survival_grid_quantitative S hS ε hε
  let time (N : ℕ) (s : ℝ) : ℕ := ⌊s * ((N + 2 : ℕ) : ℝ)⌋₊
  let surv (N : ℕ) (G : Fin (time N S) → PedigreeLayer (Fin (N + 2))) (s : ℝ) :=
    pedigreePairSurvival (extendPedigree G) 0 (time N s) (x N)
  let bad (N : ℕ) (u : ℝ) (G : Fin (time N S) → PedigreeLayer (Fin (N + 2))) : ℝ :=
    if ε / 2 ≤ |surv N G u - Real.exp (-u / 2)| then 1 else 0
  have htime (N : ℕ) : Monotone (time N) := by
    intro a b hab
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right hab (by positivity))
  have hpoint (u : ℝ) (hu : u ∈ grid) :
      Tendsto (fun N => uniformAverage (bad N u)) atTop (𝓝 0) := by
    apply (tendsto_uniform_average_pedigreePairSurvival_deviation u (hgrid u hu).1
      (ε / 2) (half_pos hε) x hx).congr
    intro N
    exact (uniformAverage_pedigreePairSurvival_prefix
      (htime N (hgrid u hu).2) (x N)
      (fun r => if ε / 2 ≤ |r - Real.exp (-u / 2)| then (1 : ℝ) else 0)).symm
  have hsum : Tendsto (fun N => ∑ u ∈ grid, uniformAverage (bad N u)) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using (tendsto_finsetSum grid hpoint)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards [] with N
    exact uniformAverage_nonneg _ fun G => by split_ifs <;> norm_num
  · filter_upwards [] with N
    rw [sum_uniformAverage_finset_comm]
    apply uniformAverage_mono
    intro G
    have hnonneg (u : ℝ) : 0 ≤ bad N u G := by
      dsimp [bad]
      split_ifs <;> norm_num
    by_cases hG : ∃ s ∈ Set.Icc 0 S, ε ≤ |surv N G s - Real.exp (-s / 2)|
    · have hbad : ∃ u ∈ grid, ε / 2 ≤ |surv N G u - Real.exp (-u / 2)| := by
        by_contra! h
        have hanti : Antitone (surv N G) :=
          (pedigreePairSurvival_antitone (extendPedigree G) 0 (x N)).comp_monotone (htime N)
        obtain ⟨s, hs, hdev⟩ := hG
        exact (not_lt_of_ge hdev)
          ((hcontrol (surv N G) (ε / 2) hanti h s hs).trans_le (by linarith))
      obtain ⟨u, hu, hdev⟩ := hbad
      change (if ∃ s ∈ Set.Icc 0 S, ε ≤ |surv N G s - Real.exp (-s / 2)| then (1 : ℝ) else 0)
        ≤ _
      rw [ite_eq_left hG]
      simpa only [bad, ite_eq_left hdev] using
        (single_le_sum (fun j _ => hnonneg j) hu : bad N u G ≤ ∑ j ∈ grid, bad N j G)
    · change (if ∃ s ∈ Set.Icc 0 S, ε ≤ |surv N G s - Real.exp (-s / 2)| then (1 : ℝ) else 0)
        ≤ _
      rw [ite_eq_right hG]
      exact sum_nonneg fun j _ => hnonneg j

end ScaledLimits

end

end Rhone.Coalescent.PedigreeConditioning
