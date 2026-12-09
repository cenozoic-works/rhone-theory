/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.FinChain
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Identity by descent in a finite homogeneous stepping-stone model -/

@[expose] public section

noncomputable section
open Filter Finset Matrix
open scoped Topology

namespace Rhone.Coalescent.SteppingStoneIBD

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Source: durrett2008, Thm 5.4, eq. (5.10). -/
def survivorStep (C : Rhone.MarkovChain.FinChain S) (q a : ℝ)
    (ψ : Matrix S S ℝ) : Matrix S S ℝ :=
  fun x y => q * ∑ i, ∑ j, C.P x i * C.P y j *
    (ψ i j + if i = j then a * (1 - ψ i i) else 0)

theorem survivorStep_eq (C : Rhone.MarkovChain.FinChain S)
    (hsym : ∀ i j, C.P i j = C.P j i)
    (q a d : ℝ) (ψ : Matrix S S ℝ) (hdiag : ∀ i, ψ i i = d) :
    survivorStep C q a ψ = q • (C.P * ψ * C.P) + (q * (a * (1 - d))) • C.P ^ 2 := by
  ext x y
  simp only [survivorStep, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_two,
    Matrix.mul_apply, mul_add, Finset.sum_add_distrib, mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hsym j y]
    ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp [hdiag, hsym y i]
      ring
    · intro j _ hij
      simp [Ne.symm hij]
    · simp

theorem partialExpansion (P ψ : Matrix S S ℝ) (q a : ℝ)
    (hψ : ψ = q • (P * ψ * P) + (q * a) • P ^ 2) (n : ℕ) :
    ψ = (∑ j ∈ range n, (a * q ^ (j + 1)) • P ^ (2 * (j + 1))) + q ^ n • (P ^ n * ψ * P ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_assoc]
    have hprod : P ^ n * (P * ψ * P) * P ^ n = P ^ (n + 1) * ψ * P ^ (n + 1) := by
      calc
        _ = (P ^ n * P) * ψ * (P * P ^ n) := by simp only [mul_assoc]
        _ = _ := by rw [← pow_succ, ← pow_succ']
    have hpow : P ^ n * P ^ 2 * P ^ n = P ^ (2 * (n + 1)) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hstep : q ^ n • (P ^ n * ψ * P ^ n) =
        (a * q ^ (n + 1)) • P ^ (2 * (n + 1)) + q ^ (n + 1) • (P ^ (n + 1) * ψ * P ^ (n + 1)) := by
      calc
        _ = q ^ n • (P ^ n * (q • (P * ψ * P) + (q * a) • P ^ 2) * P ^ n) :=
          congrArg (fun X => q ^ n • (P ^ n * X * P ^ n)) hψ
        _ = _ := by
          simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul,
            hpow, hprod]
          rw [add_comm]
          congr 1; congr 1; rw [pow_succ]; ring
    rw [hstep] at ih
    exact ih

lemma propagate_le_one (P ψ : Matrix S S ℝ) (hP : P ∈ rowStochastic ℝ S)
    (hsym : ∀ i j, P i j = P j i) (hψ : ∀ i j, ψ i j ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (x y : S) : (P ^ n * ψ * P ^ n) x y ∈ Set.Icc (0 : ℝ) 1 := by
  have hpow : P ^ n ∈ rowStochastic ℝ S := pow_mem hP _
  have hsymn : ∀ i j, (P ^ n) i j = (P ^ n) j i := by
    intro i j
    have ht : Pᵀ = P := by ext a b; exact hsym b a
    have hh : (P ^ n)ᵀ = P ^ n := by rw [Matrix.transpose_pow, ht]
    exact congrFun (congrFun hh j) i
  have hinside (j : S) : (P ^ n * ψ) x j ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Matrix.mul_apply]
    constructor
    · exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (Matrix.nonneg_of_mem_rowStochastic hpow) (hψ i j).1
    · calc
        _ ≤ ∑ i, (P ^ n) x i := Finset.sum_le_sum fun i _ =>
          mul_le_of_le_one_right (Matrix.nonneg_of_mem_rowStochastic hpow) (hψ i j).2
        _ = 1 := Matrix.sum_row_of_mem_rowStochastic hpow x
  rw [Matrix.mul_apply]
  constructor
  · exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (hinside j).1 (Matrix.nonneg_of_mem_rowStochastic hpow)
  · calc
      _ ≤ ∑ j, (P ^ n) j y := Finset.sum_le_sum fun j _ =>
        mul_le_of_le_one_left (Matrix.nonneg_of_mem_rowStochastic hpow) (hinside j).2
      _ = 1 := by simp only [hsymn _ y]; exact Matrix.sum_row_of_mem_rowStochastic hpow y

/-- Source: durrett2008, Thm 5.4. -/
theorem identityByDescent_green (C : Rhone.MarkovChain.FinChain S)
    (hsym : ∀ i j, C.P i j = C.P j i) (q a d : ℝ) (hq : q ∈ Set.Ico (0 : ℝ) 1)
    (ψ : Matrix S S ℝ) (hdiag : ∀ i, ψ i i = d)
    (hunit : ∀ i j, ψ i j ∈ Set.Icc (0 : ℝ) 1)
    (hψ : ψ = survivorStep C q a ψ) (x y : S) :
    ψ x y = a * (1 - d) * ∑' n : ℕ, q ^ (n + 1) * (C.P ^ (2 * (n + 1))) x y := by
  have hP := C.mem_rowStochastic
  have he := hψ.trans (survivorStep_eq C hsym q a d ψ hdiag)
  have hterm (n : ℕ) : 0 ≤ q ^ (n + 1) * (C.P ^ (2 * (n + 1))) x y :=
    mul_nonneg (pow_nonneg hq.1 _) (Matrix.nonneg_of_mem_rowStochastic (pow_mem hP _))
  have hs : Summable (fun n : ℕ => q ^ (n + 1) * (C.P ^ (2 * (n + 1))) x y) := by
    apply Summable.of_nonneg_of_le hterm
    · intro n
      exact mul_le_of_le_one_right (pow_nonneg hq.1 _)
        (Matrix.le_one_of_mem_rowStochastic (pow_mem hP _))
    · simpa only [pow_succ'] using (summable_geometric_of_lt_one hq.1 hq.2).mul_left q
  have hrem : Tendsto (fun n : ℕ => q ^ n * (C.P ^ n * ψ * C.P ^ n) x y) atTop (𝓝 0) := by
    refine squeeze_zero ?_ ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1 hq.2)
    · intro n
      exact mul_nonneg (pow_nonneg hq.1 _) (propagate_le_one C.P ψ hP hsym hunit n x y).1
    · intro n
      exact mul_le_of_le_one_right (pow_nonneg hq.1 _)
        (propagate_le_one C.P ψ hP hsym hunit n x y).2
  have ht := ((hs.hasSum.mul_left (a * (1 - d))).tendsto_sum_nat).add hrem
  simp only [add_zero] at ht
  have hfun : (fun n : ℕ =>
      (∑ j ∈ range n, a * (1 - d) * (q ^ (j + 1) * (C.P ^ (2 * (j + 1))) x y)) +
      q ^ n * (C.P ^ n * ψ * C.P ^ n) x y) = fun _ => ψ x y := by
    funext n
    have hn := congrFun (congrFun (partialExpansion C.P ψ q (a * (1 - d)) he n) x) y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply] at hn
    simpa only [mul_assoc] using hn.symm
  rw [hfun] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

def green (C : Rhone.MarkovChain.FinChain S) (q : ℝ) (x y : S) : ℝ :=
  ∑' n : ℕ, q ^ (n + 1) * (C.P ^ (2 * (n + 1))) x y

theorem green_nonnegative (C : Rhone.MarkovChain.FinChain S) {q : ℝ} (hq : 0 ≤ q)
    (x y : S) : 0 ≤ green C q x y := by
  unfold green
  exact tsum_nonneg fun n =>
    mul_nonneg (pow_nonneg hq _)
      (Matrix.nonneg_of_mem_rowStochastic (pow_mem C.mem_rowStochastic _))

theorem identityByDescent_normalized (C : Rhone.MarkovChain.FinChain S)
    (hsym : ∀ i j, C.P i j = C.P j i) (q a d : ℝ) (hq : q ∈ Set.Ico (0 : ℝ) 1)
    (ha : 0 ≤ a) (ψ : Matrix S S ℝ) (hdiag : ∀ i, ψ i i = d)
    (hunit : ∀ i j, ψ i j ∈ Set.Icc (0 : ℝ) 1)
    (hψ : ψ = survivorStep C q a ψ) (o x y : S) :
    ψ x y = a * green C q x y / (1 + a * green C q o o) := by
  have hgreen : ∀ i j, ψ i j = a * (1 - d) * green C q i j :=
    identityByDescent_green C hsym q a d hq ψ hdiag hunit hψ
  have hd : d = a * (1 - d) * green C q o o := (hdiag o).symm.trans (hgreen o o)
  have hden : 1 + a * green C q o o ≠ 0 := by
    have := mul_nonneg ha (green_nonnegative C hq.1 o o)
    linarith
  rw [hgreen]
  apply (eq_div_iff hden).2
  linear_combination -a * (green C q x y) * hd

omit [Fintype S] in
lemma parentOutcome_eq (a : ℝ) (ψ : Matrix S S ℝ) (i j : S) :
    ψ i j + (if i = j then a * (1 - ψ i i) else 0) =
      if i = j then a + (1 - a) * ψ i j else ψ i j := by
  split_ifs with hij
  · subst j
    ring
  · simp

lemma survivorStep_monotone (C : Rhone.MarkovChain.FinChain S) (q a : ℝ)
    (hq : 0 ≤ q) (ha : a ≤ 1) {ψ χ : Matrix S S ℝ}
    (h : ∀ i j, ψ i j ≤ χ i j) (x y : S) :
    survivorStep C q a ψ x y ≤ survivorStep C q a χ x y := by
  unfold survivorStep
  apply mul_le_mul_of_nonneg_left _ hq
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (C.nonneg x i) (C.nonneg y j))
  rw [parentOutcome_eq, parentOutcome_eq]
  split_ifs
  · exact add_le_add_right (mul_le_mul_of_nonneg_left (h i j) (sub_nonneg.mpr ha)) a
  · exact h i j

lemma survivorStep_unit (C : Rhone.MarkovChain.FinChain S) (q a : ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    {ψ : Matrix S S ℝ} (h : ∀ i j, ψ i j ∈ Set.Icc (0 : ℝ) 1) (x y : S) :
    survivorStep C q a ψ x y ∈ Set.Icc (0 : ℝ) 1 := by
  have hparent (i j : S) : ψ i j + (if i = j then a * (1 - ψ i i) else 0) ∈
      Set.Icc (0 : ℝ) 1 := by
    rw [parentOutcome_eq]
    split_ifs
    · refine ⟨add_nonneg ha.1 (mul_nonneg (sub_nonneg.mpr ha.2) (h i j).1), ?_⟩
      have hmul := mul_le_of_le_one_right (sub_nonneg.mpr ha.2) (h i j).2
      linarith
    · exact h i j
  unfold survivorStep
  constructor
  · exact mul_nonneg hq.1 (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (C.nonneg x i) (C.nonneg y j)) (hparent i j).1)
  · calc
      _ ≤ q * ∑ i, ∑ j, C.P x i * C.P y j := by
        apply mul_le_mul_of_nonneg_left _ hq.1
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_of_le_one_right (mul_nonneg (C.nonneg x i) (C.nonneg y j)) (hparent i j).2
      _ = q := by simp only [← Finset.mul_sum, C.row_sum, mul_one]
      _ ≤ 1 := hq.2

lemma survivorStep_invariant (C : Rhone.MarkovChain.FinChain S) (e : S ≃ S)
    (hC : ∀ i j, C.P (e i) (e j) = C.P i j) (q a : ℝ) (ψ : Matrix S S ℝ)
    (hψ : ∀ i j, ψ (e i) (e j) = ψ i j) (x y : S) :
    survivorStep C q a ψ (e x) (e y) = survivorStep C q a ψ x y := by
  unfold survivorStep
  congr 1
  calc
    _ = ∑ i, ∑ j, C.P (e x) (e i) * C.P (e y) j *
        (ψ (e i) j + if e i = j then a * (1 - ψ (e i) (e i)) else 0) :=
      (Equiv.sum_comp e _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Equiv.sum_comp e]
      simp only [hC, hψ, EmbeddingLike.apply_eq_iff_eq]

def finiteHorizon (C : Rhone.MarkovChain.FinChain S) (q a : ℝ) : ℕ → Matrix S S ℝ
  | 0 => 0
  | n + 1 => survivorStep C q a (finiteHorizon C q a n)

lemma finiteHorizon_unit (C : Rhone.MarkovChain.FinChain S) (q a : ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (x y : S) : finiteHorizon C q a n x y ∈ Set.Icc (0 : ℝ) 1 := by
  induction n generalizing x y with
  | zero => simp [finiteHorizon]
  | succ n ih => exact survivorStep_unit C q a hq ha ih x y

lemma finiteHorizon_monotone (C : Rhone.MarkovChain.FinChain S) (q a : ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (x y : S) : Monotone (fun n => finiteHorizon C q a n x y) := by
  refine monotone_nat_of_le_succ ?_
  intro n
  induction n generalizing x y with
  | zero =>
    simpa only [finiteHorizon, Matrix.zero_apply] using (finiteHorizon_unit C q a hq ha 1 x y).1
  | succ n ih => exact survivorStep_monotone C q a hq.1 ha.2 ih x y

def identityByDescent (C : Rhone.MarkovChain.FinChain S) (q a : ℝ) : Matrix S S ℝ :=
  fun x y => ⨆ n : ℕ, finiteHorizon C q a n x y

lemma tendsto_finiteHorizon (C : Rhone.MarkovChain.FinChain S) (q a : ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (ha : a ∈ Set.Icc (0 : ℝ) 1) (x y : S) :
    Tendsto (fun n => finiteHorizon C q a n x y) atTop (𝓝 (identityByDescent C q a x y)) :=
  tendsto_atTop_ciSup (finiteHorizon_monotone C q a hq ha x y)
    ⟨1, fun _ ⟨n, hn⟩ => hn ▸ (finiteHorizon_unit C q a hq ha n x y).2⟩

lemma identityByDescent_unit (C : Rhone.MarkovChain.FinChain S) (q a : ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (ha : a ∈ Set.Icc (0 : ℝ) 1) (x y : S) :
    identityByDescent C q a x y ∈ Set.Icc (0 : ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (tendsto_finiteHorizon C q a hq ha x y)
    (Eventually.of_forall fun n => finiteHorizon_unit C q a hq ha n x y)

lemma identityByDescent_step (C : Rhone.MarkovChain.FinChain S) (q a : ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    identityByDescent C q a = survivorStep C q a (identityByDescent C q a) := by
  ext x y
  have h₁ := (tendsto_add_atTop_iff_nat 1).2 (tendsto_finiteHorizon C q a hq ha x y)
  have h₂ : Tendsto (fun n => survivorStep C q a (finiteHorizon C q a n) x y)
      atTop (𝓝 (survivorStep C q a (identityByDescent C q a) x y)) := by
    unfold survivorStep
    apply Tendsto.const_mul
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    apply Tendsto.const_mul
    apply Tendsto.add (tendsto_finiteHorizon C q a hq ha i j)
    by_cases hij : i = j
    · simp only [hij, ite_true]
      exact (tendsto_finiteHorizon C q a hq ha j j).const_sub 1 |>.const_mul a
    · simp only [hij, ite_false]
      exact tendsto_const_nhds
  exact tendsto_nhds_unique h₁ h₂

lemma identityByDescent_invariant (C : Rhone.MarkovChain.FinChain S) (q a : ℝ) (e : S ≃ S)
    (hC : ∀ i j, C.P (e i) (e j) = C.P i j) (x y : S) :
    identityByDescent C q a (e x) (e y) = identityByDescent C q a x y := by
  unfold identityByDescent
  congr 1
  funext n
  induction n generalizing x y with
  | zero => simp [finiteHorizon]
  | succ n ih => exact survivorStep_invariant C e hC q a _ ih x y

/-- Source: durrett2008, Thm 5.4. -/
theorem homogeneous_identityByDescent (C : Rhone.MarkovChain.FinChain S)
    (hsym : ∀ i j, C.P i j = C.P j i)
    (hhom : ∀ i j : S, ∃ e : S ≃ S, e i = j ∧ ∀ x y, C.P (e x) (e y) = C.P x y)
    (q a : ℝ) (hq : q ∈ Set.Ico (0 : ℝ) 1) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (o x y : S) :
    identityByDescent C q a x y = a * green C q x y / (1 + a * green C q o o) := by
  have hq' : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq.1, hq.2.le⟩
  have hdiag (i : S) : identityByDescent C q a i i = identityByDescent C q a o o := by
    obtain ⟨e, he, hC⟩ := hhom o i
    simpa only [he] using identityByDescent_invariant C q a e hC o o
  exact identityByDescent_normalized C hsym q a _ hq ha.1 _ hdiag
    (identityByDescent_unit C q a hq' ha) (identityByDescent_step C q a hq' ha) o x y

section Translation

variable [AddCommGroup S]

omit [Fintype S] [DecidableEq S] in
def shift (a : S) : S ≃ S where
  toFun x := x + a
  invFun x := x - a
  left_inv x := by simp
  right_inv x := by simp

omit [DecidableEq S] in
def migration (w : S → ℝ) (hw : ∀ x, 0 ≤ w x) (hmass : ∑ x, w x = 1) :
    Rhone.MarkovChain.FinChain S where
  P i j := w (j - i)
  nonneg i j := hw (j - i)
  row_sum i := by
    calc
      ∑ j, w (j - i) = ∑ j, w (shift (-i) j) := by
        apply Finset.sum_congr rfl
        intro j _
        change w (j - i) = w (j + (-i))
        rw [sub_eq_add_neg]
      _ = ∑ j, w j := Equiv.sum_comp (shift (-i)) w
      _ = 1 := hmass

theorem translating_identityByDescent
    (w : S → ℝ) (hw : ∀ x, 0 ≤ w x) (hmass : ∑ x, w x = 1)
    (hs : ∀ x, w (-x) = w x)
    (μ : ℝ) (hμ : μ ∈ Set.Ioc (0 : ℝ) 1) (M : ℕ) (hM : 2 ≤ M) (x y : S) :
    let C := migration w hw hmass
    let q := (1 - μ) ^ 2
    let a := 1 / (M : ℝ)
    identityByDescent C q a x y =
      a * green C q x y / (1 + a * green C q 0 0) := by
  dsimp only
  have hcast : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  apply homogeneous_identityByDescent
  · intro i j
    change w (j - i) = w (i - j)
    rw [← neg_sub j, hs]
  · intro i j
    refine ⟨shift (j - i), ?_, ?_⟩
    · change i + (j - i) = j
      abel
    · intro i' j'
      change w ((j'+(j - i)) - (i'+(j - i))) = w (j'-i')
      congr 1
      abel
  · exact ⟨sq_nonneg _, pow_lt_one₀ (sub_nonneg.mpr hμ.2) (by linarith [hμ.1]) (by decide)⟩
  · exact ⟨by positivity, (div_le_one (by positivity)).mpr hcast⟩

end Translation

end Rhone.Coalescent.SteppingStoneIBD
