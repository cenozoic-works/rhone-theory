module

public import Rhone.MarkovChain.InbreedingEffectiveSampling

/-! # Moran ibd -/

@[expose] public section
noncomputable section
namespace Rhone.MarkovChain.MoranIbd
open Finset EffectiveSize

variable {M : ℕ} {A : Type*} [DecidableEq A]

def replaceCopy (g : Fin M → A) (die parent x : Fin M) : A :=
  if x = die then g parent else g x

def same (a b : A) : ℝ := if a = b then 1 else 0

def pairIbd (g : Fin M → A) (w : Fin M → ℝ) (x y : Fin M) : ℝ :=
  (∑ die, ∑ parent, w parent * same
    (replaceCopy g die parent x) (replaceCopy g die parent y)) / M

theorem pairIbd_replace (g : Fin M → A) (w : Fin M → ℝ) (hw : ∑ j, w j = 1)
    (x y : Fin M) (hxy : x ≠ y) :
    pairIbd g w x y =
      ((M:ℝ)-2)/M*same (g x) (g y) +
      (∑ j, w j*same (g j) (g y))/M +
      (∑ j, w j*same (g x) (g j))/M := by
  have h (d r : Fin M) :
      same (replaceCopy g d r x) (replaceCopy g d r y) =
        same (g x) (g y) +
          (if d=x then same (g r) (g y)-same (g x) (g y) else 0) +
          (if d=y then same (g x) (g r)-same (g x) (g y) else 0) := by
    by_cases hx : d=x
    · subst d
      simp [replaceCopy, hxy, Ne.symm hxy]
    · by_cases hy : d=y
      · subst d
        simp [replaceCopy, hxy, Ne.symm hxy]
      · simp [replaceCopy, hx, hy, Ne.symm hx, Ne.symm hy]
  have hD (r : Fin M) :
      (∑ d, same (replaceCopy g d r x) (replaceCopy g d r y)) =
        (M:ℝ)*same (g x) (g y) +
          (same (g r) (g y)-same (g x) (g y)) +
          (same (g x) (g r)-same (g x) (g y)) := by
    simp only [h, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_ite_eq', mem_univ, ite_true]
  unfold pairIbd
  rw [sum_comm]
  simp_rw [← mul_sum, hD, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  have hc (c : ℝ) : (∑ j, w j*c) = c := by rw [← sum_mul, hw, one_mul]
  simp only [hc]
  ring

theorem parent_coincidence (w : Fin M → ℝ) (hw : ∑ j, w j = 1)
    (x y : Fin M) (hxy : x ≠ y) :
    pairIbd (fun i => i) w x y = (w x+w y)/M := by
  rw [pairIbd_replace _ _ hw _ _ hxy]
  have h' (j : Fin M) : w j * same x j = if j=x then w j else 0 := by
    by_cases h : j=x
    · subst j; simp [same]
    · simp [same, h, Ne.symm h]
  have h'' (j : Fin M) : w j * same j y = if j=y then w j else 0 := by
    by_cases h : j=y <;> simp [same, h]
  simp_rw [h',h'']
  simp [same,hxy]
  ring

def nextDistinctCopyIbd (g : Fin M → A) (w : Fin M → ℝ) : ℝ :=
  ∑ ab : Fin M × Fin M, distinctCopyPairMass M ab*pairIbd g w ab.1 ab.2

theorem averagedIbd_replace (g : Fin M → A) (w : Fin M → ℝ) (hw : ∑ j, w j = 1) :
    nextDistinctCopyIbd g w = ∑ ab : Fin M × Fin M, distinctCopyPairMass M ab *
      (((M:ℝ)-2)/M*same (g ab.1) (g ab.2) +
        (∑ j, w j*same (g j) (g ab.2))/M +
        (∑ j, w j*same (g ab.1) (g j))/M) := by
  unfold nextDistinctCopyIbd
  apply sum_congr rfl
  intro ab _
  by_cases h : ab.1 = ab.2
  · simp [distinctCopyPairMass, h]
  · rw [pairIbd_replace _ _ hw _ _ h]

private theorem distinctPairMass_right (hM : 2 ≤ M) (y : Fin M) :
    ∑ x : Fin M, distinctCopyPairMass M (x,y) = 1/(M:ℝ) := by
  have h (x : Fin M) :
      distinctCopyPairMass M (x,y) = 1/((M:ℝ)*(M-1 : ℕ)) -
        (if x=y then 1/((M:ℝ)*(M-1 : ℕ)) else 0) := by
    by_cases hxy : x=y <;> simp [distinctCopyPairMass, hxy]
  have hm0 : (M : ℝ) ≠ 0 := by positivity
  have hm1 : (M : ℝ) - 1 ≠ 0 := by
    have hl : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
    linarith
  simp only [h, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_ite_eq', mem_univ, ite_true, Nat.cast_sub (show 1 ≤ M by omega), Nat.cast_one]
  field_simp

private theorem avgPairRight (hM : 2 ≤ M) (f : Fin M → ℝ) :
    ∑ ab : Fin M × Fin M, distinctCopyPairMass M ab * f ab.2 = (∑ y, f y)/M := by
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [← sum_mul, distinctPairMass_right hM, div_eq_mul_inv, one_mul]
  rw [← mul_sum, mul_comm]

private theorem avgPairLeft (hM : 2 ≤ M) (f : Fin M → ℝ) :
    ∑ ab : Fin M × Fin M, distinctCopyPairMass M ab * f ab.1 = (∑ y, f y)/M := by
  rw [← avgPairRight hM]
  simp only [Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  simp [distinctCopyPairMass, ne_comm]

private theorem freshPair_eq (g : Fin M → A) :
    (∑ y, ∑ j, (1/(M:ℝ))*same (g j) (g y))/M = offspringCopyIbd M g := by
  unfold offspringCopyIbd
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  conv_lhs => simp only [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro j _
  by_cases h : g j = g y
  · simp [same, uniformCopyPairMass, h, div_eq_mul_inv, pow_two, mul_inv_rev]
  · simp [same, h]

theorem neutral_moran_ibd (hM : 2 ≤ M) (g : Fin M → A) :
    nextDistinctCopyIbd g (fun _ => 1/(M:ℝ)) =
      2/(M:ℝ)^2 +(1-2/(M:ℝ)^2)*distinctCopyIbd M g := by
  have hm0 : (M:ℝ) ≠ 0 := by positivity
  have hw : (∑ _ : Fin M, 1/(M:ℝ)) = 1 := by
    simp [div_eq_mul_inv, mul_inv_cancel₀ hm0]
  have hOld :
       ∑ ab : Fin M × Fin M, distinctCopyPairMass M ab * same (g ab.1) (g ab.2) =
         distinctCopyIbd M g := by
    rw [distinct_copy_ibd_pushforward]
    apply sum_congr rfl
    intro ab _
    by_cases hh : g ab.1 = g ab.2 <;> simp [same, hh]
  have hl := avgPairRight hM (fun y => (∑ j, (1/(M:ℝ))*same (g j) (g y))/M)
  have hr := avgPairLeft hM (fun y => (∑ j, (1/(M:ℝ))*same (g y) (g j))/M)
  have hs (y j : Fin M) : same (g y) (g j) = same (g j) (g y) := by simp [same, eq_comm]
  have hSym :
      (fun y : Fin M => (∑ j, (1/(M:ℝ))*same (g y) (g j))/M) =
      (fun y : Fin M => (∑ j, (1/(M:ℝ))*same (g j) (g y))/M) := by
    funext y
    congr 1
    apply sum_congr rfl
    intro j _
    rw [hs y j]
  have hr' :
      ∑ ab : Fin M × Fin M, distinctCopyPairMass M ab *
        ((∑ j, (1/(M:ℝ))*same (g ab.1) (g j))/M) =
          (∑ y, (∑ j, (1/(M:ℝ))*same (g j) (g y))/M)/M := by
    calc
      _ = _ := hr
      _ = _ := by rw [hSym]
  rw [averagedIbd_replace _ _ hw]
  simp_rw [mul_add, sum_add_distrib]
  have hFactor (ab : Fin M × Fin M) :
      distinctCopyPairMass M ab * (((M:ℝ)-2)/M*same (g ab.1) (g ab.2)) =
      ((M:ℝ)-2)/M*(distinctCopyPairMass M ab*same (g ab.1) (g ab.2)) := by ring
  simp_rw [hFactor]
  rw [← mul_sum, hOld, hl, hr']
  have hf : (∑ y, (∑ j, (1/(M:ℝ))*same (g j) (g y))/M) = offspringCopyIbd M g := by
    rw [← freshPair_eq (g := g)]
    simp only [div_eq_mul_inv, sum_mul]
  rw [hf, offspring_copy_ibd_recursion _ hM]
  field_simp
  ring

theorem moran_one_replacement_ibd (hM : 2 ≤ M) (g : Fin M → A) :
    nextDistinctCopyIbd g (fun _ => 1/(M:ℝ)) =
      (1-2/(M:ℝ))*distinctCopyIbd M g + (2/(M:ℝ))*offspringCopyIbd M g := by
  have hm0 : (M:ℝ) ≠ 0 := by positivity
  rw [neutral_moran_ibd hM, offspring_copy_ibd_recursion _ hM]
  field_simp
  ring

end Rhone.MarkovChain.MoranIbd
