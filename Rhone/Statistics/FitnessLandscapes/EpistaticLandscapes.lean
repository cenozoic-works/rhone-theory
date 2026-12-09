/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance

/-!
# Epistatic fitness landscapes, Walsh–Hadamard spectra, and ruggedness

Source: weinberger1991, sec. 2–3; poelwijk_tanase_nicola2011, sec. 2; kingman1978_selection, sec. 1;
kauffman_levin1987, p. 17; kauffman_weinberger1989, sec. 2. -/

@[expose] public section

namespace Rhone.Statistics.EpistaticLandscapes

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

abbrev Hypercube (L : ℕ) : Type := Fin L → Bool

def flip {L : ℕ} (x : Hypercube L) (i : Fin L) : Hypercube L :=
  Function.update x i (!x i)

theorem flip_apply_self {L : ℕ} (x : Hypercube L) (i : Fin L) :
    flip x i i = !x i := by
  simp [flip]

theorem flip_apply_ne {L : ℕ} (x : Hypercube L) {i j : Fin L} (h : j ≠ i) :
    flip x i j = x j := by
  simp [flip, h]

theorem flip_flip {L : ℕ} (x : Hypercube L) (i : Fin L) :
    flip (flip x i) i = x := by
  funext j
  by_cases h : j = i
  · subst h
    simp [flip]
  · simp [flip, h]

theorem flip_involutive {L : ℕ} (i : Fin L) :
    Function.Involutive (fun x : Hypercube L => flip x i) :=
  fun x => flip_flip x i

theorem flip_ne_self {L : ℕ} (x : Hypercube L) (i : Fin L) :
    flip x i ≠ x := by
  intro h
  have hi := congrFun h i
  simp [flip] at hi

theorem flip_comm {L : ℕ} (x : Hypercube L) (i j : Fin L) :
    flip (flip x i) j = flip (flip x j) i := by
  funext k
  by_cases hki : k = i <;> by_cases hkj : k = j
  · subst hki; subst hkj; rfl
  · subst hki; simp [flip, hkj]
  · subst hkj; simp [flip, hki]
  · simp [flip, hki, hkj]

theorem flip_inj_locus {L : ℕ} (x : Hypercube L) {i j : Fin L}
    (h : flip x i = flip x j) : i = j := by
  by_contra hne
  have hi := congrFun h i
  rw [flip_apply_self, flip_apply_ne x hne] at hi
  cases hx : x i <;> simp [hx] at hi

theorem card_hypercube (L : ℕ) : Fintype.card (Hypercube L) = 2 ^ L := by
  simp [Hypercube]

/-- Source: weinberger1991, sec. 2. -/
def walshChar {L : ℕ} (S : Finset (Fin L)) (x : Hypercube L) : ℝ :=
  ∏ i ∈ S, if x i then (-1 : ℝ) else 1

theorem walshChar_empty {L : ℕ} (x : Hypercube L) : walshChar (∅ : Finset (Fin L)) x = 1 := by
  simp [walshChar]

theorem walshChar_eq_prod_univ {L : ℕ} (S : Finset (Fin L)) (x : Hypercube L) :
    walshChar S x = ∏ i : Fin L, if i ∈ S then (if x i then (-1 : ℝ) else 1) else 1 := by
  rw [Finset.prod_ite_mem, Finset.univ_inter, walshChar]

theorem walshChar_mul {L : ℕ} (S T : Finset (Fin L)) (x : Hypercube L) :
    walshChar S x * walshChar T x = walshChar (symmDiff S T) x := by
  rw [walshChar_eq_prod_univ, walshChar_eq_prod_univ, walshChar_eq_prod_univ,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> cases hx : x i <;>
    simp [Finset.mem_symmDiff, hS, hT]

theorem walshChar_sq {L : ℕ} (S : Finset (Fin L)) (x : Hypercube L) :
    walshChar S x ^ 2 = 1 := by
  rw [sq, walshChar_mul, symmDiff_self, Finset.bot_eq_empty, walshChar_empty]

theorem walshChar_flip {L : ℕ} (S : Finset (Fin L)) (x : Hypercube L) (i : Fin L) :
    walshChar S (flip x i) = (if i ∈ S then (-1 : ℝ) else 1) * walshChar S x := by
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    rw [walshChar, walshChar, ← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
    have hrest :
        ∏ j ∈ S.erase i, (if flip x i j then (-1 : ℝ) else 1) =
          ∏ j ∈ S.erase i, (if x j then (-1 : ℝ) else 1) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [flip_apply_ne x (Finset.ne_of_mem_erase hj)]
    rw [hrest, flip_apply_self]
    cases x i <;> simp
  · simp only [hi, ↓reduceIte, one_mul]
    rw [walshChar, walshChar]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    rw [flip_apply_ne x hji]

theorem sum_walshChar {L : ℕ} (S : Finset (Fin L)) :
    ∑ x : Hypercube L, walshChar S x = if S = ∅ then (2 : ℝ) ^ L else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp [walshChar_empty]
  · simp only [hS, ↓reduceIte]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hneg :
        ∑ x : Hypercube L, walshChar S x = -∑ x : Hypercube L, walshChar S x := by
      calc
        ∑ x : Hypercube L, walshChar S x
            = ∑ x : Hypercube L, walshChar S (flip x i) :=
          (Equiv.sum_comp (flip_involutive i).toPerm (walshChar S)).symm
        _ = ∑ x : Hypercube L, (-walshChar S x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [walshChar_flip]
          simp only [hi, ↓reduceIte]
          ring
        _ = -∑ x : Hypercube L, walshChar S x := Finset.sum_neg_distrib _
    linarith

/-- Source: weinberger1991, sec. 2. -/
theorem walsh_orthogonality {L : ℕ} (S T : Finset (Fin L)) :
    (∑ x : Hypercube L, walshChar S x * walshChar T x) / (2 : ℝ) ^ L =
      if S = T then 1 else 0 := by
  have hpow : (2 : ℝ) ^ L ≠ 0 := by positivity
  have hsum :
      ∑ x : Hypercube L, walshChar S x * walshChar T x =
        if S = T then (2 : ℝ) ^ L else 0 := by
    calc
      ∑ x : Hypercube L, walshChar S x * walshChar T x
          = ∑ x : Hypercube L, walshChar (symmDiff S T) x := by
        refine Finset.sum_congr rfl fun x _ => walshChar_mul S T x
      _ = if symmDiff S T = ∅ then (2 : ℝ) ^ L else 0 := sum_walshChar (symmDiff S T)
      _ = if S = T then (2 : ℝ) ^ L else 0 := by
        simp
  rw [hsum]
  split_ifs <;> simp [hpow]

private theorem sum_walshChar_dual {L : ℕ} (x y : Hypercube L) :
    ∑ S : Finset (Fin L), walshChar S y * walshChar S x =
      if y = x then (2 : ℝ) ^ L else 0 := by
  by_cases hxy : y = x
  · subst hxy
    have h1 : ∀ S : Finset (Fin L), walshChar S y * walshChar S y = 1 := fun S => by
      rw [← sq, walshChar_sq]
    simp [h1]
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i : Fin L, y i ≠ x i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨i, hi⟩ := hex
    let e : Equiv.Perm (Finset (Fin L)) :=
      Function.Involutive.toPerm (fun S => symmDiff S {i}) (fun S => by simp)
    have hflip : ∀ S : Finset (Fin L),
        walshChar (e S) y * walshChar (e S) x = -(walshChar S y * walshChar S x) := by
      intro S
      change walshChar (symmDiff S {i}) y * walshChar (symmDiff S {i}) x = _
      rw [← walshChar_mul S {i} y, ← walshChar_mul S {i} x]
      have hsing : walshChar {i} y * walshChar {i} x = -1 := by
        simp only [walshChar, Finset.prod_singleton]
        cases hy : y i <;> cases hx : x i <;> simp_all
      calc
        walshChar S y * walshChar {i} y * (walshChar S x * walshChar {i} x)
            = (walshChar S y * walshChar S x) * (walshChar {i} y * walshChar {i} x) := by ring
        _ = -(walshChar S y * walshChar S x) := by rw [hsing]; ring
    have hneg :
        ∑ S : Finset (Fin L), walshChar S y * walshChar S x =
          -∑ S : Finset (Fin L), walshChar S y * walshChar S x := by
      calc
        ∑ S : Finset (Fin L), walshChar S y * walshChar S x
            = ∑ S : Finset (Fin L), walshChar (e S) y * walshChar (e S) x :=
          (Equiv.sum_comp e (fun S => walshChar S y * walshChar S x)).symm
        _ = ∑ S : Finset (Fin L), -(walshChar S y * walshChar S x) :=
          Finset.sum_congr rfl fun S _ => hflip S
        _ = -∑ S : Finset (Fin L), walshChar S y * walshChar S x := Finset.sum_neg_distrib _
    linarith

/-- Source: weinberger1991, sec. 2. -/
noncomputable def walshCoeff {L : ℕ} (f : Hypercube L → ℝ) (S : Finset (Fin L)) : ℝ :=
  (∑ x : Hypercube L, f x * walshChar S x) / (2 : ℝ) ^ L

/-- Source: weinberger1991, sec. 2. -/
theorem walsh_inversion {L : ℕ} (f : Hypercube L → ℝ) (x : Hypercube L) :
    ∑ S : Finset (Fin L), walshCoeff f S * walshChar S x = f x := by
  have hpow : (2 : ℝ) ^ L ≠ 0 := by positivity
  calc
    ∑ S : Finset (Fin L), walshCoeff f S * walshChar S x
        = ∑ S : Finset (Fin L),
            (∑ y : Hypercube L, f y * (walshChar S y * walshChar S x)) / (2 : ℝ) ^ L := by
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [walshCoeff, div_mul_eq_mul_div, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun y _ => by ring
    _ = (∑ S : Finset (Fin L), ∑ y : Hypercube L,
          f y * (walshChar S y * walshChar S x)) / (2 : ℝ) ^ L :=
      (Finset.sum_div _ _ _).symm
    _ = (∑ y : Hypercube L, f y *
          ∑ S : Finset (Fin L), walshChar S y * walshChar S x) / (2 : ℝ) ^ L := by
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ = (∑ y : Hypercube L, f y * (if y = x then (2 : ℝ) ^ L else 0)) / (2 : ℝ) ^ L := by
      congr 1
      refine Finset.sum_congr rfl fun y _ => by rw [sum_walshChar_dual]
    _ = (f x * (2 : ℝ) ^ L) / (2 : ℝ) ^ L := by
      simp
    _ = f x := mul_div_cancel_right₀ (f x) hpow

theorem walsh_plancherel {L : ℕ} (f g : Hypercube L → ℝ) :
    (∑ x : Hypercube L, f x * g x) / (2 : ℝ) ^ L =
      ∑ S : Finset (Fin L), walshCoeff f S * walshCoeff g S := by
  calc
    (∑ x : Hypercube L, f x * g x) / (2 : ℝ) ^ L
        = (∑ x : Hypercube L,
            (∑ S : Finset (Fin L), walshCoeff f S * walshChar S x) * g x) / (2 : ℝ) ^ L := by
      congr 1
      refine Finset.sum_congr rfl fun x _ => by rw [walsh_inversion]
    _ = (∑ x : Hypercube L, ∑ S : Finset (Fin L),
          walshCoeff f S * (g x * walshChar S x)) / (2 : ℝ) ^ L := by
      congr 1
      refine Finset.sum_congr rfl fun x _ => by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun S _ => by ring
    _ = (∑ S : Finset (Fin L), walshCoeff f S *
          ∑ x : Hypercube L, g x * walshChar S x) / (2 : ℝ) ^ L := by
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ S : Finset (Fin L), walshCoeff f S * walshCoeff g S := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun S _ => by
        rw [mul_div_assoc]
        rfl

/-- Source: weinberger1991, sec. 2. -/
theorem walsh_parseval {L : ℕ} (f : Hypercube L → ℝ) :
    (∑ x : Hypercube L, f x ^ 2) / (2 : ℝ) ^ L =
      ∑ S : Finset (Fin L), walshCoeff f S ^ 2 := by
  have h := walsh_plancherel f f
  simpa [sq] using h

noncomputable def landscapeMean {L : ℕ} (f : Hypercube L → ℝ) : ℝ :=
  (∑ x : Hypercube L, f x) / (2 : ℝ) ^ L

theorem walshCoeff_empty {L : ℕ} (f : Hypercube L → ℝ) :
    walshCoeff f ∅ = landscapeMean f := by
  simp [walshCoeff, landscapeMean, walshChar_empty]

/-- Source: weinberger1991, sec. 2. -/
noncomputable def landscapeVar {L : ℕ} (f : Hypercube L → ℝ) : ℝ :=
  (∑ x : Hypercube L, (f x - landscapeMean f) ^ 2) / (2 : ℝ) ^ L

/-- Source: weinberger1991, sec. 2. -/
noncomputable def epistaticVarOrder {L : ℕ} (f : Hypercube L → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin L) => S.card = k), walshCoeff f S ^ 2

private theorem walshCoeff_sub_const {L : ℕ} (f : Hypercube L → ℝ) (c : ℝ) (S : Finset (Fin L)) :
    walshCoeff (fun x => f x - c) S = walshCoeff f S - if S = ∅ then c else 0 := by
  have hpow : (2 : ℝ) ^ L ≠ 0 := by positivity
  unfold walshCoeff
  have hsplit :
      ∑ x : Hypercube L, (f x - c) * walshChar S x =
        (∑ x : Hypercube L, f x * walshChar S x) - c * ∑ x : Hypercube L, walshChar S x := by
    calc
      ∑ x : Hypercube L, (f x - c) * walshChar S x
          = ∑ x : Hypercube L, (f x * walshChar S x - c * walshChar S x) := by
        refine Finset.sum_congr rfl fun x _ => by ring
      _ = (∑ x : Hypercube L, f x * walshChar S x) -
            ∑ x : Hypercube L, c * walshChar S x := Finset.sum_sub_distrib _ _
      _ = (∑ x : Hypercube L, f x * walshChar S x) -
            c * ∑ x : Hypercube L, walshChar S x := by rw [← Finset.mul_sum]
  rw [hsplit, sub_div, sum_walshChar]
  split_ifs <;> simp [hpow]

private theorem sum_erase_empty_by_card {L : ℕ} (g : Finset (Fin L) → ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin L))).erase ∅, g S =
      ∑ k ∈ Finset.Icc 1 L,
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin L) => S.card = k), g S := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 L)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    constructor
    · intro h; exact h.2
    · intro hcard
      refine ⟨?_, hcard⟩
      intro h0
      subst h0
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      simp at hcard
      omega
  · intro S hS
    rw [Finset.mem_Icc]
    have hne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
    exact ⟨Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hne),
      (Finset.card_le_univ S).trans_eq (Fintype.card_fin L)⟩

/-- Source: weinberger1991, sec. 2. -/
theorem epistasis_variance_decomposition {L : ℕ} (f : Hypercube L → ℝ) :
    landscapeVar f = ∑ k ∈ Finset.Icc 1 L, epistaticVarOrder f k := by
  rw [landscapeVar, walsh_parseval]
  have hterm :
      ∑ S : Finset (Fin L), walshCoeff (fun x => f x - landscapeMean f) S ^ 2 =
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin L))).erase ∅, walshCoeff f S ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅)]
    have h0 : walshCoeff (fun x => f x - landscapeMean f) ∅ = 0 := by
      rw [walshCoeff_sub_const]
      simp [walshCoeff_empty]
    rw [h0, zero_pow two_ne_zero, zero_add]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [walshCoeff_sub_const]
    simp [Finset.ne_of_mem_erase hS]
  rw [hterm, sum_erase_empty_by_card]
  rfl

/-- Source: weinberger1991, sec. 2–3. -/
noncomputable def neighborCov {L : ℕ} (f : Hypercube L → ℝ) : ℝ :=
  (∑ x : Hypercube L, ∑ i : Fin L,
    (f x - landscapeMean f) * (f (flip x i) - landscapeMean f)) /
      ((2 : ℝ) ^ L * (L : ℝ))

private theorem sum_sign_mem {L : ℕ} (S : Finset (Fin L)) :
    ∑ i : Fin L, (if i ∈ S then (-1 : ℝ) else 1) = (L : ℝ) - 2 * (S.card : ℝ) := by
  have h1 :
      ∑ i : Fin L, (if i ∈ S then (-1 : ℝ) else 1) =
        ∑ i : Fin L, (1 - if i ∈ S then (2 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  ring

private theorem walshCoeff_neighborAvg {L : ℕ} (hL : L ≠ 0) (g : Hypercube L → ℝ)
    (S : Finset (Fin L)) :
    walshCoeff (fun x => (∑ i : Fin L, g (flip x i)) / (L : ℝ)) S =
      (1 - 2 * (S.card : ℝ) / (L : ℝ)) * walshCoeff g S := by
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL
  unfold walshCoeff
  have hinner :
      ∑ x : Hypercube L, ((∑ i : Fin L, g (flip x i)) / (L : ℝ)) * walshChar S x =
        ((L : ℝ) - 2 * (S.card : ℝ)) / (L : ℝ) * ∑ x : Hypercube L, g x * walshChar S x := by
    calc
      ∑ x : Hypercube L, ((∑ i : Fin L, g (flip x i)) / (L : ℝ)) * walshChar S x
          = (∑ x : Hypercube L, ∑ i : Fin L, g (flip x i) * walshChar S x) / (L : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [div_mul_eq_mul_div, Finset.sum_mul]
      _ = (∑ i : Fin L, ∑ x : Hypercube L, g (flip x i) * walshChar S x) / (L : ℝ) := by
        rw [Finset.sum_comm]
      _ = (∑ i : Fin L, (if i ∈ S then (-1 : ℝ) else 1) *
            ∑ y : Hypercube L, g y * walshChar S y) / (L : ℝ) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        calc
          ∑ x : Hypercube L, g (flip x i) * walshChar S x
              = ∑ y : Hypercube L, g (flip (flip y i) i) * walshChar S (flip y i) :=
            (Equiv.sum_comp (flip_involutive i).toPerm
              (fun x => g (flip x i) * walshChar S x)).symm
          _ = ∑ y : Hypercube L,
                (if i ∈ S then (-1 : ℝ) else 1) * (g y * walshChar S y) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [flip_flip, walshChar_flip]
            ring
          _ = (if i ∈ S then (-1 : ℝ) else 1) *
                ∑ y : Hypercube L, g y * walshChar S y := (Finset.mul_sum _ _ _).symm
      _ = ((∑ i : Fin L, if i ∈ S then (-1 : ℝ) else 1) *
            ∑ y : Hypercube L, g y * walshChar S y) / (L : ℝ) := by
        rw [← Finset.sum_mul]
      _ = ((L : ℝ) - 2 * (S.card : ℝ)) / (L : ℝ) *
            ∑ y : Hypercube L, g y * walshChar S y := by
        rw [sum_sign_mem, mul_div_right_comm]
  rw [hinner, mul_div_assoc, sub_div, div_self hL']

/-- Source: weinberger1991, sec. 2–3. -/
theorem landscape_autocorrelation_walsh {L : ℕ} (f : Hypercube L → ℝ) :
    neighborCov f =
      ∑ k ∈ Finset.Icc 1 L, (1 - 2 * (k : ℝ) / (L : ℝ)) * epistaticVarOrder f k := by
  by_cases hL : L = 0
  · subst hL
    simp [neighborCov]
  · let g : Hypercube L → ℝ := fun x => f x - landscapeMean f
    have hcov :
        neighborCov f =
          (∑ x : Hypercube L, g x * ((∑ i : Fin L, g (flip x i)) / (L : ℝ))) / (2 : ℝ) ^ L := by
      unfold neighborCov
      rw [mul_comm ((2 : ℝ) ^ L), ← div_div]
      congr 1
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum, mul_div_assoc]
    rw [hcov, walsh_plancherel]
    have hrew :
        ∑ S : Finset (Fin L),
          walshCoeff g S * walshCoeff (fun x => (∑ i : Fin L, g (flip x i)) / (L : ℝ)) S =
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin L))).erase ∅,
            (1 - 2 * (S.card : ℝ) / (L : ℝ)) * walshCoeff f S ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅)]
      have h0 : walshCoeff g ∅ = 0 := by
        dsimp only [g]
        rw [walshCoeff_sub_const]
        simp [walshCoeff_empty]
      rw [h0, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [walshCoeff_neighborAvg hL]
      have hcoeff : walshCoeff g S = walshCoeff f S := by
        dsimp only [g]
        rw [walshCoeff_sub_const]
        simp [Finset.ne_of_mem_erase hS]
      rw [hcoeff]
      ring
    rw [hrew, sum_erase_empty_by_card]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [epistaticVarOrder, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [(Finset.mem_filter.mp hS).2]

/-- Source: poelwijk_tanase_nicola2011, sec. 2. -/
def IsStrictLocalMax {L : ℕ} (f : Hypercube L → ℝ) (x : Hypercube L) : Prop :=
  ∀ i : Fin L, f (flip x i) < f x

/-- Source: poelwijk_tanase_nicola2011, sec. 2. -/
def HasReciprocalSignEpistasis {L : ℕ} (f : Hypercube L → ℝ) : Prop :=
  ∃ (x : Hypercube L) (i j : Fin L), i ≠ j ∧
    f (flip x i) < f x ∧ f (flip x j) < f x ∧
    f (flip x i) < f (flip (flip x i) j) ∧ f (flip x j) < f (flip (flip x i) j)

theorem hasReciprocalSignEpistasis_iff_sign_reversal {L : ℕ} (f : Hypercube L → ℝ) :
    HasReciprocalSignEpistasis f ↔
      ∃ (x : Hypercube L) (i j : Fin L), i ≠ j ∧
        (f (flip x i) - f x) * (f (flip (flip x i) j) - f (flip x j)) < 0 ∧
        (f (flip x j) - f x) * (f (flip (flip x i) j) - f (flip x i)) < 0 := by
  constructor
  · rintro ⟨x, i, j, hij, h1, h2, h3, h4⟩
    refine ⟨x, i, j, hij, ?_, ?_⟩
    · exact mul_neg_of_neg_of_pos (sub_neg.mpr h1) (sub_pos.mpr h4)
    · exact mul_neg_of_neg_of_pos (sub_neg.mpr h2) (sub_pos.mpr h3)
  · rintro ⟨x, i, j, hij, hI, hJ⟩
    rcases mul_neg_iff.mp hI with ⟨h1, h4⟩ | ⟨h1, h4⟩
    · rcases mul_neg_iff.mp hJ with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · refine ⟨flip x i, i, j, hij, ?_, ?_, ?_, ?_⟩
        · rw [flip_flip]; linarith
        · linarith
        · rw [flip_flip]; linarith
        · rw [flip_flip]; linarith
      · linarith
    · rcases mul_neg_iff.mp hJ with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · linarith
      · exact ⟨x, i, j, hij, sub_neg.mp h1, sub_neg.mp h2, sub_pos.mp h3, sub_pos.mp h4⟩

private def Adj {L : ℕ} (u v : Hypercube L) : Prop :=
  ∃ i : Fin L, flip u i = v

private theorem adj_symm {L : ℕ} {u v : Hypercube L} (h : Adj u v) : Adj v u := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨i, flip_flip u i⟩

private inductive IsWalk {L : ℕ} : Hypercube L → Hypercube L → List (Hypercube L) → Prop
  | nil (x : Hypercube L) : IsWalk x x [x]
  | cons {x y z : Hypercube L} {rest : List (Hypercube L)}
      (hxy : Adj x y) (hw : IsWalk y z rest) : IsWalk x z (x :: rest)

private theorem isWalk_mem_left {L : ℕ} {p q : Hypercube L} {W : List (Hypercube L)}
    (h : IsWalk p q W) : p ∈ W := by
  cases h <;> simp

private theorem isWalk_mem_right {L : ℕ} {p q : Hypercube L} {W : List (Hypercube L)}
    (h : IsWalk p q W) : q ∈ W := by
  induction h with
  | nil => simp
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

private theorem isWalk_append {L : ℕ} {a b c : Hypercube L} {W₁ W₂ : List (Hypercube L)}
    (h₁ : IsWalk a b W₁) (h₂ : IsWalk b c W₂) :
    IsWalk a c (W₁.dropLast ++ W₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | @cons x y z rest hxy hw ih =>
    have hne : rest ≠ [] := by
      cases hw <;> simp
    rw [List.dropLast_cons_of_ne_nil hne, List.cons_append]
    exact IsWalk.cons hxy (ih h₂)

private theorem exists_walk {L : ℕ} (p q : Hypercube L) :
    ∃ W : List (Hypercube L), IsWalk p q W := by
  suffices h : ∀ n (p : Hypercube L),
      (Finset.univ.filter (fun i : Fin L => p i ≠ q i)).card = n →
      ∃ W : List (Hypercube L), IsWalk p q W from h _ p rfl
  intro n
  induction n with
  | zero =>
    intro p hp
    have heq : p = q := by
      funext i
      by_contra hne
      have hmem : i ∈ Finset.univ.filter (fun j : Fin L => p j ≠ q j) := by simp [hne]
      have hpos : 0 < (Finset.univ.filter (fun j : Fin L => p j ≠ q j)).card :=
        Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    subst heq
    exact ⟨[p], IsWalk.nil p⟩
  | succ n ih =>
    intro p hp
    have hne : (Finset.univ.filter (fun i : Fin L => p i ≠ q i)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hne
    have hpi : p i ≠ q i := (Finset.mem_filter.mp hi).2
    have hsub :
        Finset.univ.filter (fun j : Fin L => flip p i j ≠ q j) =
          (Finset.univ.filter (fun j : Fin L => p j ≠ q j)).erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
      by_cases hji : j = i
      · subst hji
        rw [flip_apply_self]
        cases hpj : p j <;> cases hqj : q j <;> simp_all
      · rw [flip_apply_ne p hji]
        exact ⟨fun h => ⟨hji, h⟩, fun h => h.2⟩
    have hcard :
        (Finset.univ.filter (fun j : Fin L => flip p i j ≠ q j)).card = n := by
      rw [hsub, Finset.card_erase_of_mem hi, hp]
      omega
    obtain ⟨W, hW⟩ := ih (flip p i) hcard
    exact ⟨p :: W, IsWalk.cons ⟨i, rfl⟩ hW⟩

private theorem isWalk_split_mem {L : ℕ} {p q u : Hypercube L} {W : List (Hypercube L)}
    (hW : IsWalk p q W) (hu : u ∈ W) :
    ∃ W₁ W₂ : List (Hypercube L),
      IsWalk p u W₁ ∧ IsWalk u q W₂ ∧ W = W₁.dropLast ++ W₂ := by
  induction hW with
  | nil x =>
    simp only [List.mem_singleton] at hu
    subst hu
    exact ⟨[u], [u], IsWalk.nil u, IsWalk.nil u, rfl⟩
  | cons hxy hw ih =>
    rename_i x y z rest
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact ⟨[u], u :: rest, IsWalk.nil u, IsWalk.cons hxy hw, rfl⟩
    · obtain ⟨W₁, W₂, h₁, h₂, hEq⟩ := ih hmem
      have hne : W₁ ≠ [] := by cases h₁ <;> simp
      refine ⟨x :: W₁, W₂, IsWalk.cons hxy h₁, h₂, ?_⟩
      rw [List.dropLast_cons_of_ne_nil hne, List.cons_append, ← hEq]

private theorem exists_nodup_subwalk {L : ℕ} {p q : Hypercube L} {W : List (Hypercube L)}
    (hW : IsWalk p q W) :
    ∃ W' : List (Hypercube L), IsWalk p q W' ∧ W'.Nodup ∧ ∀ v ∈ W', v ∈ W := by
  suffices h : ∀ n (p : Hypercube L) (W : List (Hypercube L)), W.length ≤ n → IsWalk p q W →
      ∃ W' : List (Hypercube L), IsWalk p q W' ∧ W'.Nodup ∧ ∀ v ∈ W', v ∈ W from
    h W.length p W le_rfl hW
  intro n
  induction n with
  | zero =>
    intro p W hlen hW
    cases hW <;> simp at hlen
  | succ n ih =>
    intro p W hlen hW
    cases hW with
    | nil =>
      exact ⟨[q], IsWalk.nil q, by simp, fun v hv => hv⟩
    | cons hxy hw =>
      rename_i y rest
      by_cases hx : p ∈ rest
      · obtain ⟨W₁, W₂, _, h₂, hEq⟩ := isWalk_split_mem hw hx
        have hlen₂ : W₂.length ≤ n := by
          have h1 : W₂.length ≤ rest.length := by
            rw [hEq, List.length_append]
            omega
          simp only [List.length_cons] at hlen
          omega
        obtain ⟨W', hW', hnd, hsub⟩ := ih p W₂ hlen₂ h₂
        refine ⟨W', hW', hnd, fun v hv => List.mem_cons_of_mem p ?_⟩
        rw [hEq]
        exact List.mem_append_right _ (hsub v hv)
      · have hlenr : rest.length ≤ n := by
          simp only [List.length_cons] at hlen
          omega
        obtain ⟨W', hW', hnd, hsub⟩ := ih y rest hlenr hw
        refine ⟨p :: W', IsWalk.cons hxy hW', ?_, ?_⟩
        · rw [List.nodup_cons]
          exact ⟨fun h => hx (hsub p h), hnd⟩
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hmem
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem p (hsub v hmem)

private theorem isWalk_interior_neighbors {L : ℕ} {p q s : Hypercube L} {W : List (Hypercube L)}
    (hW : IsWalk p q W) (hnd : W.Nodup) (hs : s ∈ W) (hsp : s ≠ p) (hsq : s ≠ q) :
    ∃ (a b : Hypercube L) (W₁ W₂ : List (Hypercube L)),
      Adj a s ∧ Adj s b ∧ a ≠ b ∧
      IsWalk p a W₁ ∧ IsWalk b q W₂ ∧
      (∀ v ∈ W₁, v ∈ W ∧ v ≠ s) ∧ (∀ v ∈ W₂, v ∈ W ∧ v ≠ s) := by
  induction hW with
  | nil x =>
    simp only [List.mem_singleton] at hs
    exact absurd hs hsp
  | @cons x y z rest hxy hw ih =>
    have hnd_cons := List.nodup_cons.mp hnd
    have hx_not_rest : x ∉ rest := hnd_cons.1
    have hnd_rest : rest.Nodup := hnd_cons.2
    rcases List.mem_cons.mp hs with rfl | hs_rest
    · exact absurd rfl hsp
    · by_cases hsy : s = y
      · subst hsy
        cases hw with
        | nil => exact absurd rfl hsq
        | @cons _ b _ tail hsb htail =>
          have hnd_tail := List.nodup_cons.mp hnd_rest
          have hs_not_tail : s ∉ tail := hnd_tail.1
          have hxb : x ≠ b := fun h =>
            hx_not_rest (h ▸ List.mem_cons_of_mem s (isWalk_mem_left htail))
          refine ⟨x, b, [x], tail, hxy, hsb, hxb, IsWalk.nil x, htail, ?_, ?_⟩
          · intro v hv
            simp only [List.mem_singleton] at hv
            subst hv
            exact ⟨List.mem_cons_self, Ne.symm hsp⟩
          · intro v hv
            refine ⟨List.mem_cons_of_mem x (List.mem_cons_of_mem s hv), ?_⟩
            intro hvs
            subst hvs
            exact hs_not_tail hv
      · obtain ⟨a, b, W₁, W₂, has, hsb, hab, hW₁, hW₂, hsub₁, hsub₂⟩ :=
          ih hnd_rest hs_rest hsy hsq
        refine ⟨a, b, x :: W₁, W₂, has, hsb, hab, IsWalk.cons hxy hW₁, hW₂, ?_, ?_⟩
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv₁
          · exact ⟨List.mem_cons_self, Ne.symm hsp⟩
          · exact ⟨List.mem_cons_of_mem x (hsub₁ v hv₁).1, (hsub₁ v hv₁).2⟩
        · intro v hv
          exact ⟨List.mem_cons_of_mem x (hsub₂ v hv).1, (hsub₂ v hv).2⟩

private theorem isWalk_second_adj {L : ℕ} {p q : Hypercube L} {W : List (Hypercube L)}
    (hW : IsWalk p q W) (hpq : p ≠ q) :
    ∃ u ∈ W, Adj p u := by
  cases hW with
  | nil => exact absurd rfl hpq
  | @cons _ y _ _ hpy hw =>
    exact ⟨y, List.mem_cons_of_mem p (isWalk_mem_left hw), hpy⟩

private theorem isWalk_penultimate_adj {L : ℕ} {p q : Hypercube L} {W : List (Hypercube L)}
    (hW : IsWalk p q W) (hpq : p ≠ q) :
    ∃ u ∈ W, Adj u q := by
  induction hW with
  | nil => exact absurd rfl hpq
  | @cons x y z rest hxy hw ih =>
    by_cases hyz : y = z
    · subst hyz
      exact ⟨x, List.mem_cons_self, hxy⟩
    · obtain ⟨u, hu, huq⟩ := ih hyz
      exact ⟨u, List.mem_cons_of_mem x hu, huq⟩

/-- Source: poelwijk_tanase_nicola2011, sec. 2. -/
theorem reciprocal_sign_epistasis_of_two_local_maxima {L : ℕ} {f : Hypercube L → ℝ}
    (hf : Function.Injective f) {p q : Hypercube L} (hpq : p ≠ q)
    (hp : IsStrictLocalMax f p) (hq : IsStrictLocalMax f q) :
    HasReciprocalSignEpistasis f := by
  classical
  let T : Finset ℝ :=
    (Finset.univ.image f).filter
      (fun y => ∃ W : List (Hypercube L), IsWalk p q W ∧ ∀ v ∈ W, y ≤ f v)
  have hT_nonempty : T.Nonempty := by
    obtain ⟨W₀, hW₀⟩ := exists_walk p q
    have hW₀_ne : W₀.toFinset.Nonempty := ⟨p, List.mem_toFinset.mpr (isWalk_mem_left hW₀)⟩
    obtain ⟨u, hu, hmin⟩ := W₀.toFinset.exists_min_image f hW₀_ne
    refine ⟨f u, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ u), W₀, hW₀, ?_⟩⟩
    intro v hv
    exact hmin v (List.mem_toFinset.mpr hv)
  let yStar : ℝ := T.max' hT_nonempty
  have hyStar_mem : yStar ∈ T := Finset.max'_mem T hT_nonempty
  obtain ⟨hyStar_img, W₀, hW₀, hW₀_ge⟩ := Finset.mem_filter.mp hyStar_mem
  obtain ⟨s, _, hs_eq⟩ := Finset.mem_image.mp hyStar_img
  obtain ⟨W, hW, hnd, hW_sub⟩ := exists_nodup_subwalk hW₀
  have hW_ge : ∀ v ∈ W, f s ≤ f v := fun v hv => hs_eq.symm ▸ hW₀_ge v (hW_sub v hv)
  have hstrict_contradiction :
      ∀ W' : List (Hypercube L), IsWalk p q W' → (∀ v ∈ W', f s < f v) → False := by
    intro W' hW' hgt
    have hW'_ne : W'.toFinset.Nonempty := ⟨p, List.mem_toFinset.mpr (isWalk_mem_left hW')⟩
    obtain ⟨u, hu, hmin⟩ := W'.toFinset.exists_min_image f hW'_ne
    have hfu_mem : f u ∈ T := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ u), W', hW', ?_⟩
      intro v hv
      exact hmin v (List.mem_toFinset.mpr hv)
    have hle : f u ≤ yStar := Finset.le_max' T (f u) hfu_mem
    have hlt : f s < f u := hgt u (List.mem_toFinset.mp hu)
    linarith
  have hs_mem : s ∈ W := by
    by_contra hs_not
    refine hstrict_contradiction W hW fun v hv => ?_
    exact lt_of_le_of_ne (hW_ge v hv) fun heq => hs_not (hf heq ▸ hv)
  have hsp : s ≠ p := by
    intro h
    subst h
    obtain ⟨u, hu, ⟨i, rfl⟩⟩ := isWalk_second_adj hW hpq
    have hle := hW_ge (flip s i) hu
    have hlt := hp i
    linarith
  have hsq : s ≠ q := by
    intro h
    subst h
    obtain ⟨u, hu, huq⟩ := isWalk_penultimate_adj hW hpq
    obtain ⟨i, rfl⟩ := adj_symm huq
    have hle := hW_ge (flip s i) hu
    have hlt := hq i
    linarith
  obtain ⟨a, b, W₁, W₂, has, hsb, hab, hW₁, hW₂, hsub₁, hsub₂⟩ :=
    isWalk_interior_neighbors hW hnd hs_mem hsp hsq
  obtain ⟨i, rfl⟩ := adj_symm has
  obtain ⟨j, rfl⟩ := hsb
  have hij : i ≠ j := fun h => hab (by subst h; rfl)
  let w : Hypercube L := flip (flip s i) j
  have hwa : Adj (flip s i) w := ⟨j, rfl⟩
  have hwb : Adj w (flip s j) := ⟨i, by rw [flip_comm, flip_flip]⟩
  have hfa : f s < f (flip s i) :=
    lt_of_le_of_ne (hW_ge _ (hsub₁ _ (isWalk_mem_right hW₁)).1)
      (fun heq => (hsub₁ _ (isWalk_mem_right hW₁)).2 (hf heq.symm))
  have hfb : f s < f (flip s j) :=
    lt_of_le_of_ne (hW_ge _ (hsub₂ _ (isWalk_mem_left hW₂)).1)
      (fun heq => (hsub₂ _ (isWalk_mem_left hW₂)).2 (hf heq.symm))
  have hfw_le : f w ≤ f s := by
    by_contra hlt
    push Not at hlt
    let W_mid : List (Hypercube L) := flip s i :: w :: W₂
    have hW_mid : IsWalk (flip s i) q W_mid := IsWalk.cons hwa (IsWalk.cons hwb hW₂)
    let W_alt : List (Hypercube L) := W₁.dropLast ++ W_mid
    have hW_alt : IsWalk p q W_alt := isWalk_append hW₁ hW_mid
    refine hstrict_contradiction W_alt hW_alt fun v hv => ?_
    rcases List.mem_append.mp hv with hv₁ | hv₂
    · have hvW₁ : v ∈ W₁ := List.dropLast_subset W₁ hv₁
      exact lt_of_le_of_ne (hW_ge v (hsub₁ v hvW₁).1)
        (fun heq => (hsub₁ v hvW₁).2 (hf heq.symm))
    · rcases List.mem_cons.mp hv₂ with rfl | hv₃
      · exact hfa
      · rcases List.mem_cons.mp hv₃ with rfl | hv₄
        · exact hlt
        · exact lt_of_le_of_ne (hW_ge v (hsub₂ v hv₄).1)
            (fun heq => (hsub₂ v hv₄).2 (hf heq.symm))
  have hws : w ≠ s := by
    intro h
    have hi := congrFun h i
    dsimp only [w] at hi
    rw [flip_apply_ne (flip s i) hij, flip_apply_self] at hi
    cases hs_i : s i <;> simp [hs_i] at hi
  have hfw : f w < f s := lt_of_le_of_ne hfw_le (fun heq => hws (hf heq))
  refine ⟨flip s i, i, j, hij, ?_, ?_, ?_, ?_⟩
  · rw [flip_flip]; exact hfa
  · exact lt_trans hfw hfa
  · rw [flip_flip]; exact hfb
  · rw [flip_flip]; exact lt_trans hfw hfb

/-- Source: poelwijk_tanase_nicola2011, sec. 2. -/
theorem two_locus_multipeak_iff_rse {f : Hypercube 2 → ℝ} (hf : Function.Injective f) :
    (∃ p q : Hypercube 2, p ≠ q ∧ IsStrictLocalMax f p ∧ IsStrictLocalMax f q) ↔
      HasReciprocalSignEpistasis f := by
  constructor
  · rintro ⟨p, q, hpq, hp, hq⟩
    exact reciprocal_sign_epistasis_of_two_local_maxima hf hpq hp hq
  · rintro ⟨x, i, j, hij, h1, h2, h3, h4⟩
    let q : Hypercube 2 := flip (flip x i) j
    have hxq : x ≠ q := by
      intro h
      have hi := congrFun h i
      dsimp only [q] at hi
      rw [flip_apply_ne (flip x i) hij, flip_apply_self] at hi
      cases hx : x i <;> simp [hx] at hi
    have hcover : ∀ k : Fin 2, k = i ∨ k = j := by
      intro k
      fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all
    refine ⟨x, q, hxq, ?_, ?_⟩
    · intro k
      rcases hcover k with rfl | rfl
      · exact h1
      · exact h2
    · intro k
      rcases hcover k with rfl | rfl
      · dsimp only [q]
        rw [flip_comm, flip_flip]
        exact h4
      · dsimp only [q]
        rw [flip_flip]
        exact h3

private def closedNbhd {L : ℕ} (x : Hypercube L) : Finset (Hypercube L) :=
  insert x (Finset.univ.image (flip x))

private theorem mem_closedNbhd_self {L : ℕ} (x : Hypercube L) : x ∈ closedNbhd x :=
  Finset.mem_insert_self x _

private theorem mem_closedNbhd_flip {L : ℕ} (x : Hypercube L) (i : Fin L) :
    flip x i ∈ closedNbhd x :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem (flip x) (Finset.mem_univ i))

private theorem card_closedNbhd {L : ℕ} (x : Hypercube L) :
    (closedNbhd x).card = L + 1 := by
  unfold closedNbhd
  have hnot : x ∉ Finset.univ.image (flip x) := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact flip_ne_self x i hi
  rw [Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ (fun _ _ h => flip_inj_locus x h),
    Finset.card_univ, Fintype.card_fin]

private theorem isStrictLocalMax_iff_closedNbhd {L : ℕ} (f : Hypercube L → ℝ) (x : Hypercube L) :
    IsStrictLocalMax f x ↔ ∀ z ∈ closedNbhd x, z ≠ x → f z < f x := by
  constructor
  · intro hx z hz hzx
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact absurd rfl hzx
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz'
      exact hx i
  · intro h i
    exact h (flip x i) (mem_closedNbhd_flip x i) (flip_ne_self x i)

/-- Source: kingman1978_selection, sec. 1; kauffman_levin1987, p. 17. -/
noncomputable def localMaxCount {L : ℕ} (f : Hypercube L → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x : Hypercube L => IsStrictLocalMax f x)).card

/-- Source: kingman1978_selection, sec. 1; kauffman_levin1987, p. 17. -/
theorem house_of_cards_expected_optima_perm {L : ℕ} {r : Hypercube L → ℝ}
    (hr : Function.Injective r) :
    (∑ σ : Equiv.Perm (Hypercube L), (localMaxCount (r ∘ σ) : ℝ)) /
        (Fintype.card (Equiv.Perm (Hypercube L)) : ℝ) =
      (2 : ℝ) ^ L / ((L : ℝ) + 1) := by
  classical
  have hpoint : ∀ x : Hypercube L,
      (L + 1) * (Finset.univ.filter
        (fun σ : Equiv.Perm (Hypercube L) => IsStrictLocalMax (r ∘ σ) x)).card =
        Fintype.card (Equiv.Perm (Hypercube L)) := by
    intro x
    let A : Hypercube L → Finset (Equiv.Perm (Hypercube L)) := fun y =>
      Finset.univ.filter (fun σ : Equiv.Perm (Hypercube L) =>
        ∀ z ∈ closedNbhd x, z ≠ y → r (σ z) < r (σ y))
    have hAx : A x = Finset.univ.filter
        (fun σ : Equiv.Perm (Hypercube L) => IsStrictLocalMax (r ∘ σ) x) := by
      ext σ
      simp [A, isStrictLocalMax_iff_closedNbhd]
    have hcard_eq : ∀ y ∈ closedNbhd x, (A y).card = (A x).card := by
      intro y hy
      refine Finset.card_bij (fun σ _ => σ * Equiv.swap x y) ?_ ?_ ?_
      · intro σ hσ
        have hσ' := (Finset.mem_filter.mp hσ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz hzx => ?_⟩
        have hswap_mem : Equiv.swap x y z ∈ closedNbhd x := by
          by_cases hzx' : z = x
          · exact absurd hzx' hzx
          · by_cases hzy : z = y
            · subst hzy; rw [Equiv.swap_apply_right]; exact mem_closedNbhd_self x
            · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]; exact hz
        have hswap_ne : Equiv.swap x y z ≠ y := by
          intro h
          have := Equiv.swap_apply_left x y
          exact hzx ((Equiv.swap x y).injective (h.trans this.symm))
        simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_left] using hσ' _ hswap_mem hswap_ne
      · intro σ₁ _ σ₂ _ h
        exact mul_right_cancel h
      · intro τ hτ
        refine ⟨τ * Equiv.swap x y, ?_, by simp [mul_assoc]⟩
        have hτ' := (Finset.mem_filter.mp hτ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz hzy => ?_⟩
        have hswap_mem : Equiv.swap x y z ∈ closedNbhd x := by
          by_cases hzx : z = x
          · subst hzx; rw [Equiv.swap_apply_left]; exact hy
          · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]; exact hz
        have hswap_ne : Equiv.swap x y z ≠ x := by
          intro h
          have := Equiv.swap_apply_right x y
          exact hzy ((Equiv.swap x y).injective (h.trans this.symm))
        simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_right] using hτ' _ hswap_mem hswap_ne
    have hdisj : Set.PairwiseDisjoint (↑(closedNbhd x) : Set (Hypercube L)) A := by
      intro y₁ hy₁ y₂ hy₂ hne
      change Disjoint (A y₁) (A y₂)
      rw [Finset.disjoint_left]
      intro σ h₁ h₂
      have hlt₁ := (Finset.mem_filter.mp h₁).2 y₂ hy₂ (Ne.symm hne)
      have hlt₂ := (Finset.mem_filter.mp h₂).2 y₁ hy₁ hne
      linarith
    have hunion : (closedNbhd x).biUnion A = Finset.univ := by
      ext σ
      simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
      obtain ⟨y, hy, hmax⟩ :=
        (closedNbhd x).exists_max_image (r ∘ σ) ⟨x, mem_closedNbhd_self x⟩
      refine ⟨y, hy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz hzy => ?_⟩⟩
      exact lt_of_le_of_ne (hmax z hz) (fun heq => hzy (σ.injective (hr heq)))
    have htot := Finset.card_biUnion hdisj
    rw [hunion, Finset.card_univ] at htot
    calc
      (L + 1) * (Finset.univ.filter
          (fun σ : Equiv.Perm (Hypercube L) => IsStrictLocalMax (r ∘ σ) x)).card
          = (closedNbhd x).card * (A x).card := by rw [card_closedNbhd, hAx]
      _ = ∑ y ∈ closedNbhd x, (A y).card := by
        rw [Finset.sum_congr rfl hcard_eq, Finset.sum_const, smul_eq_mul]
      _ = Fintype.card (Equiv.Perm (Hypercube L)) := htot.symm
  have hdouble :
      ∑ σ : Equiv.Perm (Hypercube L), localMaxCount (r ∘ σ) =
        ∑ x : Hypercube L,
          (Finset.univ.filter
            (fun σ : Equiv.Perm (Hypercube L) => IsStrictLocalMax (r ∘ σ) x)).card := by
    simp only [localMaxCount, Finset.card_filter]
    exact Finset.sum_comm
  have hnat :
      (L + 1) * ∑ σ : Equiv.Perm (Hypercube L), localMaxCount (r ∘ σ) =
        2 ^ L * Fintype.card (Equiv.Perm (Hypercube L)) := by
    rw [hdouble, Finset.mul_sum]
    calc
      ∑ x : Hypercube L, (L + 1) *
          (Finset.univ.filter
            (fun σ : Equiv.Perm (Hypercube L) => IsStrictLocalMax (r ∘ σ) x)).card
          = ∑ _x : Hypercube L, Fintype.card (Equiv.Perm (Hypercube L)) :=
        Finset.sum_congr rfl fun x _ => hpoint x
      _ = 2 ^ L * Fintype.card (Equiv.Perm (Hypercube L)) := by
        rw [Finset.sum_const, Finset.card_univ, card_hypercube, smul_eq_mul]
  have hreal :
      ((L : ℝ) + 1) * ∑ σ : Equiv.Perm (Hypercube L), (localMaxCount (r ∘ σ) : ℝ) =
        (2 : ℝ) ^ L * (Fintype.card (Equiv.Perm (Hypercube L)) : ℝ) := by
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) hnat
    push_cast at hcast
    exact hcast
  have hL1 : (L : ℝ) + 1 ≠ 0 := by positivity
  have hperm_pos : 0 < Fintype.card (Equiv.Perm (Hypercube L)) :=
    Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩
  have hperm : (Fintype.card (Equiv.Perm (Hypercube L)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hperm_pos)
  rw [div_eq_div_iff hperm hL1]
  linarith

private theorem measure_pi_eq_coord_zero {L : ℕ}
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {u v : Hypercube L} (huv : u ≠ v) :
    (Measure.pi fun _ : Hypercube L => ν) {f : Hypercube L → ℝ | f u = f v} = 0 := by
  let p : Hypercube L → Prop := fun w => w = u
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Hypercube L => ν) p
  let T : Set ((Subtype p → ℝ) × ({w : Hypercube L // ¬ p w} → ℝ)) :=
    {q | q.1 ⟨u, rfl⟩ = q.2 ⟨v, huv.symm⟩}
  have hT_meas : MeasurableSet T :=
    measurableSet_eq_fun
      ((measurable_pi_apply (⟨u, rfl⟩ : Subtype p)).comp measurable_fst)
      ((measurable_pi_apply (⟨v, huv.symm⟩ : {w : Hypercube L // ¬ p w})).comp measurable_snd)
  have hpre :
      MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Hypercube L => ℝ) p ⁻¹' T =
        {f : Hypercube L → ℝ | f u = f v} := by
    ext f
    rfl
  rw [← hpre, hmp.measure_preimage hT_meas.nullMeasurableSet, Measure.prod_apply_symm hT_meas]
  refine (lintegral_congr fun g => ?_).trans lintegral_zero
  let : Unique (Subtype p) :=
    { default := ⟨u, rfl⟩, uniq := fun ⟨w, hw⟩ => Subtype.ext hw }
  have hpi :
      (@Measure.pi (Subtype p) (fun _ => ℝ) (Subtype.fintype p) _ fun _ => ν) =
        (@Measure.pi (Subtype p) (fun _ => ℝ) inferInstance _ fun _ => ν) := by
    congr 1
    exact Subsingleton.elim _ _
  rw [hpi]
  let e₁ := MeasurableEquiv.piUnique (fun _ : Subtype p => ℝ)
  have hmp₁ : MeasurePreserving e₁ (Measure.pi fun _ : Subtype p => ν) ν :=
    measurePreserving_piUnique (fun _ : Subtype p => ν)
  have hpre₁ : e₁ ⁻¹' {g ⟨v, huv.symm⟩} = (fun h => (h, g)) ⁻¹' T := by
    ext h
    rfl
  rw [← hpre₁, hmp₁.measure_preimage (measurableSet_singleton _).nullMeasurableSet,
    measure_singleton]

/-- Source: kingman1978_selection, sec. 1; kauffman_levin1987, p. 17. -/
theorem house_of_cards_expected_optima_iid {L : ℕ}
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∫ f, (localMaxCount f : ℝ) ∂(Measure.pi fun _ : Hypercube L => ν) =
      (2 : ℝ) ^ L / ((L : ℝ) + 1) := by
  classical
  let μ : Measure (Hypercube L → ℝ) := Measure.pi fun _ : Hypercube L => ν
  let E : Hypercube L → Set (Hypercube L → ℝ) := fun x =>
    {f | IsStrictLocalMax f x}
  have hE_meas : ∀ x : Hypercube L, MeasurableSet (E x) := by
    intro x
    have hEq : E x = ⋂ i : Fin L, {f : Hypercube L → ℝ | f (flip x i) < f x} := by
      ext f
      simp [E, IsStrictLocalMax]
    rw [hEq]
    exact MeasurableSet.iInter fun i =>
      measurableSet_lt (measurable_pi_apply (flip x i)) (measurable_pi_apply x)
  have hE_prob : ∀ x : Hypercube L, μ (E x) = ((L + 1 : ℕ) : ENNReal)⁻¹ := by
    intro x
    let B : Hypercube L → Set (Hypercube L → ℝ) := fun y =>
      {f | ∀ z ∈ closedNbhd x, z ≠ y → f z < f y}
    have hB_meas : ∀ y : Hypercube L, MeasurableSet (B y) := by
      intro y
      have hEq : B y = ⋂ z ∈ closedNbhd x, ⋂ (_ : z ≠ y),
          {f : Hypercube L → ℝ | f z < f y} := by
        ext f
        simp [B]
      rw [hEq]
      exact Finset.measurableSet_biInter _ fun z _ =>
        MeasurableSet.iInter fun _ =>
          measurableSet_lt (measurable_pi_apply z) (measurable_pi_apply y)
    have hBx : B x = E x := by
      ext f
      exact (isStrictLocalMax_iff_closedNbhd f x).symm
    have hB_eq : ∀ y ∈ closedNbhd x, μ (B y) = μ (B x) := by
      intro y hy
      let e := MeasurableEquiv.piCongrLeft (fun _ : Hypercube L => ℝ) (Equiv.swap x y)
      have hmp : MeasurePreserving e μ μ :=
        measurePreserving_piCongrLeft (fun _ : Hypercube L => ν) (Equiv.swap x y)
      have he_apply : ∀ (f : Hypercube L → ℝ) (w : Hypercube L),
          e f w = f (Equiv.swap x y w) := by
        intro f w
        have h1 := Equiv.piCongrLeft_apply_apply (P := fun _ : Hypercube L => ℝ)
          (e := Equiv.swap x y) f (Equiv.swap x y w)
        simpa [e, MeasurableEquiv.coe_piCongrLeft] using h1
      have hpre : e ⁻¹' B y = B x := by
        ext f
        simp only [Set.mem_preimage, B, Set.mem_ofPred_eq, he_apply]
        constructor
        · intro h z hz hzx
          have hswap_mem : Equiv.swap x y z ∈ closedNbhd x := by
            by_cases hzy : z = y
            · subst hzy; rw [Equiv.swap_apply_right]; exact mem_closedNbhd_self x
            · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]; exact hz
          have hswap_ne : Equiv.swap x y z ≠ y := by
            intro heq
            exact hzx ((Equiv.swap x y).injective (heq.trans (Equiv.swap_apply_left x y).symm))
          have h1 := h (Equiv.swap x y z) hswap_mem hswap_ne
          simpa [Equiv.swap_apply_right] using h1
        · intro h z hz hzy
          have hswap_mem : Equiv.swap x y z ∈ closedNbhd x := by
            by_cases hzx : z = x
            · subst hzx; rw [Equiv.swap_apply_left]; exact hy
            · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]; exact hz
          have hswap_ne : Equiv.swap x y z ≠ x := by
            intro heq
            exact hzy ((Equiv.swap x y).injective (heq.trans (Equiv.swap_apply_right x y).symm))
          simpa [Equiv.swap_apply_right] using h (Equiv.swap x y z) hswap_mem hswap_ne
      rw [← hpre, hmp.measure_preimage (hB_meas y).nullMeasurableSet]
    have hdisj : Set.PairwiseDisjoint (↑(closedNbhd x) : Set (Hypercube L)) B := by
      intro y₁ hy₁ y₂ hy₂ hne
      change Disjoint (B y₁) (B y₂)
      rw [Set.disjoint_left]
      intro f h₁ h₂
      have hlt₁ := h₁ y₂ hy₂ (Ne.symm hne)
      have hlt₂ := h₂ y₁ hy₁ hne
      linarith
    have hcompl_zero : μ (⋃ y ∈ closedNbhd x, B y)ᶜ = 0 := by
      have hsub :
          (⋃ y ∈ closedNbhd x, B y)ᶜ ⊆
            ⋃ y ∈ closedNbhd x, ⋃ z ∈ (closedNbhd x).erase y,
              {f : Hypercube L → ℝ | f y = f z} := by
        intro f hf
        obtain ⟨y, hy, hmax⟩ := (closedNbhd x).exists_max_image f ⟨x, mem_closedNbhd_self x⟩
        have hnot : f ∉ B y := fun h => hf (Set.mem_biUnion hy h)
        simp only [B, Set.mem_ofPred_eq, not_forall, not_lt] at hnot
        obtain ⟨z, hz, hzy, hge⟩ := hnot
        have heq : f y = f z := le_antisymm hge (hmax z hz)
        exact Set.mem_biUnion hy (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hzy, hz⟩) heq)
      refine measure_mono_null hsub ?_
      refine measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr fun y _ => ?_
      refine measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr fun z hz => ?_
      exact measure_pi_eq_coord_zero ν (Ne.symm (Finset.ne_of_mem_erase hz))
    have hunion_meas : MeasurableSet (⋃ y ∈ closedNbhd x, B y) :=
      Finset.measurableSet_biUnion _ fun y _ => hB_meas y
    have hunion_one : μ (⋃ y ∈ closedNbhd x, B y) = 1 := by
      have hadd := measure_add_measure_compl hunion_meas (μ := μ)
      rw [hcompl_zero, add_zero, measure_univ] at hadd
      exact hadd
    have hsum : ∑ y ∈ closedNbhd x, μ (B y) = 1 := by
      rw [← measure_biUnion_finset hdisj (fun y _ => hB_meas y), hunion_one]
    rw [Finset.sum_congr rfl hB_eq, Finset.sum_const, card_closedNbhd, nsmul_eq_mul, hBx] at hsum
    have hL0 : ((L + 1 : ℕ) : ENNReal) ≠ 0 := by simp
    have hLtop : ((L + 1 : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top (L + 1)
    calc
      μ (E x) = ((L + 1 : ℕ) : ENNReal)⁻¹ * (((L + 1 : ℕ) : ENNReal) * μ (E x)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hL0 hLtop, one_mul]
      _ = ((L + 1 : ℕ) : ENNReal)⁻¹ := by rw [hsum, mul_one]
  have hcount : ∀ f : Hypercube L → ℝ,
      (localMaxCount f : ℝ) = ∑ x : Hypercube L, (E x).indicator (1 : (Hypercube L → ℝ) → ℝ) f := by
    intro f
    simp only [localMaxCount, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : IsStrictLocalMax f x <;> simp [E, hx]
  have hint : ∀ x : Hypercube L,
      Integrable ((E x).indicator (1 : (Hypercube L → ℝ) → ℝ)) μ := fun x =>
    (integrable_const (1 : ℝ)).indicator (hE_meas x)
  calc
    ∫ f, (localMaxCount f : ℝ) ∂μ
        = ∫ f, ∑ x : Hypercube L, (E x).indicator (1 : (Hypercube L → ℝ) → ℝ) f ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall hcount)
    _ = ∑ x : Hypercube L, ∫ f, (E x).indicator (1 : (Hypercube L → ℝ) → ℝ) f ∂μ :=
      integral_finsetSum Finset.univ fun x _ => hint x
    _ = ∑ x : Hypercube L, μ.real (E x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_indicator_one (hE_meas x)]
    _ = ∑ _x : Hypercube L, ((L : ℝ) + 1)⁻¹ := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Measure.real, hE_prob x, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_add,
        Nat.cast_one]
    _ = (2 : ℝ) ^ L / ((L : ℝ) + 1) := by
      rw [Finset.sum_const, Finset.card_univ, card_hypercube, nsmul_eq_mul, div_eq_mul_inv]
      push_cast
      rfl

/-- Source: kauffman_weinberger1989, sec. 2; weinberger1991, sec. 3. -/
structure NKStructure (L K : ℕ) where
  N : Fin L → Finset (Fin L)
  self_mem : ∀ i, i ∈ N i
  card_eq : ∀ i, (N i).card = K + 1

def nkRestrict {L K : ℕ} (S : NKStructure L K) (i : Fin L) (x : Hypercube L) :
    {j // j ∈ S.N i} → Bool :=
  fun j => x j.1

theorem nkRestrict_flip_eq_iff {L K : ℕ} (S : NKStructure L K) (i j : Fin L) (x : Hypercube L) :
    nkRestrict S i x = nkRestrict S i (flip x j) ↔ j ∉ S.N i := by
  constructor
  · intro h hj
    have hval := congrFun h ⟨j, hj⟩
    simp only [nkRestrict, flip_apply_self] at hval
    cases hx : x j <;> simp [hx] at hval
  · intro hj
    funext ⟨k, hk⟩
    have hkj : k ≠ j := fun h => hj (h ▸ hk)
    simp [nkRestrict, flip_apply_ne x hkj]

/-- Source: kauffman_weinberger1989, sec. 2; weinberger1991, sec. 3. -/
noncomputable def nkFitness {L K : ℕ} (S : NKStructure L K)
    (W : (i : Fin L) → ({j // j ∈ S.N i} → Bool) → ℝ) (x : Hypercube L) : ℝ :=
  (∑ i : Fin L, W i (nkRestrict S i x)) / (L : ℝ)

/-- Source: kauffman_weinberger1989, sec. 2; weinberger1991, sec. 3. -/
noncomputable def nkVar {L K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : NKStructure L K)
    (W : (i : Fin L) → ({j // j ∈ S.N i} → Bool) → Ω → ℝ) (μ : Measure Ω) : ℝ :=
  (∑ x : Hypercube L, Var[fun ω => nkFitness S (fun i u => W i u ω) x; μ]) / (2 : ℝ) ^ L

/-- Source: kauffman_weinberger1989, sec. 2; weinberger1991, sec. 3. -/
noncomputable def nkNeighborCov {L K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : NKStructure L K)
    (W : (i : Fin L) → ({j // j ∈ S.N i} → Bool) → Ω → ℝ) (μ : Measure Ω) : ℝ :=
  (∑ x : Hypercube L, ∑ j : Fin L,
    cov[fun ω => nkFitness S (fun i u => W i u ω) x,
        fun ω => nkFitness S (fun i u => W i u ω) (flip x j); μ]) /
    ((2 : ℝ) ^ L * (L : ℝ))

private theorem nk_pointwise_cov {L K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (S : NKStructure L K)
    (W : (i : Fin L) → ({j // j ∈ S.N i} → Bool) → Ω → ℝ)
    (σ2 : ℝ)
    (hLp : ∀ i u, MemLp (W i u) 2 μ)
    (hVar : ∀ i u, Var[W i u; μ] = σ2)
    (hCov0 : ∀ i₁ u₁ i₂ u₂, (⟨i₁, u₁⟩ : Σ i, {j // j ∈ S.N i} → Bool) ≠ ⟨i₂, u₂⟩ →
      cov[W i₁ u₁, W i₂ u₂; μ] = 0)
    (x y : Hypercube L) :
    cov[fun ω => nkFitness S (fun i u => W i u ω) x,
        fun ω => nkFitness S (fun i u => W i u ω) y; μ] =
      σ2 * ((Finset.univ.filter (fun i : Fin L => nkRestrict S i x = nkRestrict S i y)).card : ℝ) /
        (L : ℝ) ^ 2 := by
  classical
  unfold nkFitness
  rw [covariance_fun_div_left, covariance_fun_div_right,
    covariance_fun_sum_fun_sum (fun i => hLp i _) (fun j => hLp j _)]
  have hdiag :
      ∑ i : Fin L, ∑ j : Fin L, cov[W i (nkRestrict S i x), W j (nkRestrict S j y); μ] =
        ∑ i : Fin L, if nkRestrict S i x = nkRestrict S i y then σ2 else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · by_cases hEq : nkRestrict S i x = nkRestrict S i y
      · simp only [hEq, ↓reduceIte]
        rw [covariance_self (hLp i _).aemeasurable, hVar]
      · simp only [hEq, ↓reduceIte]
        refine hCov0 i _ i _ fun h => hEq ?_
        exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    · intro j _ hji
      refine hCov0 i _ j _ fun h => hji (Sigma.mk.inj_iff.mp h).1.symm
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hdiag, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
    div_div, ← sq]
  ring

theorem nkVar_eq {L K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hL : 0 < L)
    (S : NKStructure L K)
    (W : (i : Fin L) → ({j // j ∈ S.N i} → Bool) → Ω → ℝ)
    (σ2 : ℝ)
    (hLp : ∀ i u, MemLp (W i u) 2 μ)
    (hVar : ∀ i u, Var[W i u; μ] = σ2)
    (hCov0 : ∀ i₁ u₁ i₂ u₂, (⟨i₁, u₁⟩ : Σ i, {j // j ∈ S.N i} → Bool) ≠ ⟨i₂, u₂⟩ →
      cov[W i₁ u₁, W i₂ u₂; μ] = 0) :
    nkVar S W μ = σ2 / (L : ℝ) := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  have hpow : (2 : ℝ) ^ L ≠ 0 := by positivity
  unfold nkVar
  have hterm : ∀ x : Hypercube L,
      Var[fun ω => nkFitness S (fun i u => W i u ω) x; μ] = σ2 / (L : ℝ) := by
    intro x
    have hmeas : AEMeasurable (fun ω => nkFitness S (fun i u => W i u ω) x) μ := by
      unfold nkFitness
      exact (memLp_finsetSum Finset.univ fun i _ => hLp i _).aemeasurable.div_const (L : ℝ)
    rw [← covariance_self hmeas, nk_pointwise_cov S W σ2 hLp hVar hCov0 x x]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]
    field_simp [hL0]
  rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_const, Finset.card_univ, card_hypercube,
    nsmul_eq_mul]
  push_cast
  exact mul_div_cancel_left₀ _ hpow

theorem nkNeighborCov_eq {L K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hL : 0 < L)
    (S : NKStructure L K)
    (W : (i : Fin L) → ({j // j ∈ S.N i} → Bool) → Ω → ℝ)
    (σ2 : ℝ)
    (hLp : ∀ i u, MemLp (W i u) 2 μ)
    (hVar : ∀ i u, Var[W i u; μ] = σ2)
    (hCov0 : ∀ i₁ u₁ i₂ u₂, (⟨i₁, u₁⟩ : Σ i, {j // j ∈ S.N i} → Bool) ≠ ⟨i₂, u₂⟩ →
      cov[W i₁ u₁, W i₂ u₂; μ] = 0) :
    nkNeighborCov S W μ = (σ2 / (L : ℝ)) * (1 - ((K : ℝ) + 1) / (L : ℝ)) := by
  classical
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  have hpow : (2 : ℝ) ^ L ≠ 0 := by positivity
  have hKL : K + 1 ≤ L := by
    let i0 : Fin L := ⟨0, hL⟩
    have hle := Finset.card_le_univ (S.N i0)
    rw [S.card_eq i0, Fintype.card_fin] at hle
    exact hle
  have hcount_sum :
      ∑ j : Fin L,
        ((Finset.univ.filter (fun i : Fin L => j ∉ S.N i)).card : ℝ) =
        (L : ℝ) * ((L : ℝ) - ((K : ℝ) + 1)) := by
    have hnat :
        ∑ j : Fin L, (Finset.univ.filter (fun i : Fin L => j ∉ S.N i)).card =
          L * (L - (K + 1)) := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      calc
        ∑ i : Fin L, ∑ j : Fin L, (if j ∉ S.N i then 1 else 0)
            = ∑ i : Fin L, (Finset.univ \ S.N i).card := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.card_filter]
          congr 1
          ext j
          simp
        _ = ∑ _i : Fin L, (L - (K + 1)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
            S.card_eq i]
        _ = L * (L - (K + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) hnat
    rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hKL, Nat.cast_add, Nat.cast_one] at hcast
    exact hcast
  unfold nkNeighborCov
  have hinner : ∀ x : Hypercube L,
      ∑ j : Fin L,
        cov[fun ω => nkFitness S (fun i u => W i u ω) x,
            fun ω => nkFitness S (fun i u => W i u ω) (flip x j); μ] =
        σ2 * ((L : ℝ) - ((K : ℝ) + 1)) / (L : ℝ) := by
    intro x
    calc
      ∑ j : Fin L,
          cov[fun ω => nkFitness S (fun i u => W i u ω) x,
              fun ω => nkFitness S (fun i u => W i u ω) (flip x j); μ]
          = ∑ j : Fin L,
              σ2 * ((Finset.univ.filter (fun i : Fin L => j ∉ S.N i)).card : ℝ) / (L : ℝ) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [nk_pointwise_cov S W σ2 hLp hVar hCov0 x (flip x j)]
        have hfilt :
            Finset.univ.filter (fun i : Fin L => nkRestrict S i x = nkRestrict S i (flip x j)) =
              Finset.univ.filter (fun i : Fin L => j ∉ S.N i) := by
          ext i
          simp [nkRestrict_flip_eq_iff]
        rw [hfilt]
      _ = σ2 * (∑ j : Fin L,
            ((Finset.univ.filter (fun i : Fin L => j ∉ S.N i)).card : ℝ)) / (L : ℝ) ^ 2 := by
        rw [← Finset.sum_div, ← Finset.mul_sum]
      _ = σ2 * ((L : ℝ) * ((L : ℝ) - ((K : ℝ) + 1))) / (L : ℝ) ^ 2 := by
        rw [hcount_sum]
      _ = σ2 * ((L : ℝ) - ((K : ℝ) + 1)) / (L : ℝ) := by
        field_simp [hL0]
  rw [Finset.sum_congr rfl fun x _ => hinner x, Finset.sum_const, Finset.card_univ, card_hypercube,
    nsmul_eq_mul]
  push_cast
  field_simp [hpow, hL0]

/-- Source: kauffman_weinberger1989, sec. 2; weinberger1991, sec. 3. -/
theorem nk_autocorrelation {L K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hL : 0 < L)
    (S : NKStructure L K)
    (W : (i : Fin L) → ({j // j ∈ S.N i} → Bool) → Ω → ℝ)
    (σ2 : ℝ) (hσ : σ2 ≠ 0)
    (hLp : ∀ i u, MemLp (W i u) 2 μ)
    (hVar : ∀ i u, Var[W i u; μ] = σ2)
    (hCov0 : ∀ i₁ u₁ i₂ u₂, (⟨i₁, u₁⟩ : Σ i, {j // j ∈ S.N i} → Bool) ≠ ⟨i₂, u₂⟩ →
      cov[W i₁ u₁, W i₂ u₂; μ] = 0) :
    nkNeighborCov S W μ / nkVar S W μ = 1 - ((K : ℝ) + 1) / (L : ℝ) := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  rw [nkNeighborCov_eq hL S W σ2 hLp hVar hCov0, nkVar_eq hL S W σ2 hLp hVar hCov0]
  have hvar0 : σ2 / (L : ℝ) ≠ 0 := div_ne_zero hσ hL0
  exact mul_div_cancel_left₀ _ hvar0

end Rhone.Statistics.EpistaticLandscapes
