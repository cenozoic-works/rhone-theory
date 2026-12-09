/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.WrightFisherMultiallele
public import Rhone.MarkovChain.StationaryLaw

/-! # Fertility selection and recurrent mutation in the multitype Moran count chain -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.MoranFertility

open Finset Matrix

variable {N K : ℕ}

def transfer (x y : AlleleCounts N K) (i j : Fin K) : Prop :=
  i ≠ j ∧ x.val i = y.val i + 1 ∧ y.val j = x.val j + 1 ∧
    ∀ k, k ≠ i → k ≠ j → y.val k = x.val k

instance (x y : AlleleCounts N K) (i j : Fin K) : Decidable (transfer x y i j) := by
  unfold transfer
  infer_instance

theorem transfer_reverse (x y : AlleleCounts N K) (i j : Fin K) :
    transfer x y i j ↔ transfer y x j i := by
  constructor <;> rintro ⟨hij, hi, hj, ho⟩
  · exact ⟨hij.symm, hj, hi, fun k hj' hi' => (ho k hi' hj').symm⟩
  · exact ⟨hij.symm, hj, hi, fun k hj' hi' => (ho k hi' hj').symm⟩

theorem transfer_unique {x y : AlleleCounts N K} {i j a b : Fin K}
    (h : transfer x y i j) (h' : transfer x y a b) : i = a ∧ j = b := by
  rcases h with ⟨hij, hi, hj, _⟩
  rcases h' with ⟨hab, ha, hb, ho⟩
  have hia : i = a := by
    by_contra hia
    by_cases hib : i = b
    · rw [hib] at hi
      omega
    · have he := ho i hia hib
      omega
  refine ⟨hia, ?_⟩
  by_contra hjb
  have hja : j ≠ a := hia ▸ Ne.symm hij
  have he := ho j hja hjb
  omega

def intensity (α β : Fin K → ℝ) (j : Fin K) (n : ℕ) : ℝ := β j + α j * n

def transferRate (α β : Fin K → ℝ) (x y : AlleleCounts N K) (i j : Fin K) : ℝ :=
  if transfer x y i j then (x.val i : ℝ) * intensity α β j (x.val j) / N else 0

def jump (α β : Fin K → ℝ) (x y : AlleleCounts N K) : ℝ :=
  ∑ i, ∑ j, transferRate α β x y i j

def model (α β : Fin K → ℝ) (hα : ∀ j, 0 ≤ α j) (hβ : ∀ j, 0 ≤ β j) :
    RateChain (AlleleCounts N K) where
  Q x y := jump α β x y - if x = y then ∑ z, jump α β x z else 0
  off_diag_nonneg x y hxy := by
    rw [ite_eq_right hxy, sub_zero]
    apply sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    unfold transferRate
    split_ifs
    · exact div_nonneg (mul_nonneg (by positivity)
        (add_nonneg (hβ j) (mul_nonneg (hα j) (by positivity)))) (by positivity)
    · exact le_rfl
  row_sum x := by
    rw [sum_sub_distrib]
    simp

theorem model_Q_of_transfer (α β : Fin K → ℝ) (hα : ∀ j, 0 ≤ α j)
    (hβ : ∀ j, 0 ≤ β j) {x y : AlleleCounts N K} {i j : Fin K}
    (h : transfer x y i j) :
    (model α β hα hβ).Q x y = (x.val i : ℝ) * intensity α β j (x.val j) / N := by
  have hxy : x ≠ y := by
    intro he
    have hh := h.2.1
    rw [he] at hh
    omega
  change jump α β x y - (if x = y then _ else 0) = _
  rw [ite_eq_right hxy, sub_zero]
  have hh (a b : Fin K) : transferRate α β x y a b =
      if a = i ∧ b = j then (x.val i : ℝ) * intensity α β j (x.val j) / N else 0 := by
    by_cases he : a = i ∧ b = j
    · rcases he with ⟨rfl, rfl⟩
      simp [transferRate, h]
    · have hn : ¬ transfer x y a b := fun hf => he (transfer_unique hf h)
      simp [transferRate, hn, he]
  simp [jump, hh, ite_and]

def siteWeight (α β : Fin K → ℝ) (j : Fin K) (n : ℕ) : ℝ :=
  ∏ k ∈ range n, intensity α β j k / ((k : ℝ) + 1)

theorem siteWeight_rec (α β : Fin K → ℝ) (j : Fin K) (n : ℕ) :
    siteWeight α β j (n + 1) * ((n : ℝ) + 1) =
      siteWeight α β j n * intensity α β j n := by
  unfold siteWeight
  rw [prod_range_succ, mul_assoc, div_mul_cancel₀ _ (by positivity)]

def weight (α β : Fin K → ℝ) (x : AlleleCounts N K) : ℝ :=
  ∏ j, siteWeight α β j (x.val j)

theorem weight_pos (α β : Fin K → ℝ) (hα : ∀ j, 0 ≤ α j)
    (hβ : ∀ j, 0 < β j) (x : AlleleCounts N K) : 0 < weight α β x :=
  prod_pos fun j _ => prod_pos fun n _ =>
    div_pos (add_pos_of_pos_of_nonneg (hβ j) (mul_nonneg (hα j) (by positivity))) (by positivity)

private theorem weight_split (α β : Fin K → ℝ) (x : AlleleCounts N K)
    (i j : Fin K) (hij : i ≠ j) :
    weight α β x =
      (∏ k ∈ (univ.erase i).erase j, siteWeight α β k (x.val k)) *
        siteWeight α β j (x.val j) * siteWeight α β i (x.val i) := by
  rw [prod_erase_mul (univ.erase i) _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
    prod_erase_mul univ _ (mem_univ i)]
  rfl

theorem transfer_detailedBalance (α β : Fin K → ℝ) (x y : AlleleCounts N K) (i j : Fin K) :
    weight α β x * transferRate α β x y i j =
      weight α β y * transferRate α β y x j i := by
  unfold transferRate
  by_cases h : transfer x y i j
  · have hrev := (transfer_reverse x y i j).mp h
    rw [ite_eq_left h, ite_eq_left hrev]
    rcases h with ⟨hij, hi, hj, ho⟩
    rw [weight_split α β x i j hij, weight_split α β y i j hij]
    have he : (∏ k ∈ (univ.erase i).erase j, siteWeight α β k (y.val k)) =
        ∏ k ∈ (univ.erase i).erase j, siteWeight α β k (x.val k) := by
      apply prod_congr rfl
      intro k hk
      rw [ho k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1]
    rw [he, hi, hj]
    push_cast
    calc
      _ = ((∏ k ∈ (univ.erase i).erase j, siteWeight α β k (x.val k)) *
          (siteWeight α β i (y.val i + 1) * ((y.val i : ℝ) + 1)) *
          siteWeight α β j (x.val j) * intensity α β j (x.val j)) / N := by ring
      _ = ((∏ k ∈ (univ.erase i).erase j, siteWeight α β k (x.val k)) *
          (siteWeight α β i (y.val i) * intensity α β i (y.val i)) *
          (siteWeight α β j (x.val j) * intensity α β j (x.val j))) / N := by
        rw [siteWeight_rec]
        ring
      _ = _ := by
        rw [← siteWeight_rec α β j]
        ring
  · have hrev : ¬ transfer y x j i := fun e => h ((transfer_reverse x y i j).mpr e)
    rw [ite_eq_right h, ite_eq_right hrev, mul_zero, mul_zero]

theorem weight_detailedBalance (α β : Fin K → ℝ) (hα : ∀ j, 0 ≤ α j)
    (hβ : ∀ j, 0 ≤ β j) (x y : AlleleCounts N K) :
    weight α β x * (model α β hα hβ).Q x y =
      weight α β y * (model α β hα hβ).Q y x := by
  by_cases h : x = y
  · subst y
    rfl
  change weight α β x * (jump α β x y - _) = weight α β y * (jump α β y x - _)
  rw [ite_eq_right h, ite_eq_right (Ne.symm h), sub_zero, sub_zero]
  simp only [jump, mul_sum]
  simp_rw [transfer_detailedBalance α β x y]
  exact sum_comm

def stationary (α β : Fin K → ℝ) (x : AlleleCounts N K) : ℝ :=
  weight α β x / ∑ y : AlleleCounts N K, weight α β y

theorem stationary_isStationary [Nonempty (AlleleCounts N K)] (α β : Fin K → ℝ)
    (hα : ∀ j, 0 ≤ α j) (hβ : ∀ j, 0 < β j) :
    (model (N := N) α β hα (fun j => (hβ j).le)).IsStationary (stationary α β) := by
  let R := model (N := N) α β hα (fun j => (hβ j).le)
  have hp (x : AlleleCounts N K) := weight_pos α β hα hβ x
  have hz : 0 < ∑ x, weight α β x := sum_pos (fun x _ => hp x) univ_nonempty
  refine ⟨fun x => div_nonneg (hp x).le hz.le, ?_, ?_⟩
  · unfold stationary
    rw [← sum_div, div_self hz.ne']
  funext y
  change (∑ x, stationary α β x * R.Q x y) = 0
  have hb (x : AlleleCounts N K) : stationary α β x * R.Q x y =
      stationary α β y * R.Q y x := by
    unfold stationary
    have h := weight_detailedBalance α β hα (fun j => (hβ j).le) x y
    calc
      _ = (weight α β x * R.Q x y) / ∑ z, weight α β z := by ring
      _ = (weight α β y * R.Q y x) / ∑ z, weight α β z := by rw [h]
      _ = _ := by ring
  simp_rw [hb]
  rw [← mul_sum, R.row_sum, mul_zero]

theorem sum_split {T : Type*} [AddCommMonoid T] (f : Fin K → T)
    (i j : Fin K) (hij : i ≠ j) :
    ∑ k, f k = (∑ k ∈ (univ.erase i).erase j, f k) + f j + f i := by
  rw [sum_erase_add _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
    sum_erase_add _ _ (mem_univ i)]

def moved (x : AlleleCounts N K) (i j : Fin K) (hij : i ≠ j) (hi : 0 < x.val i) :
    AlleleCounts N K := by
  let f := Function.update (Function.update x.val i (x.val i - 1)) j (x.val j + 1)
  refine ⟨f, Finset.mem_piAntidiag.mpr ⟨?_, by simp⟩⟩
  have hs := x.sum
  rw [sum_split x.val i j hij] at hs
  rw [sum_split f i j hij]
  have he : (∑ k ∈ (univ.erase i).erase j, f k) =
      ∑ k ∈ (univ.erase i).erase j, x.val k := by
    apply sum_congr rfl
    intro k hk
    have hj' := (mem_erase.mp hk).1
    have hi' := (mem_erase.mp (mem_erase.mp hk).2).1
    simp [f, Function.update_of_ne, hj', hi']
  rw [he]
  have hfi : f i = x.val i - 1 := by simp [f, Function.update_of_ne hij]
  have hfj : f j = x.val j + 1 := by simp [f]
  rw [hfi, hfj]
  omega

theorem transfer_moved (x : AlleleCounts N K) (i j : Fin K) (hij : i ≠ j)
    (hi : 0 < x.val i) : transfer x (moved x i j hij hi) i j := by
  unfold transfer
  refine ⟨hij, ?_, ?_, ?_⟩
  · have he : (moved x i j hij hi).val i = x.val i - 1 := by
      simp [moved, Function.update_of_ne hij]
    rw [he]
    omega
  · simp [moved]
  · intro k hki hkj
    simp [moved, Function.update_of_ne, hki, hkj]

private theorem exists_excess (x y : AlleleCounts N K) (hne : x ≠ y) :
    ∃ i, y.val i < x.val i := by
  by_contra! he
  have hlt : ∃ i, x.val i < y.val i := by
    by_contra! hl
    exact hne (Subtype.ext (funext fun i => le_antisymm (he i) (hl i)))
  obtain ⟨i, hi⟩ := hlt
  have hh := sum_lt_sum (s := (univ : Finset (Fin K))) (fun j _ => he j)
    ⟨i, mem_univ i, hi⟩
  rw [x.sum, y.sum] at hh
  exact (lt_irrefl _ hh)

theorem adj_of_transfer (α β : Fin K → ℝ) (hα : ∀ j, 0 ≤ α j)
    (hβ : ∀ j, 0 < β j) (hN : 0 < N) {x y : AlleleCounts N K} {i j : Fin K}
    (h : transfer x y i j) : (model α β hα (fun j => (hβ j).le)).Adj x y := by
  have hxy : x ≠ y := by
    intro he
    have hall := h.2.1
    rw [he] at hall
    omega
  refine ⟨hxy, ?_⟩
  change 0 < jump α β x y - (if x = y then _ else 0)
  rw [ite_eq_right hxy, sub_zero]
  have hn (a b : Fin K) : 0 ≤ transferRate α β x y a b := by
    unfold transferRate
    split_ifs
    · exact div_nonneg (mul_nonneg (by positivity)
        (add_nonneg (hβ b).le (mul_nonneg (hα b) (by positivity)))) (by positivity)
    · exact le_rfl
  apply sum_pos' (fun a _ => sum_nonneg fun b _ => hn a b)
  refine ⟨i, mem_univ i, sum_pos' (fun b _ => hn i b) ⟨j, mem_univ j, ?_⟩⟩
  rw [transferRate, ite_eq_left h]
  have hi : 0 < x.val i := by have hh := h.2.1; omega
  exact div_pos (mul_pos (by exact_mod_cast hi)
    (add_pos_of_pos_of_nonneg (hβ j) (mul_nonneg (hα j) (by positivity))))
    (by exact_mod_cast hN)

private theorem move_excess_decreases (x y : AlleleCounts N K) (i j : Fin K)
    (hi : y.val i < x.val i) (hj : x.val j < y.val j) (hij : i ≠ j) :
    (∑ k, ( (moved x i j hij (by omega)).val k - y.val k )) < ∑ k, (x.val k - y.val k) := by
  let z := moved x i j hij (by omega)
  have ht := transfer_moved x i j hij (show 0 < x.val i by omega)
  change (∑ k, (z.val k - y.val k)) < ∑ k, (x.val k - y.val k)
  rw [sum_split _ i j hij, sum_split _ i j hij]
  have he : (∑ k ∈ (univ.erase i).erase j, (z.val k - y.val k)) =
      ∑ k ∈ (univ.erase i).erase j, (x.val k - y.val k) := by
    apply sum_congr rfl
    intro k hk
    rw [ht.2.2.2 k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1]
  rw [he]
  have hzi : x.val i = z.val i + 1 := ht.2.1
  have hzj : z.val j = x.val j + 1 := ht.2.2.1
  omega

theorem model_irreducible (α β : Fin K → ℝ) (hα : ∀ j, 0 ≤ α j)
    (hβ : ∀ j, 0 < β j) (hN : 0 < N) :
    (model (N := N) α β hα (fun j => (hβ j).le)).IsIrreducible := by
  intro x y
  generalize hd : (∑ k, (x.val k - y.val k)) = d
  induction d using Nat.strong_induction_on generalizing x with
  | h d ih =>
    by_cases he : x = y
    · subst y
      exact .refl
    · obtain ⟨i, hi⟩ := exists_excess x y he
      obtain ⟨j, hj⟩ := exists_excess y x (Ne.symm he)
      have hij : i ≠ j := by intro heq; rw [heq] at hi; omega
      let z := moved x i j hij (by omega)
      have hlt : (∑ k, (z.val k - y.val k)) < d := by
        rw [← hd]
        exact move_excess_decreases x y i j hi hj hij
      exact Relation.ReflTransGen.head (adj_of_transfer α β hα hβ hN
        (transfer_moved x i j hij (by omega))) (ih _ hlt z rfl)

theorem stationary_unique [Nonempty (AlleleCounts N K)] (α β : Fin K → ℝ)
    (hα : ∀ j, 0 ≤ α j) (hβ : ∀ j, 0 < β j) (hN : 0 < N) :
    ∃! p : AlleleCounts N K → ℝ, (model α β hα (fun j => (hβ j).le)).IsStationary p :=
  ⟨stationary α β, stationary_isStationary α β hα hβ, fun _q hq =>
    RateChain.IsStationary.eq_of_irreducible (model_irreducible α β hα hβ hN)
      hq (stationary_isStationary α β hα hβ)⟩

def fertility (s : Fin K → ℝ) (j : Fin K) : ℝ := (1 - s j) / 2

def sourceWeight (s β : Fin K → ℝ) (x : AlleleCounts N K) : ℝ :=
  ∏ j, ∏ k ∈ range (x.val j),
    ((1 - s j) + (2 * β j - (1 - s j)) / ((k : ℝ) + 1))

theorem sourceWeight_eq (s β : Fin K → ℝ) (x : AlleleCounts N K) :
    sourceWeight s β x = 2 ^ N * weight (fertility s) β x := by
  have he (j : Fin K) :
      (∏ k ∈ range (x.val j), ((1 - s j) +
        (2 * β j - (1 - s j)) / ((k : ℝ) + 1))) =
      2 ^ x.val j * siteWeight (fertility s) β j (x.val j) := by
    unfold siteWeight
    rw [← show (∏ _k ∈ range (x.val j), (2 : ℝ)) = 2 ^ x.val j by simp,
      ← prod_mul_distrib]
    apply prod_congr rfl
    intro k _
    unfold intensity fertility
    field_simp
    ring
  unfold sourceWeight weight
  simp_rw [he]
  rw [prod_mul_distrib]
  rw [prod_pow_eq_pow_sum, x.sum]

def sourceStationary (s β : Fin K → ℝ) (x : AlleleCounts N K) : ℝ :=
  sourceWeight s β x / ∑ y : AlleleCounts N K, sourceWeight s β y

theorem sourceStationary_eq (s β : Fin K → ℝ) :
    sourceStationary (N := N) s β = stationary (fertility s) β := by
  funext x
  unfold sourceStationary stationary
  simp_rw [sourceWeight_eq, ← mul_sum]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))

theorem fertilitySelection_sourceStationary [Nonempty (AlleleCounts N K)]
    (s β : Fin K → ℝ) (hs : ∀ j, s j < 1) (hβ : ∀ j, 0 < β j) (hN : 0 < N) :
    let hα : ∀ j, 0 ≤ fertility s j := fun j => by unfold fertility; linarith [hs j]
    let R := model (N := N) (fertility s) β hα (fun j => (hβ j).le)
    R.IsStationary (sourceStationary s β) ∧
      ∀ p, R.IsStationary p → p = sourceStationary s β := by
  intro hα R
  rw [sourceStationary_eq]
  have h := stationary_isStationary (N := N) (fertility s) β hα hβ
  exact ⟨h, fun _p hp =>
    RateChain.IsStationary.eq_of_irreducible (model_irreducible (fertility s) β hα hβ hN) hp h⟩

theorem neutralMutation_sourceStationary [Nonempty (AlleleCounts N K)]
    (β : Fin K → ℝ) (hβ : ∀ j, 0 < β j) (hN : 0 < N) :
    let hα : ∀ _ : Fin K, (0 : ℝ) ≤ 1 / 2 := fun _ => by norm_num
    let R := model (N := N) (fun _ => 1 / 2) β hα (fun j => (hβ j).le)
    R.IsStationary (sourceStationary (fun _ => 0) β) ∧
      ∀ p, R.IsStationary p → p = sourceStationary (fun _ => 0) β := by
  have he : fertility (fun _ : Fin K => 0) = fun _ => 1 / 2 := by
    funext j
    norm_num [fertility]
  simpa only [he] using
    fertilitySelection_sourceStationary (N := N) (fun _ => 0) β (by intro j; norm_num) hβ hN

end Rhone.MarkovChain.MoranFertility
