/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ScalingLimits.InhomogeneousCoarseningJ1
public import Rhone.Coalescent.Xi.MultiBlockMergerRecognition
public import Rhone.Coalescent.MohleSagitov.Shape
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Skorokhod J1 scaling limit of the varying-size Moran model to time-changed Kingman

Source: freund2020, Proposition 2.6, p. 7; profile Eq. (4), p. 4. -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Filter Topology MeasureTheory ProbabilityTheory Rhone.MarkovChain
open External.RandomTrees.Skorokhod
open scoped ENNReal NNReal

section SingleFamilySweep

/-- Offspring profile of a single-family sweep: parent `0` has `u` children, parents `1..u-1`
    have `0` children, and parents `u..M-1` have `1` child (for `1 ≤ u ≤ M`). -/
def sweepProfile (M : ℕ) (u : Fin (M + 1)) (i : Fin M) : ℕ :=
  if u.val = 0 then 1 else if i.val = 0 then u.val else if i.val < u.val then 0 else 1

theorem sum_sweepProfile (M : ℕ) (hM : 1 ≤ M) (u : Fin (M + 1)) :
    ∑ i : Fin M, sweepProfile M u i = M := by
  by_cases hu0 : u.val = 0
  · simp [sweepProfile, hu0]
  · have hu1 : 1 ≤ u.val := Nat.pos_of_ne_zero hu0
    have huM : u.val ≤ M := Nat.le_of_lt_succ u.isLt
    have hsplit : ∑ i : Fin M, sweepProfile M u i =
        (∑ i : Fin M, if i.val = 0 then u.val else 0) +
        (∑ i : Fin M, if u.val ≤ i.val then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold sweepProfile
      simp only [hu0, ↓reduceIte]
      by_cases hi0 : i.val = 0
      · have hnot : ¬ u.val ≤ 0 := by omega
        simp only [hi0, hnot, ↓reduceIte, add_zero]
      · simp only [hi0, ↓reduceIte, zero_add]
        by_cases hlt : i.val < u.val
        · have hnot : ¬ u.val ≤ i.val := by omega
          simp only [hlt, hnot, ↓reduceIte]
        · have hge : u.val ≤ i.val := Nat.le_of_not_lt hlt
          simp only [hlt, hge, ↓reduceIte]
    rw [hsplit]
    have h1 : (∑ i : Fin M, if i.val = 0 then u.val else 0) = u.val := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin M)]
      · simp
      · intro i _ hi
        have : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : (∑ i : Fin M, if u.val ≤ i.val then 1 else 0) = M - u.val := by
      rw [← Finset.card_filter]
      have hcard : (univ.filter fun i : Fin M => u.val ≤ i.val).card =
          (Ico u.val M).card := by
        refine Finset.card_bij (fun i _ => i.val) (fun i hi => ?_)
          (fun _ _ _ _ h => Fin.ext h) (fun k hk => ?_)
        · exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
        · obtain ⟨h1', h2'⟩ := Finset.mem_Ico.mp hk
          exact ⟨⟨k, h2'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩, rfl⟩
      rw [hcard, Nat.card_Ico]
    rw [h1, h2]
    omega

/-- Exchangeable single-family-sweep Cannings model with family-size law `q` on `Fin (M + 1)`.
    Source: freund2020, sec. 2, Eq. (6), pp. 3–6. -/
noncomputable def singleSweepModel (M : ℕ) (hM : 2 ≤ M) (q : Fin (M + 1) → ℝ)
    (hq_nn : ∀ u, 0 ≤ q u) (hq_sum : ∑ u, q u = 1) :
    CanningsModel M (Equiv.Perm (Fin M) × Fin (M + 1)) where
  w ω := q ω.2 / (M.factorial : ℝ)
  ν ω p := sweepProfile M ω.2 (ω.1 p)
  w_nonneg ω := div_nonneg (hq_nn ω.2) (Nat.cast_nonneg _)
  sum_w := by
    rw [Fintype.sum_prod_type]
    have hf : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
    trans ∑ _τ : Equiv.Perm (Fin M), (1 : ℝ) / (M.factorial : ℝ)
    · refine Finset.sum_congr rfl fun _ _ => ?_
      change ∑ u : Fin (M + 1), q u / (M.factorial : ℝ) = 1 / (M.factorial : ℝ)
      rw [← Finset.sum_div, hq_sum]
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div, div_self hf]
  sum_ν ω := by
    rw [Fintype.sum_equiv ω.1 _ (fun i => sweepProfile M ω.2 i) (fun _ => rfl)]
    exact sum_sweepProfile M (by omega) ω.2
  exchangeable σ f := by
    let e : (Equiv.Perm (Fin M) × Fin (M + 1)) ≃ (Equiv.Perm (Fin M) × Fin (M + 1)) :=
      (Equiv.mulRight σ).prodCongr (Equiv.refl _)
    refine Fintype.sum_equiv e _ _ fun ⟨τ, u⟩ => ?_
    rfl

/-- Exact single-step probability that a specified `k`-subset of `b` lineages merges in a
    single-family-sweep Cannings model. -/
noncomputable def sweepMergerProb (M : ℕ) (q : Fin (M + 1) → ℝ) (b k : ℕ) : ℝ :=
  ∑ u : Fin (M + 1), q u *
    ((u.val.descFactorial k : ℝ) * ((M - u.val).descFactorial (b - k) : ℝ)) /
    (M.descFactorial b : ℝ)

theorem sweepMergerProb_nonneg (M : ℕ) {q : Fin (M + 1) → ℝ} (hq_nn : ∀ u, 0 ≤ q u) (b k : ℕ) :
    0 ≤ sweepMergerProb M q b k :=
  Finset.sum_nonneg fun u _ => by
    have h1 := hq_nn u
    positivity

private theorem singleSweep_card_embeddings {M : ℕ} (hM : 2 ≤ M) (q : Fin (M + 1) → ℝ)
    (hq_nn : ∀ u, 0 ≤ q u) (hq_sum : ∑ u, q u = 1)
    {α : Type*} [Fintype α] [DecidableEq α]
    (π : Finpartition (univ : Finset α))
    (τ : Equiv.Perm (Fin M)) (u : Fin (M + 1)) (hu1 : 1 ≤ u.val)
    {s : Finset (Finset α)} (hs : s ⊆ π.parts) (hs2 : 2 ≤ s.card) :
    let mod := singleSweepModel M hM q hq_nn hq_sum
    (univ.filter fun e : {B // B ∈ π.parts} ↪ mod.Child (τ, u) =>
      mod.parentPartition (τ, u) π e = mergeBlocks π s).card =
      u.val.descFactorial s.card * (M - u.val).descFactorial (π.parts.card - s.card) := by
  classical
  intro mod
  let p₀ : Fin M := τ.symm ⟨0, by omega⟩
  have hν_p₀ : mod.ν (τ, u) p₀ = u.val := by
    change sweepProfile M u (τ (τ.symm ⟨0, by omega⟩)) = u.val
    rw [Equiv.apply_symm_apply]
    have hu0 : u.val ≠ 0 := by omega
    simp [sweepProfile, hu0]
  have hν_ne : ∀ p : Fin M, p ≠ p₀ → mod.ν (τ, u) p ≤ 1 := by
    intro p hp
    have hne0 : (τ p).val ≠ 0 := by
      intro h0
      apply hp
      exact (Equiv.eq_symm_apply τ).mpr (Fin.ext h0)
    change sweepProfile M u (τ p) ≤ 1
    unfold sweepProfile
    split_ifs <;> omega
  have hchild_eq : ∀ {c₁ c₂ : mod.Child (τ, u)}, c₁.1 = c₂.1 → c₁.1 ≠ p₀ → c₁ = c₂ := by
    rintro ⟨p1, i1⟩ ⟨p2, i2⟩ h12 hp1
    dsimp only at h12 hp1
    subst h12
    have hsub : mod.ν (τ, u) p1 ≤ 1 := hν_ne p1 hp1
    exact congrArg (Sigma.mk p1) (Fin.ext (by have := i1.isLt; have := i2.isLt; omega))
  have hne_s : s.Nonempty := Finset.card_pos.mp (by omega)
  have hiff : ∀ e : {B // B ∈ π.parts} ↪ mod.Child (τ, u),
      mod.parentPartition (τ, u) π e = mergeBlocks π s ↔
        ∀ B : {B // B ∈ π.parts}, (e B).1 = p₀ ↔ B.1 ∈ s := by
    intro e
    unfold CanningsModel.parentPartition
    rw [kerPartition_blockOf_eq_mergeBlocks_iff (fun B => (e B).1) hs hne_s]
    constructor
    · intro h B
      constructor
      · intro hBp₀
        by_contra hBnot
        obtain ⟨B₁, hB₁, B₂, hB₂, h12⟩ := Finset.one_lt_card.mp hs2
        have heq12 : (e ⟨B₁, hs hB₁⟩).1 = (e ⟨B₂, hs hB₂⟩).1 :=
          (h ⟨B₁, hs hB₁⟩ ⟨B₂, hs hB₂⟩).mpr (Or.inr ⟨hB₁, hB₂⟩)
        have hp1 : (e ⟨B₁, hs hB₁⟩).1 = p₀ := by
          by_contra hne
          have hchild : e ⟨B₁, hs hB₁⟩ = e ⟨B₂, hs hB₂⟩ := hchild_eq heq12 hne
          exact h12 (congrArg Subtype.val (e.injective hchild))
        have hB1 : (e B).1 = (e ⟨B₁, hs hB₁⟩).1 := hBp₀.trans hp1.symm
        rcases (h B ⟨B₁, hs hB₁⟩).mp hB1 with heq | ⟨hBs, _⟩
        · exact hBnot (heq ▸ hB₁)
        · exact hBnot hBs
      · intro hBs
        obtain ⟨B₂, hB₂, hne⟩ := Finset.exists_mem_ne (by omega : 1 < s.card) B.1
        have hB2ne : B ≠ ⟨B₂, hs hB₂⟩ := fun heq => hne (congrArg Subtype.val heq).symm
        have heq : (e B).1 = (e ⟨B₂, hs hB₂⟩).1 := (h B ⟨B₂, hs hB₂⟩).mpr (Or.inr ⟨hBs, hB₂⟩)
        by_contra hnp
        exact hB2ne (e.injective (hchild_eq heq hnp))
    · intro h x y
      constructor
      · intro hxy
        by_cases hp : (e x).1 = p₀
        · exact Or.inr ⟨(h x).mp hp, (h y).mp (hxy.symm.trans hp)⟩
        · exact Or.inl (e.injective (hchild_eq hxy hp))
      · rintro (rfl | ⟨hx, hy⟩)
        · rfl
        · exact ((h x).mpr hx).trans ((h y).mpr hy).symm
  let Hit := {c : mod.Child (τ, u) // c.1 = p₀}
  let Rest := {c : mod.Child (τ, u) // c.1 ≠ p₀}
  let e_bij : {e : {B // B ∈ π.parts} ↪ mod.Child (τ, u) //
        ∀ B : {B // B ∈ π.parts}, (e B).1 = p₀ ↔ B.1 ∈ s} ≃
      ({B // B ∈ s} ↪ Hit) × ({B // B ∈ π.parts \ s} ↪ Rest) :=
    { toFun := fun ⟨e, he⟩ =>
        (⟨fun B => ⟨e ⟨B.1, hs B.2⟩, (he ⟨B.1, hs B.2⟩).mpr B.2⟩,
          fun B₁ B₂ h => Subtype.ext (congrArg (Subtype.val : {B // B ∈ π.parts} → _)
            (e.injective (congrArg Subtype.val h)))⟩,
         ⟨fun B => ⟨e ⟨B.1, (Finset.mem_sdiff.mp B.2).1⟩,
            fun hp => (Finset.mem_sdiff.mp B.2).2 ((he _).mp hp)⟩,
          fun B₁ B₂ h => Subtype.ext (congrArg (Subtype.val : {B // B ∈ π.parts} → _)
            (e.injective (congrArg Subtype.val h)))⟩)
      invFun := fun ⟨e₁, e₂⟩ =>
        ⟨⟨fun B => if hB : B.1 ∈ s then (e₁ ⟨B.1, hB⟩).1
            else (e₂ ⟨B.1, Finset.mem_sdiff.mpr ⟨B.2, hB⟩⟩).1,
          fun B₁ B₂ h => by
            by_cases h1 : B₁.1 ∈ s <;> by_cases h2 : B₂.1 ∈ s
            · simp only [h1, h2, ↓reduceDIte] at h
              exact Subtype.ext (congrArg (Subtype.val : {B // B ∈ s} → _)
                (e₁.injective (Subtype.ext h)))
            · simp only [h1, h2, ↓reduceDIte] at h
              exact ((e₂ ⟨B₂.1, Finset.mem_sdiff.mpr ⟨B₂.2, h2⟩⟩).2
                (h ▸ (e₁ ⟨B₁.1, h1⟩).2)).elim
            · simp only [h1, h2, ↓reduceDIte] at h
              exact ((e₂ ⟨B₁.1, Finset.mem_sdiff.mpr ⟨B₁.2, h1⟩⟩).2
                (h.symm ▸ (e₁ ⟨B₂.1, h2⟩).2)).elim
            · simp only [h1, h2, ↓reduceDIte] at h
              exact Subtype.ext (congrArg (Subtype.val : {B // B ∈ π.parts \ s} → _)
                (e₂.injective (Subtype.ext h)))⟩,
         fun B => by
          by_cases hB : B.1 ∈ s
          · simp [hB, (e₁ ⟨B.1, hB⟩).2]
          · simp [hB, (e₂ ⟨B.1, Finset.mem_sdiff.mpr ⟨B.2, hB⟩⟩).2]⟩
      left_inv := fun ⟨e, he⟩ => by
        apply Subtype.ext
        apply Function.Embedding.ext
        intro B
        change (if hB : B.1 ∈ s then e ⟨B.1, hs hB⟩ else e ⟨B.1, B.2⟩) = e B
        by_cases hB : B.1 ∈ s <;> simp only [hB, ↓reduceDIte]
      right_inv := fun ⟨e₁, e₂⟩ => by
        refine Prod.ext (Function.Embedding.ext fun B => Subtype.ext ?_)
          (Function.Embedding.ext fun B => Subtype.ext ?_)
        · change (if hB : B.1 ∈ s then (e₁ ⟨B.1, hB⟩).1
            else (e₂ ⟨B.1, Finset.mem_sdiff.mpr ⟨hs B.2, hB⟩⟩).1) = (e₁ B).1
          simp only [B.2, ↓reduceDIte]
        · change (if hB : B.1 ∈ s then (e₁ ⟨B.1, hB⟩).1
            else (e₂ ⟨B.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp B.2).1, hB⟩⟩).1) = (e₂ B).1
          simp only [(Finset.mem_sdiff.mp B.2).2, ↓reduceDIte] }
  have hcard_filter : (univ.filter fun e : {B // B ∈ π.parts} ↪ mod.Child (τ, u) =>
      mod.parentPartition (τ, u) π e = mergeBlocks π s).card =
      Fintype.card {e : {B // B ∈ π.parts} ↪ mod.Child (τ, u) //
        ∀ B : {B // B ∈ π.parts}, (e B).1 = p₀ ↔ B.1 ∈ s} := by
    rw [Fintype.card_subtype]
    refine congrArg Finset.card ?_
    ext e
    simp [hiff]
  have hcard_hit : Fintype.card Hit = u.val := by
    let eh : Hit ≃ Fin (mod.ν (τ, u) p₀) :=
      { toFun := fun ⟨c, hc⟩ => hc ▸ c.2
        invFun := fun i => ⟨⟨p₀, i⟩, rfl⟩
        left_inv := fun ⟨⟨p, i⟩, hc⟩ => by dsimp at hc; subst hc; rfl
        right_inv := fun i => rfl }
    rw [Fintype.card_congr eh, Fintype.card_fin, hν_p₀]
  have hcard_rest : Fintype.card Rest = M - u.val := by
    have htot := mod.card_child (τ, u)
    have hpart : Fintype.card Hit + Fintype.card Rest = Fintype.card (mod.Child (τ, u)) := by
      have e_sum : Hit ⊕ Rest ≃ mod.Child (τ, u) :=
        { toFun := Sum.elim Subtype.val Subtype.val
          invFun := fun c => if h : c.1 = p₀ then Sum.inl ⟨c, h⟩ else Sum.inr ⟨c, h⟩
          left_inv := fun x => by cases x with
            | inl c => simp [c.2]
            | inr c => simp [c.2]
          right_inv := fun c => by by_cases h : c.1 = p₀ <;> simp [h] }
      rw [← Fintype.card_sum, Fintype.card_congr e_sum]
    omega
  rw [hcard_filter, Fintype.card_congr e_bij, Fintype.card_prod, Fintype.card_embedding_eq,
    Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe, Finset.card_sdiff_of_subset hs,
    hcard_hit, hcard_rest]

/-- Exact off-diagonal single-merger probability of `singleSweepModel`.
    Source: freund2020, sec. 2, Eq. (6), pp. 3–6. -/
theorem singleSweepModel_ancestralMatrix_mergeBlocks {M : ℕ} (hM : 2 ≤ M)
    (q : Fin (M + 1) → ℝ) (hq_nn : ∀ u, 0 ≤ q u) (hq_sum : ∑ u, q u = 1) (hq0 : q 0 = 0)
    {α : Type*} [Fintype α] [DecidableEq α]
    (π : Finpartition (univ : Finset α)) {s : Finset (Finset α)} (hs : s ∈ mergeSets π) :
    (singleSweepModel M hM q hq_nn hq_sum).ancestralMatrix α π (mergeBlocks π s) =
      sweepMergerProb M q π.parts.card s.card := by
  classical
  obtain ⟨hsub, hs2⟩ := mem_mergeSets.mp hs
  unfold CanningsModel.ancestralMatrix sweepMergerProb
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu0 : u.val = 0
  · have hqu : q u = 0 := (Fin.ext hu0 : u = 0) ▸ hq0
    have hzero : ∀ τ : Equiv.Perm (Fin M),
        (singleSweepModel M hM q hq_nn hq_sum).w (τ, u) *
          ((univ.filter fun e : {B // B ∈ π.parts} ↪
              (singleSweepModel M hM q hq_nn hq_sum).Child (τ, u) =>
            (singleSweepModel M hM q hq_nn hq_sum).parentPartition (τ, u) π e =
              mergeBlocks π s).card : ℝ) / (M.descFactorial π.parts.card : ℝ) = 0 := fun _ => by
      change (q u / (M.factorial : ℝ)) * _ / _ = 0
      rw [hqu, zero_div, zero_mul, zero_div]
    simp_rw [hzero, Finset.sum_const_zero, hqu, zero_mul, zero_div]
  · have hu1 : 1 ≤ u.val := Nat.pos_of_ne_zero hu0
    have hinner : ∀ τ : Equiv.Perm (Fin M),
        (singleSweepModel M hM q hq_nn hq_sum).w (τ, u) *
          ((univ.filter fun e : {B // B ∈ π.parts} ↪
              (singleSweepModel M hM q hq_nn hq_sum).Child (τ, u) =>
            (singleSweepModel M hM q hq_nn hq_sum).parentPartition (τ, u) π e =
              mergeBlocks π s).card : ℝ) / (M.descFactorial π.parts.card : ℝ) =
        (q u * ((u.val.descFactorial s.card : ℝ) *
          ((M - u.val).descFactorial (π.parts.card - s.card) : ℝ)) /
          (M.descFactorial π.parts.card : ℝ)) / (M.factorial : ℝ) := by
      intro τ
      rw [singleSweep_card_embeddings hM q hq_nn hq_sum π τ u hu1 hsub hs2]
      change (q u / (M.factorial : ℝ)) * _ / _ = _
      push_cast
      ring
    simp_rw [hinner]
    have hf : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hf]

/-- Zero simultaneous-merger property of `singleSweepModel`: every off-diagonal transition is a
    single merger `mergeBlocks π s`. -/
theorem singleSweepModel_ancestralMatrix_eq_zero_of_not_mergeBlocks {M : ℕ} (hM : 2 ≤ M)
    (q : Fin (M + 1) → ℝ) (hq_nn : ∀ u, 0 ≤ q u) (hq_sum : ∑ u, q u = 1) (hq0 : q 0 = 0)
    {α : Type*} [Fintype α] [DecidableEq α]
    (π σ : Finpartition (univ : Finset α)) (hne : σ ≠ π)
    (hnot : ∀ s ∈ mergeSets π, mergeBlocks π s ≠ σ) :
    (singleSweepModel M hM q hq_nn hq_sum).ancestralMatrix α π σ = 0 := by
  classical
  let mod := singleSweepModel M hM q hq_nn hq_sum
  unfold CanningsModel.ancestralMatrix
  refine Finset.sum_eq_zero fun ⟨τ, u⟩ _ => ?_
  by_cases hu0 : u.val = 0
  · have hqu : q u = 0 := (Fin.ext hu0 : u = 0) ▸ hq0
    change (q u / (M.factorial : ℝ)) * _ / _ = 0
    rw [hqu, zero_div, zero_mul, zero_div]
  · have hemp : (univ.filter fun e : {B // B ∈ π.parts} ↪ mod.Child (τ, u) =>
        mod.parentPartition (τ, u) π e = σ) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e _ heq
      let p₀ : Fin M := τ.symm ⟨0, by omega⟩
      have hν_ne : ∀ p : Fin M, p ≠ p₀ → mod.ν (τ, u) p ≤ 1 := by
        intro p hp
        have hne0 : (τ p).val ≠ 0 := fun h0 => hp ((Equiv.eq_symm_apply τ).mpr (Fin.ext h0))
        change sweepProfile M u (τ p) ≤ 1
        unfold sweepProfile; split_ifs <;> omega
      have hchild_eq : ∀ {c₁ c₂ : mod.Child (τ, u)}, c₁.1 = c₂.1 → c₁.1 ≠ p₀ → c₁ = c₂ := by
        rintro ⟨p1, i1⟩ ⟨p2, i2⟩ h12 hp1
        dsimp only at h12 hp1
        subst h12
        have hsub : mod.ν (τ, u) p1 ≤ 1 := hν_ne p1 hp1
        exact congrArg (Sigma.mk p1) (Fin.ext (by have := i1.isLt; have := i2.isLt; omega))
      let s : Finset (Finset α) := π.parts.filter fun B =>
        ∃ hB : B ∈ π.parts, (e ⟨B, hB⟩).1 = p₀
      have hs_sub : s ⊆ π.parts := Finset.filter_subset _ _
      by_cases hs2 : 2 ≤ s.card
      · have hs_mem : s ∈ mergeSets π := mem_mergeSets.mpr ⟨hs_sub, hs2⟩
        have hne_s : s.Nonempty := Finset.card_pos.mp (by omega)
        have hm : mod.parentPartition (τ, u) π e = mergeBlocks π s := by
          unfold CanningsModel.parentPartition
          rw [kerPartition_blockOf_eq_mergeBlocks_iff (fun B => (e B).1) hs_sub hne_s]
          intro x y
          constructor
          · intro hxy
            by_cases hp : (e x).1 = p₀
            · exact Or.inr ⟨Finset.mem_filter.mpr ⟨x.2, x.2, hp⟩,
                Finset.mem_filter.mpr ⟨y.2, y.2, hxy.symm.trans hp⟩⟩
            · exact Or.inl (e.injective (hchild_eq hxy hp))
          · rintro (rfl | ⟨hx, hy⟩)
            · rfl
            · obtain ⟨_, _, hx'⟩ := Finset.mem_filter.mp hx
              obtain ⟨_, _, hy'⟩ := Finset.mem_filter.mp hy
              exact hx'.trans hy'.symm
        exact hnot s hs_mem (hm.symm.trans heq)
      · have hinj : Function.Injective (fun B : {B // B ∈ π.parts} => (e B).1) := by
          intro x y hxy
          by_cases hp : (e x).1 = p₀
          · have hx : x.1 ∈ s := Finset.mem_filter.mpr ⟨x.2, x.2, hp⟩
            have hy : y.1 ∈ s := Finset.mem_filter.mpr ⟨y.2, y.2, hxy.symm.trans hp⟩
            by_contra hxyne
            have h1lt : 1 < s.card := Finset.one_lt_card.mpr
              ⟨x.1, hx, y.1, hy, fun h => hxyne (Subtype.ext h)⟩
            omega
          · exact e.injective (hchild_eq hxy hp)
        have hpi : mod.parentPartition (τ, u) π e = π :=
          kerPartition_blockOf_of_injective _ hinj
        exact hne (heq.symm.trans hpi)
    change mod.w (τ, u) * ((univ.filter fun e : {B // B ∈ π.parts} ↪ mod.Child (τ, u) =>
        mod.parentPartition (τ, u) π e = σ).card : ℝ) / _ = 0
    rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero, zero_div]

theorem singleSweepModel_ancestralMatrix_diag {M : ℕ} (hM : 2 ≤ M)
    (q : Fin (M + 1) → ℝ) (hq_nn : ∀ u, 0 ≤ q u) (hq_sum : ∑ u, q u = 1) (hq0 : q 0 = 0)
    {α : Type*} [Fintype α] [DecidableEq α] (hα : Fintype.card α ≤ M)
    (π : Finpartition (univ : Finset α)) :
    (singleSweepModel M hM q hq_nn hq_sum).ancestralMatrix α π π =
      1 - ∑ s ∈ mergeSets π, sweepMergerProb M q π.parts.card s.card := by
  classical
  let mod := singleSweepModel M hM q hq_nn hq_sum
  have hrow := mod.ancestralMatrix_row_sum hα π
  have hsum_off : ∑ σ ∈ (mergeSets π).image (mergeBlocks π), mod.ancestralMatrix α π σ =
      ∑ s ∈ mergeSets π, sweepMergerProb M q π.parts.card s.card := by
    rw [Finset.sum_image (mergeBlocks_injOn_mergeSets π)]
    exact Finset.sum_congr rfl fun s hs =>
      singleSweepModel_ancestralMatrix_mergeBlocks hM q hq_nn hq_sum hq0 π hs
  have hpi_notMem : π ∉ (mergeSets π).image (mergeBlocks π) := by
    intro hmem
    obtain ⟨s, hs, hms⟩ := Finset.mem_image.mp hmem
    obtain ⟨hsub, hs2⟩ := mem_mergeSets.mp hs
    have hcard := card_parts_mergeBlocks_add hsub hs2
    rw [hms] at hcard
    omega
  have hsplit : ∑ σ : Finpartition (univ : Finset α), mod.ancestralMatrix α π σ =
      mod.ancestralMatrix α π π +
        ∑ σ ∈ (mergeSets π).image (mergeBlocks π), mod.ancestralMatrix α π σ := by
    have hsub : insert π ((mergeSets π).image (mergeBlocks π)) ⊆ univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub, Finset.sum_insert hpi_notMem]
    intro σ _ hnot
    have hne : σ ≠ π := fun h => hnot (h ▸ Finset.mem_insert_self _ _)
    have hnm : ∀ s ∈ mergeSets π, mergeBlocks π s ≠ σ := fun s hs heq =>
      hnot (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨s, hs, heq⟩))
    exact singleSweepModel_ancestralMatrix_eq_zero_of_not_mergeBlocks hM q hq_nn hq_sum hq0 π σ
      hne hnm
  linarith

theorem singleSweepModel_pairCoalProb {M : ℕ} (hM : 2 ≤ M)
    (q : Fin (M + 1) → ℝ) (hq_nn : ∀ u, 0 ≤ q u) (hq_sum : ∑ u, q u = 1) (hq0 : q 0 = 0) :
    (singleSweepModel M hM q hq_nn hq_sum).pairCoalProb = sweepMergerProb M q 2 2 := by
  classical
  rw [CanningsModel.pairCoalProb_eq_sum]
  unfold CanningsModel.pairCount sweepMergerProb
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu0 : u.val = 0
  · have hqu : q u = 0 := (Fin.ext hu0 : u = 0) ▸ hq0
    have hzero : ∀ τ : Equiv.Perm (Fin M),
        (singleSweepModel M hM q hq_nn hq_sum).w (τ, u) *
          (((∑ p : Fin M, ((singleSweepModel M hM q hq_nn hq_sum).ν (τ, u) p).descFactorial 2 :
            ℕ) : ℝ) / (M.descFactorial 2 : ℝ)) = 0 := fun _ => by
      change (q u / (M.factorial : ℝ)) * _ = 0
      rw [hqu, zero_div, zero_mul]
    simp_rw [hzero, Finset.sum_const_zero, hqu, zero_mul, zero_div]
  · have hinner : ∀ τ : Equiv.Perm (Fin M),
        ∑ p : Fin M, (sweepProfile M u (τ p)).descFactorial 2 = u.val.descFactorial 2 := by
      intro τ
      rw [Fintype.sum_equiv τ _ (fun i => (sweepProfile M u i).descFactorial 2) (fun _ => rfl)]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin M)]
      · simp [sweepProfile, hu0]
      · intro i _ hi
        have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
        have hle : sweepProfile M u i ≤ 1 := by unfold sweepProfile; split_ifs <;> omega
        exact Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      · intro h; exact absurd (Finset.mem_univ _) h
    have hterm : ∀ τ : Equiv.Perm (Fin M),
        (singleSweepModel M hM q hq_nn hq_sum).w (τ, u) *
          (((∑ p : Fin M, ((singleSweepModel M hM q hq_nn hq_sum).ν (τ, u) p).descFactorial 2 :
            ℕ) : ℝ) / (M.descFactorial 2 : ℝ)) =
        (q u * (u.val.descFactorial 2 : ℝ) / (M.descFactorial 2 : ℝ)) / (M.factorial : ℝ) := by
      intro τ
      change (q u / (M.factorial : ℝ)) *
        (((∑ p : Fin M, (sweepProfile M u (τ p)).descFactorial 2 : ℕ) : ℝ) /
          (M.descFactorial 2 : ℝ)) = _
      rw [hinner τ]
      ring
    simp_rw [hterm]
    have hf : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hf]
    simp

end SingleFamilySweep

section DistinctMoranModel

/-- Point-mass family-size distribution at `u = 2` (standard distinct-parent Moran model). -/
noncomputable def distinctMoranPMF (M : ℕ) (hM : 2 ≤ M) : Fin (M + 1) → ℝ :=
  Pi.single ⟨2, by omega⟩ 1

theorem distinctMoranPMF_nonneg (M : ℕ) (hM : 2 ≤ M) (u : Fin (M + 1)) :
    0 ≤ distinctMoranPMF M hM u := by
  unfold distinctMoranPMF
  by_cases h : u = ⟨2, by omega⟩ <;> simp [h]

theorem sum_distinctMoranPMF (M : ℕ) (hM : 2 ≤ M) : ∑ u, distinctMoranPMF M hM u = 1 := by
  unfold distinctMoranPMF
  simp

theorem distinctMoranPMF_zero (M : ℕ) (hM : 2 ≤ M) : distinctMoranPMF M hM 0 = 0 := by
  unfold distinctMoranPMF
  have hne : (0 : Fin (M + 1)) ≠ ⟨2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  simp [hne]

/-- Distinct-parent Moran model on `M` gene copies (`1` parent has `2` offspring, `1` distinct
    parent has `0`, remaining `M - 2` parents have `1`).
    Source: freund2020, Proposition 2.6, p. 7. -/
noncomputable def distinctMoranModel (M : ℕ) (hM : 2 ≤ M) :
    CanningsModel M (Equiv.Perm (Fin M) × Fin (M + 1)) :=
  singleSweepModel M hM (distinctMoranPMF M hM) (distinctMoranPMF_nonneg M hM)
    (sum_distinctMoranPMF M hM)

theorem distinctMoran_sweepMergerProb {M : ℕ} (hM : 2 ≤ M) {b k : ℕ} (hb : b ≤ M)
    (hk : 2 ≤ k) (hkb : k ≤ b) :
    sweepMergerProb M (distinctMoranPMF M hM) b k =
      if k = 2 then 2 / ((M : ℝ) * ((M : ℝ) - 1)) else 0 := by
  unfold sweepMergerProb distinctMoranPMF
  rw [Finset.sum_eq_single ⟨2, by omega⟩]
  · simp only [Pi.single_eq_same, one_mul]
    by_cases hk2 : k = 2
    · subst hk2
      simp only [↓reduceIte]
      have hfac_aux : ∀ c, c + 2 ≤ M →
          M.descFactorial (c + 2) = M * (M - 1) * (M - 2).descFactorial c := by
        intro c hc
        induction c with
        | zero => simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
        | succ c ih =>
          rw [show c + 1 + 2 = (c + 2) + 1 by omega, Nat.descFactorial_succ,
            ih (by omega), Nat.descFactorial_succ, show M - (c + 2) = M - 2 - c by omega]
          ring
      have hfac : M.descFactorial b = M * (M - 1) * (M - 2).descFactorial (b - 2) := by
        obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
        rw [show c + 2 - 2 = c by omega]
        exact hfac_aux c hb
      have hne : ((M - 2).descFactorial (b - 2) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr fun h0 =>
          absurd (Nat.descFactorial_eq_zero_iff_lt.mp h0) (by omega)
      have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
      rw [hfac, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
      have h2d : ((2 : ℕ).descFactorial 2 : ℝ) = 2 := by norm_num [Nat.descFactorial]
      rw [h2d]
      field_simp
    · simp only [hk2, ↓reduceIte]
      have h0 : (2 : ℕ).descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [h0]
  · intro u _ hu; simp [hu]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact single-step ancestral transition matrix of `distinctMoranModel M` on `Finpartition`:
    `P = I + (2 / (M (M - 1))) • Q_Kingman` with zero error matrix.
    Source: freund2020, Proposition 2.6, p. 7. -/
theorem distinctMoranModel_ancestralMatrix {M : ℕ} (hM : 2 ≤ M)
    {α : Type*} [Fintype α] [DecidableEq α] (hα : Fintype.card α ≤ M)
    (π σ : Finpartition (univ : Finset α)) :
    (distinctMoranModel M hM).ancestralMatrix α π σ =
      (1 : Matrix _ _ ℝ) π σ + (2 / ((M : ℝ) * ((M : ℝ) - 1))) * (partitionChain α).Q π σ := by
  classical
  have hb : π.parts.card ≤ M := (π.card_parts_le_card.trans_eq Finset.card_univ).trans hα
  rw [← lambdaPartitionChain_dirac_zero, lambdaPartitionChain_Q]
  unfold lambdaPartitionQ lambdaPartitionRate
  by_cases hσπ : σ = π
  · subst σ
    rw [distinctMoranModel,
      singleSweepModel_ancestralMatrix_diag hM _ _ _ (distinctMoranPMF_zero M hM) hα π,
      Matrix.one_apply_eq]
    simp only [↓reduceIte]
    have hno : ∑ s ∈ mergeSets π,
        (if mergeBlocks π s = π then lambdaRate (Measure.dirac 0) π.parts.card s.card else 0) =
        0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      obtain ⟨hsub, hs2⟩ := mem_mergeSets.mp hs
      have hne : mergeBlocks π s ≠ π := fun h => by
        have hc := card_parts_mergeBlocks_add hsub hs2; rw [h] at hc; omega
      simp [hne]
    rw [hno, zero_sub, mul_neg, ← sub_eq_add_neg]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    obtain ⟨hsub, hs2⟩ := mem_mergeSets.mp hs
    have hsb : s.card ≤ π.parts.card := Finset.card_le_card hsub
    rw [lambdaRate_dirac_zero]
    by_cases hk2 : s.card = 2
    · rw [distinctMoran_sweepMergerProb hM hb hs2 hsb]
      simp [hk2]
    · rw [distinctMoran_sweepMergerProb hM hb hs2 hsb]
      simp [hk2, zero_pow (by omega : s.card - 2 ≠ 0)]
  · rw [Matrix.one_apply_ne (Ne.symm hσπ), zero_add, ite_eq_right hσπ, sub_zero]
    by_cases hex : ∃ s ∈ mergeSets π, mergeBlocks π s = σ
    · obtain ⟨s, hs, rfl⟩ := hex
      obtain ⟨hsub, hs2⟩ := mem_mergeSets.mp hs
      have hsb : s.card ≤ π.parts.card := Finset.card_le_card hsub
      rw [distinctMoranModel,
        singleSweepModel_ancestralMatrix_mergeBlocks hM _ _ _ (distinctMoranPMF_zero M hM) π hs,
        Finset.sum_eq_single s]
      · simp only [↓reduceIte, lambdaRate_dirac_zero]
        by_cases hk2 : s.card = 2
        · rw [distinctMoran_sweepMergerProb hM hb hs2 hsb]; simp [hk2]
        · rw [distinctMoran_sweepMergerProb hM hb hs2 hsb]
          simp [hk2, zero_pow (by omega : s.card - 2 ≠ 0)]
      · intro t ht hts
        have hne : mergeBlocks π t ≠ mergeBlocks π s := fun h =>
          hts (mergeBlocks_injOn_mergeSets π ht hs h)
        simp [hne]
      · intro h; exact absurd hs h
    · push Not at hex
      rw [distinctMoranModel,
        singleSweepModel_ancestralMatrix_eq_zero_of_not_mergeBlocks hM _ _ _
        (distinctMoranPMF_zero M hM) π σ hσπ hex]
      have hzero : ∑ s ∈ mergeSets π, (if mergeBlocks π s = σ then
          lambdaRate (Measure.dirac 0) π.parts.card s.card else 0) = 0 :=
        Finset.sum_eq_zero fun s hs => by simp [hex s hs]
      rw [hzero, mul_zero]

theorem distinctMoranModel_pairCoalProb {M : ℕ} (hM : 2 ≤ M) :
    (distinctMoranModel M hM).pairCoalProb = 2 / ((M : ℝ) * ((M : ℝ) - 1)) := by
  rw [distinctMoranModel, singleSweepModel_pairCoalProb hM _ _ _ (distinctMoranPMF_zero M hM),
    distinctMoran_sweepMergerProb hM hM le_rfl le_rfl]
  simp

end DistinctMoranModel

section PositiveProfileClock

/-- Positive continuous population-size profile `ν : [0, ∞) → (0, ∞)`.
    Source: freund2020, Eq. (4), p. 4. -/
structure IsPositiveContinuousProfile (ν : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn ν (Set.Ici 0)
  pos : ∀ t, 0 ≤ t → 0 < ν t

theorem IsPositiveContinuousProfile.exists_pos_lower {ν : ℝ → ℝ}
    (hν : IsPositiveContinuousProfile ν) {T : ℝ} (hT : 0 ≤ T) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Icc 0 T, c ≤ ν t := by
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hT)
    (hν.continuousOn.mono fun _ hu => hu.1)
  exact ⟨ν x, hν.pos x hx.1, fun t ht => hmin ht⟩

theorem IsPositiveContinuousProfile.continuousOn_rpow_neg {ν : ℝ → ℝ}
    (hν : IsPositiveContinuousProfile ν) (γ : ℝ) :
    ContinuousOn (fun u => (ν u) ^ (-γ)) (Set.Ici 0) :=
  fun u hu => (hν.continuousOn u hu).rpow_const (Or.inl (hν.pos u hu).ne')

/-- Cumulative coalescent clock `G(t) = ∫_0^t ν(u)^{-γ} du` as a map `ℝ≥0 → ℝ≥0`.
    Source: freund2020, Eq. (4), p. 4; Proposition 2.6, p. 7; Theorem 2.1, pp. 5–6. -/
noncomputable def powerClock (ν : ℝ → ℝ) (γ : ℝ) (t : ℝ≥0) : ℝ≥0 :=
  ⟨max 0 (∫ u in (0 : ℝ)..(t : ℝ), (ν u) ^ (-γ)), le_max_left _ _⟩

theorem powerClock_coe {ν : ℝ → ℝ} (hν : IsPositiveContinuousProfile ν) (γ : ℝ) (t : ℝ≥0) :
    (powerClock ν γ t : ℝ) = ∫ u in (0 : ℝ)..(t : ℝ), (ν u) ^ (-γ) := by
  change max 0 (∫ u in (0 : ℝ)..(t : ℝ), (ν u) ^ (-γ)) = _
  refine max_eq_right (intervalIntegral.integral_nonneg t.property fun u hu => ?_)
  exact Real.rpow_nonneg (hν.pos u hu.1).le _

theorem powerClock_zero (ν : ℝ → ℝ) (γ : ℝ) : powerClock ν γ 0 = 0 := by
  apply Subtype.ext
  change max 0 (∫ u in (0 : ℝ)..(0 : ℝ), (ν u) ^ (-γ)) = 0
  simp

theorem powerClock_sub {ν : ℝ → ℝ} (hν : IsPositiveContinuousProfile ν) (γ : ℝ) (s t : ℝ≥0) :
    (powerClock ν γ t : ℝ) - (powerClock ν γ s : ℝ) = ∫ u in (s : ℝ)..(t : ℝ), (ν u) ^ (-γ) := by
  rw [powerClock_coe hν, powerClock_coe hν]
  have hint : ∀ a : ℝ, 0 ≤ a → IntervalIntegrable (fun u => (ν u) ^ (-γ)) volume 0 a :=
    fun a ha => ((hν.continuousOn_rpow_neg γ).mono (by
      rw [Set.uIcc_of_le ha]; exact fun _ hu => hu.1)).intervalIntegrable
  exact intervalIntegral.integral_interval_sub_left (hint t t.property) (hint s s.property)

theorem strictMono_powerClock {ν : ℝ → ℝ} (hν : IsPositiveContinuousProfile ν) (γ : ℝ) :
    StrictMono (powerClock ν γ) := by
  intro s t hst
  change (powerClock ν γ s : ℝ) < (powerClock ν γ t : ℝ)
  have hint : IntervalIntegrable (fun u => (ν u) ^ (-γ)) volume (s : ℝ) (t : ℝ) :=
    ((hν.continuousOn_rpow_neg γ).mono (by
      rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr hst.le)]
      exact fun _ hu => s.property.trans hu.1)).intervalIntegrable
  have hpos : 0 < ∫ u in (s : ℝ)..(t : ℝ), (ν u) ^ (-γ) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hint
      (fun u hu => Real.rpow_pos_of_pos (hν.pos u (s.property.trans hu.1.le)) _) hst
  linarith [powerClock_sub hν γ s t]

theorem continuous_powerClock {ν : ℝ → ℝ} (hν : IsPositiveContinuousProfile ν) (γ : ℝ) :
    Continuous (powerClock ν γ) := by
  refine continuous_induced_rng.mpr (continuous_iff_continuousAt.mpr fun t => ?_)
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.property
  have heq : (fun x : ℝ≥0 => (powerClock ν γ x : ℝ)) =
      (fun y : ℝ => ∫ u in (0 : ℝ)..y, (ν u) ^ (-γ)) ∘ Subtype.val := by
    funext x; exact powerClock_coe hν γ x
  change ContinuousAt (fun x : ℝ≥0 => (powerClock ν γ x : ℝ)) t
  rw [heq]
  have hint : IntervalIntegrable (fun u => (ν u) ^ (-γ)) volume 0 ((t : ℝ) + 1) :=
    ((hν.continuousOn_rpow_neg γ).mono (by
      rw [Set.uIcc_of_le (by linarith)]; exact fun _ hu => hu.1)).intervalIntegrable
  have hmem0 : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) ((t : ℝ) + 1) := Set.left_mem_uIcc
  have hc := intervalIntegral.continuousOn_primitive_interval' hint hmem0
  rw [Set.uIcc_of_le (by linarith)] at hc
  have hmem : Set.Icc (0 : ℝ) ((t : ℝ) + 1) ∈ 𝓝[Set.Ici (0 : ℝ)] (t : ℝ) := by
    rw [← Set.Ici_inter_Iic]
    exact Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds (by linarith)))
  have hcwithin : ContinuousWithinAt (fun y : ℝ => ∫ u in (0 : ℝ)..y, (ν u) ^ (-γ))
      (Set.Ici 0) (t : ℝ) := (hc (t : ℝ) ⟨ht0, by linarith⟩).mono_of_mem_nhdsWithin hmem
  have hmap : Tendsto (Subtype.val : ℝ≥0 → ℝ) (𝓝 t) (𝓝[Set.Ici 0] (t : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨NNReal.continuous_coe.continuousAt.tendsto,
      Eventually.of_forall fun x => x.property⟩
  exact hcwithin.tendsto.comp hmap

end PositiveProfileClock

section MoranVaryingSizeLimit

/-- Coalescent time step `2 / (N + 2)^2` for the varying-size Moran scaling limit. -/
noncomputable def moranTimeStep (N : ℕ) : ℝ := 2 / (((N + 2 : ℕ) : ℝ) ^ 2)

theorem moranTimeStep_pos (N : ℕ) : 0 < moranTimeStep N := by
  unfold moranTimeStep; positivity

theorem tendsto_moranTimeStep_zero : Tendsto moranTimeStep atTop (𝓝 0) := by
  have hN : Tendsto (fun N : ℕ => ((N + 2 : ℕ) : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  exact tendsto_const_nhds.div_atTop hN

/-- Population-size schedule `N_r = max (max n 2) ⌊(N + 2) ν(r · 2 / (N + 2)^2)⌋₊`.
    Source: freund2020, Proposition 2.6, p. 7; Eq. (4), p. 4. -/
noncomputable def moranSizeSchedule (n : ℕ) (ν : ℝ → ℝ) (N r : ℕ) : ℕ :=
  max (max n 2) ⌊((N + 2 : ℕ) : ℝ) * ν ((r : ℝ) * moranTimeStep N)⌋₊

theorem le_moranSizeSchedule_n (n : ℕ) (ν : ℝ → ℝ) (N r : ℕ) :
    n ≤ moranSizeSchedule n ν N r :=
  (le_max_left n 2).trans (le_max_left _ _)

theorem two_le_moranSizeSchedule (n : ℕ) (ν : ℝ → ℝ) (N r : ℕ) :
    2 ≤ moranSizeSchedule n ν N r :=
  (le_max_right n 2).trans (le_max_left _ _)

/-- Step-`r` ancestral partition chain of the varying-size Moran model on `Fin n`. -/
noncomputable def moranVaryingStep (n : ℕ) (ν : ℝ → ℝ) (N r : ℕ) :
    FinChain (Finpartition (univ : Finset (Fin n))) :=
  (distinctMoranModel (moranSizeSchedule n ν N r) (two_le_moranSizeSchedule n ν N r)).ancestralChain
    (Fin n) (by simpa only [Fintype.card_fin] using le_moranSizeSchedule_n n ν N r)

/-- Exact step weight `h_r = 2 / (N_r (N_r - 1))` of the varying-size Moran chain. -/
noncomputable def moranVaryingStepWeight (n : ℕ) (ν : ℝ → ℝ) (N r : ℕ) : ℝ :=
  2 / ((moranSizeSchedule n ν N r : ℝ) * ((moranSizeSchedule n ν N r : ℝ) - 1))

theorem moranVaryingStepWeight_nonneg (n : ℕ) (ν : ℝ → ℝ) (N r : ℕ) :
    0 ≤ moranVaryingStepWeight n ν N r := by
  have h2 : (2 : ℝ) ≤ moranSizeSchedule n ν N r := by
    exact_mod_cast two_le_moranSizeSchedule n ν N r
  unfold moranVaryingStepWeight
  have : 0 < (moranSizeSchedule n ν N r : ℝ) - 1 := by linarith
  positivity

theorem moranVaryingStep_exact (n : ℕ) (ν : ℝ → ℝ) (N r : ℕ)
    (π σ : Finpartition (univ : Finset (Fin n))) :
    (moranVaryingStep n ν N r).P π σ =
      (1 : Matrix _ _ ℝ) π σ + moranVaryingStepWeight n ν N r * (partitionChain (Fin n)).Q π σ :=
  distinctMoranModel_ancestralMatrix (two_le_moranSizeSchedule n ν N r)
    (by simpa only [Fintype.card_fin] using le_moranSizeSchedule_n n ν N r) π σ

theorem moranVaryingStep_monotone (n : ℕ) (ν : ℝ → ℝ) (N r : ℕ)
    (π σ : Finpartition (univ : Finset (Fin n))) (hne : (moranVaryingStep n ν N r).P π σ ≠ 0) :
    π ≤ σ := by
  by_contra hnot
  exact hne ((distinctMoranModel _ _).ancestralMatrix_eq_zero_of_not_refines hnot)

theorem moranVarying_clock_sum_tendsto (n : ℕ) {ν : ℝ → ℝ} (hν : IsPositiveContinuousProfile ν)
    (s t : ℝ≥0) (hst : s ≤ t) :
    Tendsto (fun N => ∑ k ∈ Ico ⌊(s : ℝ) / moranTimeStep N⌋₊ ⌊(t : ℝ) / moranTimeStep N⌋₊,
      moranVaryingStepWeight n ν N k) atTop
      (𝓝 ((powerClock ν 2 t : ℝ) - (powerClock ν 2 s : ℝ))) := by
  rw [powerClock_sub hν 2 s t]
  have hriem := tendsto_riemannSum_Ico_of_continuousOn (hν.continuousOn_rpow_neg 2)
    moranTimeStep_pos tendsto_moranTimeStep_zero s.property (NNReal.coe_le_coe.mpr hst)
  obtain ⟨c_min, hc_min, hlow⟩ := hν.exists_pos_lower (show (0 : ℝ) ≤ (t : ℝ) from t.property)
  have hdiff : Tendsto (fun N =>
      (∑ k ∈ Ico ⌊(s : ℝ) / moranTimeStep N⌋₊ ⌊(t : ℝ) / moranTimeStep N⌋₊,
        moranVaryingStepWeight n ν N k) -
      (∑ k ∈ Ico ⌊(s : ℝ) / moranTimeStep N⌋₊ ⌊(t : ℝ) / moranTimeStep N⌋₊,
        moranTimeStep N * (ν ((k : ℝ) * moranTimeStep N)) ^ (-(2 : ℝ)))) atTop (𝓝 0) := by
    let C : ℝ := 16 / c_min ^ 3 * ((t : ℝ) + 1)
    have hlim : Tendsto (fun N : ℕ => C / ((N + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    refine squeeze_zero_norm' ?_ hlim
    have hbig : ∀ᶠ N : ℕ in atTop,
        max 4 (((max n 2 : ℕ) : ℝ) + 2) / c_min ≤ ((N + 2 : ℕ) : ℝ) ∧
        moranTimeStep N ≤ 1 := by
      have h1 : ∀ᶠ N : ℕ in atTop,
          max 4 (((max n 2 : ℕ) : ℝ) + 2) / c_min ≤ ((N + 2 : ℕ) : ℝ) :=
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)).eventually_ge_atTop _
      have h2 : ∀ᶠ N : ℕ in atTop, moranTimeStep N ≤ 1 :=
        (tendsto_moranTimeStep_zero.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h => h.le
      exact h1.and h2
    filter_upwards [hbig] with N ⟨hNbig, hc1⟩
    have hts : 0 < moranTimeStep N := moranTimeStep_pos N
    rw [← Finset.sum_sub_distrib, Real.norm_eq_abs]
    have hterm : ∀ k ∈ Ico ⌊(s : ℝ) / moranTimeStep N⌋₊ ⌊(t : ℝ) / moranTimeStep N⌋₊,
        |moranVaryingStepWeight n ν N k -
          moranTimeStep N * (ν ((k : ℝ) * moranTimeStep N)) ^ (-(2 : ℝ))| ≤
        (16 / c_min ^ 3 / ((N + 2 : ℕ) : ℝ)) * moranTimeStep N := by
      intro k hk
      have hkt : (k : ℝ) * moranTimeStep N ≤ (t : ℝ) := by
        have hklt : k < ⌊(t : ℝ) / moranTimeStep N⌋₊ := (Finset.mem_Ico.mp hk).2
        have hfl : (⌊(t : ℝ) / moranTimeStep N⌋₊ : ℝ) * moranTimeStep N ≤ (t : ℝ) :=
          (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg t.property
            hts.le)) hts.le).trans_eq (div_mul_cancel₀ (t : ℝ) hts.ne')
        have hk' : (k : ℝ) ≤ (⌊(t : ℝ) / moranTimeStep N⌋₊ : ℝ) := by exact_mod_cast hklt.le
        nlinarith
      have hv_ge : c_min ≤ ν ((k : ℝ) * moranTimeStep N) := hlow _ ⟨by positivity, hkt⟩
      set v := ν ((k : ℝ) * moranTimeStep N)
      set M_real := ((N + 2 : ℕ) : ℝ)
      have hM_pos : 0 < M_real := by positivity
      have hv_pos : 0 < v := hc_min.trans_le hv_ge
      have hMc : max 4 (((max n 2 : ℕ) : ℝ) + 2) ≤ M_real * c_min :=
        (div_le_iff₀ hc_min).mp hNbig
      have hMv4 : 4 ≤ M_real * v :=
        (le_max_left _ _).trans (hMc.trans (mul_le_mul_of_nonneg_left hv_ge hM_pos.le))
      have hMvn : ((max n 2 : ℕ) : ℝ) + 2 ≤ M_real * v :=
        (le_max_right _ _).trans (hMc.trans (mul_le_mul_of_nonneg_left hv_ge hM_pos.le))
      have hfl_ge : max n 2 ≤ ⌊M_real * v⌋₊ :=
        Nat.le_floor (by linarith)
      have hsched : moranSizeSchedule n ν N k = ⌊M_real * v⌋₊ := max_eq_right hfl_ge
      set Nr : ℝ := (moranSizeSchedule n ν N k : ℝ)
      have hNr_le : Nr ≤ M_real * v := by
        dsimp [Nr]; rw [hsched]; exact Nat.floor_le (by positivity)
      have hNr_gt : M_real * v - 1 < Nr := by
        dsimp [Nr]; rw [hsched]
        linarith [Nat.lt_floor_add_one (M_real * v)]
      have hNr_half : M_real * v / 2 ≤ Nr - 1 := by linarith
      have hNr_pos : 0 < Nr := by linarith
      have hNr1_pos : 0 < Nr - 1 := by linarith
      have hrpow : v ^ (-(2 : ℝ)) = (v ^ 2)⁻¹ := by
        rw [Real.rpow_neg hv_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hrhs : moranTimeStep N * v ^ (-(2 : ℝ)) = 2 / (M_real * v) ^ 2 := by
        rw [moranTimeStep, hrpow]
        change (2 / M_real ^ 2) * (v ^ 2)⁻¹ = 2 / (M_real * v) ^ 2
        field_simp
      have hdiff_eq : moranVaryingStepWeight n ν N k - moranTimeStep N * v ^ (-(2 : ℝ)) =
          2 * ((M_real * v) ^ 2 - Nr * (Nr - 1)) / (Nr * (Nr - 1) * (M_real * v) ^ 2) := by
        rw [moranVaryingStepWeight, hrhs]
        change 2 / (Nr * (Nr - 1)) - 2 / (M_real * v) ^ 2 = _
        field_simp
      rw [hdiff_eq]
      have hnum_nn : 0 ≤ (M_real * v) ^ 2 - Nr * (Nr - 1) := by nlinarith
      have hnum_le : (M_real * v) ^ 2 - Nr * (Nr - 1) ≤ 3 * (M_real * v) := by
        have hsq : Nr * (Nr - 1) ≥ (M_real * v - 1) * (M_real * v - 2) := by nlinarith
        nlinarith
      have hden_pos : 0 < Nr * (Nr - 1) * (M_real * v) ^ 2 := by positivity
      have hden_ge : (M_real * v) ^ 4 / 4 ≤ Nr * (Nr - 1) * (M_real * v) ^ 2 := by
        have h1 : (M_real * v) ^ 2 / 4 ≤ Nr * (Nr - 1) := by nlinarith
        nlinarith [sq_nonneg (M_real * v)]
      rw [abs_of_nonneg (div_nonneg (by positivity) hden_pos.le)]
      calc 2 * ((M_real * v) ^ 2 - Nr * (Nr - 1)) / (Nr * (Nr - 1) * (M_real * v) ^ 2)
          ≤ 2 * (3 * (M_real * v)) / ((M_real * v) ^ 4 / 4) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) hden_ge
        _ = 24 / (M_real * v) ^ 3 := by field_simp; ring
        _ ≤ 32 / (M_real * c_min) ^ 3 := by
            have hpow : (M_real * c_min) ^ 3 ≤ (M_real * v) ^ 3 :=
              pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hv_ge hM_pos.le) 3
            exact div_le_div₀ (by positivity) (by norm_num) (by positivity) hpow
        _ = (16 / c_min ^ 3 / M_real) * moranTimeStep N := by
            rw [moranTimeStep]
            change 32 / (M_real * c_min) ^ 3 = (16 / c_min ^ 3 / M_real) * (2 / M_real ^ 2)
            field_simp; ring
    calc |∑ k ∈ Ico ⌊(s : ℝ) / moranTimeStep N⌋₊ ⌊(t : ℝ) / moranTimeStep N⌋₊,
            (moranVaryingStepWeight n ν N k -
              moranTimeStep N * (ν ((k : ℝ) * moranTimeStep N)) ^ (-(2 : ℝ)))|
        ≤ ∑ k ∈ Ico ⌊(s : ℝ) / moranTimeStep N⌋₊ ⌊(t : ℝ) / moranTimeStep N⌋₊,
            |moranVaryingStepWeight n ν N k -
              moranTimeStep N * (ν ((k : ℝ) * moranTimeStep N)) ^ (-(2 : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Ico ⌊(s : ℝ) / moranTimeStep N⌋₊ ⌊(t : ℝ) / moranTimeStep N⌋₊,
            (16 / c_min ^ 3 / ((N + 2 : ℕ) : ℝ)) * moranTimeStep N := Finset.sum_le_sum hterm
      _ = ((⌊(t : ℝ) / moranTimeStep N⌋₊ - ⌊(s : ℝ) / moranTimeStep N⌋₊ : ℕ) : ℝ) *
            ((16 / c_min ^ 3 / ((N + 2 : ℕ) : ℝ)) * moranTimeStep N) := by simp [Nat.card_Ico]
      _ ≤ C / ((N + 2 : ℕ) : ℝ) := by
          have hcard_le : ((⌊(t : ℝ) / moranTimeStep N⌋₊ -
              ⌊(s : ℝ) / moranTimeStep N⌋₊ : ℕ) : ℝ) * moranTimeStep N ≤ (t : ℝ) + 1 := by
            have hsub : ⌊(t : ℝ) / moranTimeStep N⌋₊ - ⌊(s : ℝ) / moranTimeStep N⌋₊ ≤
                ⌊(t : ℝ) / moranTimeStep N⌋₊ := Nat.sub_le _ _
            have h1 : ((⌊(t : ℝ) / moranTimeStep N⌋₊ -
                ⌊(s : ℝ) / moranTimeStep N⌋₊ : ℕ) : ℝ) ≤
                (⌊(t : ℝ) / moranTimeStep N⌋₊ : ℝ) := by exact_mod_cast hsub
            have hfl : (⌊(t : ℝ) / moranTimeStep N⌋₊ : ℝ) * moranTimeStep N ≤ (t : ℝ) :=
              (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg t.property
                hts.le)) hts.le).trans_eq (div_mul_cancel₀ (t : ℝ) hts.ne')
            nlinarith
          have hrew : ((⌊(t : ℝ) / moranTimeStep N⌋₊ -
                ⌊(s : ℝ) / moranTimeStep N⌋₊ : ℕ) : ℝ) *
              ((16 / c_min ^ 3 / ((N + 2 : ℕ) : ℝ)) * moranTimeStep N) =
              (16 / c_min ^ 3 / ((N + 2 : ℕ) : ℝ)) *
                (((⌊(t : ℝ) / moranTimeStep N⌋₊ - ⌊(s : ℝ) / moranTimeStep N⌋₊ : ℕ) : ℝ) *
                  moranTimeStep N) := by ring
          rw [hrew]
          have hCeq : C / ((N + 2 : ℕ) : ℝ) =
              (16 / c_min ^ 3 / ((N + 2 : ℕ) : ℝ)) * ((t : ℝ) + 1) := by dsimp [C]; ring
          rw [hCeq]
          exact mul_le_mul_of_nonneg_left hcard_le (by positivity)
  simpa using hdiff.add hriem

theorem moranVarying_stepWeight_bound (n : ℕ) {ν : ℝ → ℝ} (hν : IsPositiveContinuousProfile ν)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N in atTop, ∀ k ≤ ⌊T / moranTimeStep N⌋₊,
      moranVaryingStepWeight n ν N k ≤ K * moranTimeStep N := by
  obtain ⟨c_min, hc_min, hlow⟩ := hν.exists_pos_lower hT
  refine ⟨4 / c_min ^ 2, by positivity, ?_⟩
  have hbig : ∀ᶠ N : ℕ in atTop, 4 / c_min ≤ ((N + 2 : ℕ) : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)).eventually_ge_atTop _
  filter_upwards [hbig] with N hN k hk
  have hts : 0 < moranTimeStep N := moranTimeStep_pos N
  have hkt : (k : ℝ) * moranTimeStep N ≤ T := by
    have hfl : (⌊T / moranTimeStep N⌋₊ : ℝ) * moranTimeStep N ≤ T :=
      (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hT
        hts.le)) hts.le).trans_eq (div_mul_cancel₀ T hts.ne')
    have hk' : (k : ℝ) ≤ (⌊T / moranTimeStep N⌋₊ : ℝ) := by exact_mod_cast hk
    nlinarith
  have hv_ge : c_min ≤ ν ((k : ℝ) * moranTimeStep N) := hlow _ ⟨by positivity, hkt⟩
  set M_real := ((N + 2 : ℕ) : ℝ)
  have hMc : 4 ≤ M_real * c_min := (div_le_iff₀ hc_min).mp hN
  have hNr_ge : M_real * c_min / 2 ≤ (moranSizeSchedule n ν N k : ℝ) - 1 := by
    have h1 : ⌊M_real * ν ((k : ℝ) * moranTimeStep N)⌋₊ ≤ moranSizeSchedule n ν N k :=
      le_max_right _ _
    have h2 : M_real * ν ((k : ℝ) * moranTimeStep N) - 1 <
        (⌊M_real * ν ((k : ℝ) * moranTimeStep N)⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one (M_real * ν ((k : ℝ) * moranTimeStep N))]
    have h3 : (⌊M_real * ν ((k : ℝ) * moranTimeStep N)⌋₊ : ℝ) ≤
        (moranSizeSchedule n ν N k : ℝ) := by exact_mod_cast h1
    have h4 : M_real * c_min ≤ M_real * ν ((k : ℝ) * moranTimeStep N) :=
      mul_le_mul_of_nonneg_left hv_ge (by positivity)
    linarith
  have hden : (M_real * c_min) ^ 2 / 4 ≤
      (moranSizeSchedule n ν N k : ℝ) * ((moranSizeSchedule n ν N k : ℝ) - 1) := by nlinarith
  unfold moranVaryingStepWeight moranTimeStep
  calc 2 / ((moranSizeSchedule n ν N k : ℝ) * ((moranSizeSchedule n ν N k : ℝ) - 1))
      ≤ 2 / ((M_real * c_min) ^ 2 / 4) :=
        div_le_div₀ zero_le_two le_rfl (by positivity) hden
    _ = 4 / c_min ^ 2 * (2 / M_real ^ 2) := by field_simp

/-- Inhomogeneous transition-matrix convergence for the varying-size Moran model to
    `exp((G(t) - G(s)) Q_Kingman)` with `G(t) = ∫_0^t ν(u)^{-2} du`.
    Source: freund2020, Proposition 2.6, p. 7; Eq. (4), p. 4. -/
theorem moranVarying_matProd_tendsto (n : ℕ) {ν : ℝ → ℝ} (hν : IsPositiveContinuousProfile ν)
    (s t : ℝ≥0) (hst : s ≤ t) (π σ : Finpartition (univ : Finset (Fin n))) :
    Tendsto (fun N => matProd (fun k => (moranVaryingStep n ν N k).P)
        ⌊(s : ℝ) / moranTimeStep N⌋₊
        (⌊(t : ℝ) / moranTimeStep N⌋₊ - ⌊(s : ℝ) / moranTimeStep N⌋₊) π σ)
      atTop (𝓝 ((partitionChain (Fin n)).semigroup
        ((powerClock ν 2 t : ℝ) - (powerClock ν 2 s : ℝ)) π σ)) := by
  obtain ⟨K, hK, hKbd⟩ := moranVarying_stepWeight_bound n hν t.property
  refine tendsto_matProd_exp_matrix_apply
    (P := fun N k => (moranVaryingStep n ν N k).P)
    (h := fun N k => moranVaryingStepWeight n ν N k)
    (Q := (partitionChain (Fin n)).Q)
    (a := fun N => ⌊(s : ℝ) / moranTimeStep N⌋₊)
    (b := fun N => ⌊(t : ℝ) / moranTimeStep N⌋₊)
    (fun N => Nat.floor_mono (div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr hst)
      (moranTimeStep_pos N).le))
    (moranVaryingStepWeight_nonneg n ν)
    (moranVarying_clock_sum_tendsto n hν s t hst)
    (η := fun N => K * moranTimeStep N)
    (by simpa using tendsto_moranTimeStep_zero.const_mul K)
    (hKbd.mono fun N hN k hk => hN k (Finset.mem_Ico.mp hk).2.le)
    (fun a b => by
      have hzero : ∀ N, ∑ k ∈ Ico ⌊(s : ℝ) / moranTimeStep N⌋₊ ⌊(t : ℝ) / moranTimeStep N⌋₊,
          |(moranVaryingStep n ν N k).P a b - (1 : Matrix _ _ ℝ) a b -
            moranVaryingStepWeight n ν N k * (partitionChain (Fin n)).Q a b| = 0 := by
        intro N
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [moranVaryingStep_exact n ν N k a b]
        simp
      simp_rw [hzero]
      exact tendsto_const_nhds)
    π σ

theorem moranVarying_jump_bound (n : ℕ) {ν : ℝ → ℝ} (hν : IsPositiveContinuousProfile ν)
    {T : ℝ} (hT : 0 < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N in atTop, ∀ k < ⌊T / moranTimeStep N⌋₊,
      ∀ π : Finpartition (univ : Finset (Fin n)),
        1 - (moranVaryingStep n ν N k).P π π ≤ B * moranTimeStep N := by
  obtain ⟨K, hK, hKbd⟩ := moranVarying_stepWeight_bound n hν hT.le
  have hcn : (0 : ℝ) ≤ (coalRate n : ℝ) := by exact_mod_cast coalRate_nonneg n
  refine ⟨(coalRate n : ℝ) * K, mul_nonneg hcn hK, ?_⟩
  filter_upwards [hKbd] with N hN k hk π
  rw [moranVaryingStep_exact n ν N k π π, Matrix.one_apply_eq]
  have hQ : (partitionChain (Fin n)).Q π π = -(coalRate π.parts.card : ℝ) := by
    have h1 : (partitionChain (Fin n)).Q π π = -(partitionChain (Fin n)).rate π := by
      rw [RateChain.rate, neg_neg]
    rw [h1, partitionChain_rate]
  rw [hQ]
  have hcard : π.parts.card ≤ n := by simpa using π.card_parts_le_card
  have hcr : (coalRate π.parts.card : ℝ) ≤ (coalRate n : ℝ) := by
    rw [coalRate_cast_eq_choose, coalRate_cast_eq_choose]
    exact_mod_cast Nat.choose_le_choose 2 hcard
  have hhk := hN k hk.le
  have h1 : 1 - (1 + moranVaryingStepWeight n ν N k * -(coalRate π.parts.card : ℝ)) =
      (coalRate π.parts.card : ℝ) * moranVaryingStepWeight n ν N k := by ring
  rw [h1]
  calc (coalRate π.parts.card : ℝ) * moranVaryingStepWeight n ν N k
      ≤ (coalRate n : ℝ) * (K * moranTimeStep N) :=
        mul_le_mul hcr hhk (moranVaryingStepWeight_nonneg n ν N k) hcn
    _ = (coalRate n : ℝ) * K * moranTimeStep N := by ring

/-- Compact-horizon Skorokhod `J₁` convergence on `D T (Finpartition (univ : Finset (Fin n)))`
    for the varying-size Moran model to time-changed Kingman at `G(t) = ∫_0^t ν(u)^{-2} du`.
    Source: freund2020, Proposition 2.6, p. 7; Eq. (4), p. 4. -/
theorem moranVarying_compactJ1_tendsto (n : ℕ)
    [MetricSpace (Finpartition (univ : Finset (Fin n)))]
    [MeasurableSpace (Finpartition (univ : Finset (Fin n)))]
    [DiscreteMeasurableSpace (Finpartition (univ : Finset (Fin n)))]
    [BorelSpace (Finpartition (univ : Finset (Fin n)))]
    {ν : ℝ → ℝ} (hν : IsPositiveContinuousProfile ν)
    (x : Finpartition (univ : Finset (Fin n))) {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T (Finpartition (univ : Finset (Fin n))))]
    [BorelSpace (D T (Finpartition (univ : Finset (Fin n))))] :
    Tendsto
      (fun N => inhomCompactGridProbLaw (moranVaryingStep n ν N) (c := moranTimeStep N) hT x)
      atTop
      (𝓝 (timeChangedCompactProbLaw (partitionChain (Fin n)) (powerClock ν 2)
        (continuous_powerClock hν 2) (strictMono_powerClock hν 2) x hT)) := by
  classical
  exact tendsto_inhomCompactGrid_skorokhod (moranVaryingStep n ν) (moranVaryingStep_monotone n ν)
    moranTimeStep moranTimeStep_pos tendsto_moranTimeStep_zero
    (partitionChain (Fin n)) (powerClock ν 2)
    (continuous_powerClock hν 2) (strictMono_powerClock hν 2) (powerClock_zero ν 2)
    x hT (moranVarying_jump_bound n hν hT) (moranVarying_matProd_tendsto n hν)

/-- Full half-line Skorokhod `J₁` convergence on `HalfLineCadlag (Finpartition (Fin n))`
    for the varying-size Moran model to time-changed Kingman at `G(t) = ∫_0^t ν(u)^{-2} du`.
    Source: freund2020, Proposition 2.6, p. 7; Eq. (4), p. 4. -/
theorem moranVarying_halfLineJ1_tendsto (n : ℕ)
    [MetricSpace (Finpartition (univ : Finset (Fin n)))]
    [MeasurableSpace (Finpartition (univ : Finset (Fin n)))]
    [DiscreteMeasurableSpace (Finpartition (univ : Finset (Fin n)))]
    [BorelSpace (Finpartition (univ : Finset (Fin n)))]
    {ν : ℝ → ℝ} (hν : IsPositiveContinuousProfile ν)
    (x : Finpartition (univ : Finset (Fin n))) :
    letI : MetricSpace (HalfLineCadlag (Finpartition (univ : Finset (Fin n)))) :=
      averagedLogHalfLineMetric _
    letI : UniformSpace (HalfLineCadlag (Finpartition (univ : Finset (Fin n)))) :=
      (averagedLogHalfLineMetric _).toPseudoMetricSpace.toUniformSpace
    letI : TopologicalSpace (HalfLineCadlag (Finpartition (univ : Finset (Fin n)))) :=
      (averagedLogHalfLineUniformity _).toTopologicalSpace
    letI : MeasurableSpace (HalfLineCadlag (Finpartition (univ : Finset (Fin n)))) :=
      @borel _ (averagedHalfLineTopology _)
    letI : BorelSpace (HalfLineCadlag (Finpartition (univ : Finset (Fin n)))) :=
      ⟨by change @borel _ (averagedHalfLineTopology _) =
            @borel _ (averagedLogHalfLineUniformity _).toTopologicalSpace
          rw [averagedLogHalfLineUniformity_topology]⟩
    Tendsto
      (fun N => inhomHalfLineGridProbLaw (moranVaryingStep n ν N) (moranTimeStep_pos N) x)
      atTop
      (𝓝 (timeChangedHalfLineProbLaw (partitionChain (Fin n)) (powerClock ν 2)
        (continuous_powerClock hν 2) (strictMono_powerClock hν 2) x)) := by
  classical
  exact tendsto_inhomHalfLineGrid_skorokhod (moranVaryingStep n ν) (moranVaryingStep_monotone n ν)
    moranTimeStep moranTimeStep_pos tendsto_moranTimeStep_zero
    (partitionChain (Fin n)) (powerClock ν 2)
    (continuous_powerClock hν 2) (strictMono_powerClock hν 2) (powerClock_zero ν 2)
    x (fun _ hT => moranVarying_jump_bound n hν hT) (moranVarying_matProd_tendsto n hν)

/-- Existential schedule form of Freund (2020) Proposition 2.6: for every positive continuous
    profile `ν`, there exists a population-size schedule `M : ℕ → ℕ → ℕ` whose rescaled Moran
    sample genealogy converges in half-line Skorokhod `J₁` to Kingman run at
    `G(t) = ∫_0^t ν(u)^{-2} du`.
    Source: freund2020, Proposition 2.6, p. 7; Eq. (4), p. 4. -/
theorem freund_prop2_6_moran_varying_n_exists_schedule (n : ℕ)
    [MetricSpace (Finpartition (univ : Finset (Fin n)))]
    [MeasurableSpace (Finpartition (univ : Finset (Fin n)))]
    [DiscreteMeasurableSpace (Finpartition (univ : Finset (Fin n)))]
    [BorelSpace (Finpartition (univ : Finset (Fin n)))]
    {ν : ℝ → ℝ} (hν : IsPositiveContinuousProfile ν)
    (x : Finpartition (univ : Finset (Fin n))) :
    letI : MetricSpace (HalfLineCadlag (Finpartition (univ : Finset (Fin n)))) :=
      averagedLogHalfLineMetric _
    letI : UniformSpace (HalfLineCadlag (Finpartition (univ : Finset (Fin n)))) :=
      (averagedLogHalfLineMetric _).toPseudoMetricSpace.toUniformSpace
    letI : TopologicalSpace (HalfLineCadlag (Finpartition (univ : Finset (Fin n)))) :=
      (averagedLogHalfLineUniformity _).toTopologicalSpace
    letI : MeasurableSpace (HalfLineCadlag (Finpartition (univ : Finset (Fin n)))) :=
      @borel _ (averagedHalfLineTopology _)
    letI : BorelSpace (HalfLineCadlag (Finpartition (univ : Finset (Fin n)))) :=
      ⟨by change @borel _ (averagedHalfLineTopology _) =
            @borel _ (averagedLogHalfLineUniformity _).toTopologicalSpace
          rw [averagedLogHalfLineUniformity_topology]⟩
    ∃ (M : ℕ → ℕ → ℕ) (hM : ∀ N r, max n 2 ≤ M N r),
      Tendsto
        (fun N => inhomHalfLineGridProbLaw
          (fun r => (distinctMoranModel (M N r)
            ((le_max_right n 2).trans (hM N r))).ancestralChain (Fin n)
              (by simpa only [Fintype.card_fin] using (le_max_left n 2).trans (hM N r)))
          (moranTimeStep_pos N) x)
        atTop
        (𝓝 (timeChangedHalfLineProbLaw (partitionChain (Fin n)) (powerClock ν 2)
          (continuous_powerClock hν 2) (strictMono_powerClock hν 2) x)) :=
  ⟨moranSizeSchedule n ν, fun _ _ => le_max_left _ _, moranVarying_halfLineJ1_tendsto n hν x⟩

end MoranVaryingSizeLimit

end Rhone.Coalescent
