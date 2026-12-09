module

public import Rhone.MarkovChain.Cannings
public import Rhone.Coalescent.MohleLimit
public import Rhone.MarkovChain.SamplingLaws.FiniteIIDCountCovariance
public import Rhone.MarkovChain.SamplingLaws.FiniteIIDTaggedSetExpectation
public import Rhone.MarkovChain.HouseOfCards.EffectiveSpectrum
public import Rhone.MarkovChain.JumpProcesses.WeightedUpdates

/-! # Global partial replacement -/

@[expose] public section
noncomputable section
namespace Rhone.MarkovChain.GlobalPartialReplacement

open Finset
variable {M B : ℕ}

def Retained (M B : ℕ) := {s : Finset (Fin M) // s ∈ (univ : Finset (Fin M)).powersetCard (M - B)}
abbrev Event (M B : ℕ) := Retained M B × (Fin B → Fin M)

instance : Fintype (Retained M B) := inferInstanceAs
  (Fintype {s : Finset (Fin M) // s ∈ (univ : Finset (Fin M)).powersetCard (M - B)})

def stays (e : Event M B) (i : Fin M) : ℕ := if i ∈ e.1.val then 1 else 0

def born (e : Event M B) (i : Fin M) : ℕ := ∑ j : Fin B, if e.2 j = i then 1 else 0

def offspring (e : Event M B) (i : Fin M) : ℕ := stays e i + born e i

theorem sum_offspring (hB : B ≤ M) (e : Event M B) : ∑ i, offspring e i = M := by
  have hretain : ∑ i, stays e i = M - B := by
    unfold stays
    rw [← sum_filter]
    simpa using (mem_powersetCard.mp e.1.property).2
  have hborn : ∑ i, born e i = B := by
    unfold born
    rw [sum_comm]
    simp
  rw [show (∑ i, offspring e i) = ∑ i, (stays e i + born e i) from rfl,
    sum_add_distrib, hretain, hborn, Nat.sub_add_cancel hB]

def reassignRetained (σ : Equiv.Perm (Fin M)) : Retained M B ≃ Retained M B where
  toFun s := ⟨s.val.map σ.toEmbedding, mem_powersetCard.mpr
    ⟨subset_univ _, by rw [card_map]; exact (mem_powersetCard.mp s.property).2⟩⟩
  invFun s := ⟨s.val.map σ.symm.toEmbedding, mem_powersetCard.mpr
    ⟨subset_univ _, by rw [card_map]; exact (mem_powersetCard.mp s.property).2⟩⟩
  left_inv s := by apply Subtype.ext; ext i; simp
  right_inv s := by apply Subtype.ext; ext i; simp

def reassignBirths (σ : Equiv.Perm (Fin M)) : (Fin B → Fin M) ≃ (Fin B → Fin M) where
  toFun g := σ ∘ g
  invFun g := σ.symm ∘ g
  left_inv g := by funext i; simp
  right_inv g := by funext i; simp

def reassign (σ : Equiv.Perm (Fin M)) : Event M B ≃ Event M B :=
  (reassignRetained σ).prodCongr (reassignBirths σ)

theorem offspring_reassign (σ : Equiv.Perm (Fin M)) (e : Event M B) (i : Fin M) :
    offspring (reassign σ e) i = offspring e (σ.symm i) := by
  have hm : i ∈ e.1.val.map σ.toEmbedding ↔ σ.symm i ∈ e.1.val := by
    rw [mem_map]
    constructor
    · rintro ⟨j, hj, he⟩
      exact (σ.eq_symm_apply.mpr he) ▸ hj
    · intro hi
      exact ⟨σ.symm i, hi, σ.apply_symm_apply i⟩
  unfold offspring stays born
  change (if i ∈ e.1.val.map σ.toEmbedding then 1 else 0) +
      (∑ j, if σ (e.2 j) = i then 1 else 0) = _
  simp only [hm, ← σ.eq_symm_apply]

theorem event_card_pos (hM : 0 < M) : 0 < Fintype.card (Event M B) := by
  apply Fintype.card_pos_iff.mpr
  have h : ((univ : Finset (Fin M)).powersetCard (M - B)).Nonempty := by
    rw [← card_pos, card_powersetCard, card_univ, Fintype.card_fin]
    exact Nat.choose_pos (Nat.sub_le _ _)
  obtain ⟨s, hs⟩ := h
  exact ⟨⟨⟨s,hs⟩, fun _ => ⟨0,hM⟩⟩⟩

def model (hM : 0 < M) (hB : B ≤ M) : CanningsModel M (Event M B) where
  w _ := (Fintype.card (Event M B) : ℝ)⁻¹
  ν := offspring
  w_nonneg _ := by positivity
  sum_w := by
    have h : (Fintype.card (Event M B) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (event_card_pos (B := B) hM).ne'
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ h]
  sum_ν := sum_offspring hB
  exchangeable σ f := by
    apply Fintype.sum_equiv (reassign σ.symm)
    intro e
    congr 1
    apply congrArg f
    funext i
    exact (offspring_reassign σ.symm e i).symm

def parentMass (M : ℕ) (_ : Fin M) : ℝ := (M : ℝ)⁻¹

theorem parentMass_sum (hM : 0 < M) : ∑ i, parentMass M i = 1 := by
  have hn : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  simp [parentMass, nsmul_eq_mul, hn]

private theorem birthMean (hM : 0 < M) (p : Fin M) :
    iidExpect (parentMass M) (drawCount (I := Fin B) p) = (B : ℝ) / M := by
  rw [iidExpect_drawCount _ (parentMass_sum hM)]
  simp [parentMass, div_eq_mul_inv]

private theorem birthPair (hM : 0 < M) (p : Fin M) (i j : Fin B) (hij : i ≠ j) :
    iidExpect (parentMass M) (fun y =>
      (if y i = p then (1 : ℝ) else 0) * (if y j = p then 1 else 0)) = ((M : ℝ)⁻¹)^2 := by
  simpa [Finset.prod_insert, hij, parentMass, iidExpect_const _ (parentMass_sum hM)] using
    (iidExpect_indicator_eq_taggedSetUpdate (parentMass M) (parentMass_sum hM)
      ({i,j} : Finset (Fin B)) p (fun _ => 1))

private theorem birthFactorial (hM : 0 < M) (p : Fin M) :
    iidExpect (parentMass M) (fun y => drawCount (I := Fin B) p y * (drawCount p y - 1)) =
      (B : ℝ) * (B - 1) / (M : ℝ)^2 := by
  let a (y : Fin B → Fin M) (i : Fin B) : ℝ := if y i = p then 1 else 0
  have h (y : Fin B → Fin M) :
      drawCount p y * (drawCount p y - 1) =
        ∑ i : Fin B, ∑ j ∈ univ.erase i, a y i * a y j := by
    change (∑ i, a y i) * ((∑ i, a y i) - 1) = _
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [← sum_erase_add _ _ (mem_univ i), ← Finset.mul_sum]
    by_cases hi : y i = p <;> simp [a, hi]
  simp_rw [h, iidExpect_sum]
  have he (i : Fin B) : ∑ j ∈ univ.erase i, iidExpect (parentMass M)
      (fun y => a y i * a y j) = (B - 1 : ℕ) * ((M : ℝ)⁻¹)^2 := by
    rw [sum_congr rfl (fun j hj => birthPair hM p i j (ne_of_mem_erase hj).symm),
      sum_const, nsmul_eq_mul]
    simp
  simp_rw [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos B with rfl | hb
  · simp
  rw [Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one, inv_pow, div_eq_mul_inv]
  ring

private theorem meanOrderedSiblingPairs (hM : 0 < M) (hB : B ≤ M)
    (s : Retained M B) :
    iidExpect (parentMass M) (fun y =>
      ∑ p : Fin M, ((offspring (s,y) p).descFactorial 2 : ℝ)) =
      (B : ℝ) * (2 * M - B - 1) / M := by
  have hic (p : Fin M) (y : Fin B → Fin M) :
      (born (s,y) p : ℝ) = drawCount p y := by
    simp [born, drawCount]
  have hcast (p : Fin M) (y : Fin B → Fin M) :
      ((offspring (s,y) p).descFactorial 2 : ℝ) =
        2 * (if p ∈ s.val then 1 else 0) * drawCount p y +
          drawCount p y * (drawCount p y - 1) := by
    rw [Nat.cast_descFactorial_two, offspring, Nat.cast_add, hic]
    by_cases hp : p ∈ s.val
    · simp [stays, hp]
      ring
    · simp [stays, hp]
  have hret : (∑ p : Fin M, if p ∈ s.val then (1 : ℝ) else 0) = ((M - B : ℕ) : ℝ) := by
    rw [← sum_filter]
    simpa using congrArg (Nat.cast : ℕ → ℝ) (mem_powersetCard.mp s.property).2
  simp_rw [hcast, iidExpect_sum, iidExpect_add, iidExpect_const_mul, birthMean hM, birthFactorial hM]
  rw [sum_add_distrib]
  simp_rw [mul_assoc]
  rw [← mul_sum, ← sum_mul, hret, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_sub hB]
  have hn : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp
  ring

theorem pair_clock (hM : 2 ≤ M) (hB : B ≤ M) :
    (model (by omega : 0 < M) hB).pairCoalProb = EffectiveSpectrum.prC M B := by
  let hpos : 0 < M := by omega
  let v (s : Retained M B) (y : Fin B → Fin M) : ℝ :=
    ∑ p, ((offspring (s,y) p).descFactorial 2 : ℝ)
  have hw (s : Retained M B) (y : Fin B → Fin M) :
      (model hpos hB).w (s,y) =
        (Fintype.card (Retained M B) : ℝ)⁻¹ * ∏ i, parentMass M (y i) := by
    simp [model, Fintype.card_prod, parentMass, mul_comm]
  have hR : 0 < Fintype.card (Retained M B) := by
    have h := event_card_pos (B := B) hpos
    rw [Fintype.card_prod] at h
    exact Nat.pos_of_ne_zero fun hz => by simp [hz] at h
  have hu : (Fintype.card (Retained M B) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have he : (∑ e, (model hpos hB).w e * v e.1 e.2) =
      (B : ℝ) * (2 * M - B - 1) / M := by
    rw [Fintype.sum_prod_type]
    simp only [hw, mul_assoc, ← mul_sum]
    change (Fintype.card (Retained M B) : ℝ)⁻¹ *
      (∑ s, iidExpect (parentMass M) (v s)) = _
    simp_rw [show ∀ s, iidExpect (parentMass M) (v s) = (B : ℝ) * (2 * M - B - 1) / M
      from meanOrderedSiblingPairs hpos hB]
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]
  unfold CanningsModel.pairCoalProb EffectiveSpectrum.prC
  change (∑ e, (model hpos hB).w e * v e.1 e.2) / _ = _
  rw [he]
  have hn : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hm : (M : ℝ) - 1 ≠ 0 := by
    have hh : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  field_simp

def vacant (s : Retained M B) : Finset (Fin M) := univ \ s.val

theorem vacant_card (hB : B ≤ M) (s : Retained M B) : (vacant s).card = B := by
  rw [vacant, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    (mem_powersetCard.mp s.property).2]
  omega

def vacancies (hB : B ≤ M) (s : Retained M B) : (vacant s) ≃ Fin B :=
  Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (vacant_card hB s))

def parent (hB : B ≤ M) (e : Event M B) (slot : Fin M) : Fin M :=
  if h : slot ∈ e.1.val then slot else
    e.2 (vacancies hB e.1 ⟨slot, by simp [vacant, h]⟩)

def rosterUpdate (hB : B ≤ M) (x : Fin M → Bool) (e : Event M B) (slot : Fin M) : Bool :=
  x (parent hB e slot)

def rosterChain (hM : 0 < M) (hB : B ≤ M) : FinChain (Fin M → Bool) :=
  FinChain.ofWeightedUpdate (model hM hB).w (model hM hB).w_nonneg (model hM hB).sum_w (rosterUpdate hB)

def demeCount {D : Type*} [DecidableEq D] (deme : Fin M → D) (x : Fin M → Bool) (d : D) : ℕ :=
  (univ.filter (fun i => deme i = d ∧ x i = true)).card

def pooledCount (x : Fin M → Bool) : Fin (M + 1) :=
  ⟨(univ.filter (fun i => x i = true)).card, Nat.lt_succ_of_le (by
    simpa using card_filter_le (univ : Finset (Fin M)) (fun i => x i = true))⟩

theorem pooledCount_eq_indicator {D : Type*} [Fintype D] [DecidableEq D]
    (deme : Fin M → D) (x : Fin M → Bool) :
    (pooledCount x).val = ∑ d, demeCount deme x d := by
  unfold pooledCount demeCount
  have h := sum_fiberwise (univ.filter fun i : Fin M => x i = true)
    deme (fun _ => (1 : ℕ))
  simpa [Finset.filter_filter, and_comm] using h.symm

theorem sum_parent_apply {R : Type*} [AddCommMonoid R]
    (hB : B ≤ M) (e : Event M B) (f : Fin M → R) :
    ∑ slot, f (parent hB e slot) = ∑ i ∈ e.1.val, f i + ∑ j, f (e.2 j) := by
  classical
  have h := sum_filter_add_sum_filter_not (s := (univ : Finset (Fin M)))
    (p := fun slot => slot ∈ e.1.val) (f := fun slot => f (parent hB e slot))
  rw [← h]
  congr 1
  · rw [show (univ.filter fun slot => slot ∈ e.1.val) = e.1.val by ext i; simp]
    exact sum_congr rfl fun i hi => by simp [parent, hi]
  · rw [show (univ.filter fun slot => slot ∉ e.1.val) = vacant e.1 by ext i; simp [vacant]]
    rw [← sum_coe_sort]
    exact Fintype.sum_equiv (vacancies hB e.1) _ _ fun i => by
      have hi : i.val ∉ e.1.val := (mem_sdiff.mp i.property).2
      simp [parent, hi]

end Rhone.MarkovChain.GlobalPartialReplacement
