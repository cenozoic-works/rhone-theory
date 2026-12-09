/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.LinkedSelection.RosterPosterior

/-! # The actual finite pedigree through an entire selected roster word -/

@[expose] public section

namespace Rhone.MarkovChain.TwoTypeAugmented

open MeasureTheory ProbabilityTheory Finset TwoTypeCapture

theorem integral_roster_snoc {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} (μ : Fin (m+1) → Measure A) [∀ t, IsProbabilityMeasure (μ t)]
    (F : (Fin (m+1) → A) → ℝ) :
    (∫ z, F z ∂(Measure.pi μ)) = ∫ a, ∫ z, F (Fin.snoc z a)
      ∂(Measure.pi (fun k => μ k.castSucc)) ∂(μ (Fin.last m)) := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => A) (Fin.last m)
  have hm := (measurePreserving_piFinSuccAbove μ (Fin.last m)).symm e
  rw [← hm.map_eq,integral_map e.symm.measurable.aemeasurable (measurable_of_countable F).aestronglyMeasurable,
    integral_prod _ Integrable.of_finite]
  simp only [Fin.succAbove_last]
  congr 1
  funext a
  apply integral_congr_ae
  filter_upwards with z
  change F ((Fin.last m).insertNth a z) = F (Fin.snoc z a)
  rw [Fin.insertNth_last']

variable {N : ℕ}

def typedPair (x : Fin N → Bool) (a b : Fin N) : LinkedPairState :=
  if a=b then .inr (x a) else .inl (x a,x b)

def actualTrace (x : ℕ → Fin N → Bool) : (m : ℕ) → (Fin m → Fin N → Fin N) → Fin N → Fin N → LinkedPairState
  | 0, _, a, b => typedPair (x 0) a b
  | m+1, p, a, b => if a=b then .inr (x (m+1) a)
      else actualTrace x m (fun t => p t.castSucc) (p (Fin.last m) a) (p (Fin.last m) b)

variable (hN : 0 < N) (x : ℕ → Fin N → Bool) (w : ℕ → ℝ) (hw : ∀ k, 0 < w k) (r : ℕ → unitInterval)

noncomputable def rosterWordRead (H : LinkedPairState → ℝ) : ℕ → LinkedPairState → ℝ
  | 0 => H
  | m+1 => fun z => match z with
    | .inr b => H (.inr b)
    | .inl (b,c) => linkedPairExpectation hN (w m) (hw m) (twoTypeRosterCountIndex (x m))
        (r m) (rosterShare hN (x m)) b c
        (fun a d => rosterWordRead H m (.inl (a,d))) (fun a => rosterWordRead H m (.inr a))

theorem rosterWordRead_absorbed (H : LinkedPairState → ℝ) (m : ℕ) (b : Bool) :
    rosterWordRead hN x w hw r H m (.inr b) = H (.inr b) := by cases m <;> rfl

noncomputable def rosterParentRow (k : ℕ) (i : Fin N) : Measure (Fin N) :=
  (cond (physicalLinkedChild hN (w k) (hw k) (r k) (x k)) (Prod.snd ⁻¹' {x (k+1) i})).map Prod.fst

theorem rosterParentRow_prob (k : ℕ) (i : Fin N) (hj : 0 < twoTypeRosterCount (x k))
    (hk : twoTypeRosterCount (x k) < N) : IsProbabilityMeasure (rosterParentRow hN x w hw r k i) := by
  rw [rosterParentRow,physical_linked_posterior_eq_count hN _ _ _ _ _ hj hk]
  let j := twoTypeRosterCountIndex (x k)
  let e : ParentId j ≃ Fin N := rosterEnumeration (x k) (show twoTypeRosterCount (x k)=j.val from rfl)
  let ν := linkedNeutralParent hN (w k) (hw k) j (r k) (rosterShare hN (x k)) (x (k+1) i)
  let : IsProbabilityMeasure ν := linkedNeutralParent_probability _ _ _ _ _ _ _
  change IsProbabilityMeasure (ν.map e)
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable e).aemeasurable).mpr inferInstance

theorem roster_trace_integral_of_rows (H : LinkedPairState → ℝ) (m : ℕ)
    (hrows : ∀ k<m, ∀ i : Fin N, rosterParentRow hN x w hw r k i =
      (linkedNeutralParent hN (w k) (hw k) (twoTypeRosterCountIndex (x k)) (r k) (rosterShare hN (x k)) (x (k+1) i)).map
        (rosterEnumeration (x k) rfl))
    (a b : Fin N) :
    (∫ p, H (actualTrace x m p a b) ∂(Measure.pi (fun t : Fin m => Measure.pi (rosterParentRow hN x w hw r t)))) =
      rosterWordRead hN x w hw r H m (typedPair (x m) a b) := by
  induction m generalizing a b with
  | zero =>
    let (t : Fin 0) (i : Fin N) : IsProbabilityMeasure (rosterParentRow hN x w hw r t i) := Fin.elim0 t
    simp [actualTrace,rosterWordRead]
  | succ m ih =>
    let (t : Fin (m+1)) (i : Fin N) : IsProbabilityMeasure (rosterParentRow hN x w hw r t i) :=
      by
        rw [hrows t t.isLt i]
        let j := twoTypeRosterCountIndex (x t)
        let e : ParentId j ≃ Fin N := rosterEnumeration (x t) (show twoTypeRosterCount (x t)=j.val from rfl)
        let ν := linkedNeutralParent hN (w t) (hw t) j (r t) (rosterShare hN (x t)) (x (t.val+1) i)
        change IsProbabilityMeasure (ν.map e)
        exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable e).aemeasurable).2
          (linkedNeutralParent_probability _ _ _ _ _ _ _)
    by_cases hab : a=b
    · subst b
      simp [actualTrace,typedPair,rosterWordRead_absorbed]
    · rw [integral_roster_snoc]
      simp only [actualTrace,ite_eq_right hab,Fin.snoc_castSucc,Fin.snoc_last]
      have ih' (d : Fin N → Fin N) := ih (fun k h => hrows k (Nat.lt_succ_of_lt h)) (d a) (d b)
      simp_rw [show ∀ d : Fin N → Fin N,
        (∫ p, H (actualTrace x m p (d a) (d b)) ∂(Measure.pi (fun t : Fin m =>
          Measure.pi (rosterParentRow hN x w hw r t.castSucc.val)))) =
           rosterWordRead hN x w hw r H m (typedPair (x m) (d a) (d b)) from ih']
      let e : Fin 2 ↪ Fin N := ⟨![a,b],by
        intro i j h
        fin_cases i <;> fin_cases j <;> simp_all⟩
      let h := rosterWordRead hN x w hw r H m
      have step := retained_linked_pair_step_of_posterior hN (x m) (w m) (hw m) (r m) (x (m+1)) e
        (hrows m (Nat.lt_succ_self m)) (fun l q => h (.inl (l,q))) (fun l => h (.inr l))
      change (∫ d, h (typedPair (x m) (d a) (d b)) ∂(Measure.pi (rosterParentRow hN x w hw r m))) = _
      rw [show typedPair (x (m+1)) a b = .inl (x (m+1) a,x (m+1) b) by simp [typedPair,hab]]
      have he0 : e 0 = a := rfl
      have he1 : e 1 = b := rfl
      rw [he0,he1] at step
      change (∫ d, h (typedPair (x m) (d a) (d b)) ∂(Measure.pi (rosterParentRow hN x w hw r m))) =
        linkedPairExpectation hN (w m) (hw m) (twoTypeRosterCountIndex (x m)) (r m)
          (rosterShare hN (x m)) (x (m+1) a) (x (m+1) b)
          (fun l q => h (.inl (l,q))) (fun l => h (.inr l))
      rw [← step]
      apply integral_congr_ae
      filter_upwards with d
      by_cases hd : d a = d b <;> simp [typedPair,hd]

theorem roster_trace_integral (H : LinkedPairState → ℝ) (m : ℕ)
    (hj : ∀ k < m, 0 < twoTypeRosterCount (x k)) (hk : ∀ k < m, twoTypeRosterCount (x k) < N)
    (a b : Fin N) :
    (∫ p, H (actualTrace x m p a b) ∂(Measure.pi (fun t : Fin m => Measure.pi (rosterParentRow hN x w hw r t)))) =
      rosterWordRead hN x w hw r H m (typedPair (x m) a b) := by
  exact roster_trace_integral_of_rows hN x w hw r H m
    (fun k h i => physical_linked_posterior_eq_count hN (x k) (w k) (hw k) (r k) (x (k+1) i) (hj k h) (hk k h)) a b

theorem roster_input_preceding {m : ℕ} (t : Fin m) :
    precedingAdultArray (x 0) (fun k : Fin m => x (k.val+1)) t = x t.val := by
  unfold precedingAdultArray
  split
  · rename_i h
    rw [h]
  · rename_i h
    change x ((t.val-1)+1) = x t.val
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t.val)]

noncomputable def selectedLinkedWord (x₀ : Fin N → Bool) (m : ℕ) :
    Measure (Fin m → (Fin N → Fin N) × (Fin N → Bool)) :=
  layeredPairWordLaw (fun t y => independentParentChildArrays
    (fun _ : Fin N => physicalLinkedChild hN (w t.val) (hw t.val) (r t.val) y)) x₀

def fullRosterEvent (m : ℕ) : Set (Fin m → (Fin N → Fin N) × (Fin N → Bool)) :=
  {z | ∀ t, (z t).2 = x (t.val+1)}

theorem selectedWord_conditional_parents (m : ℕ)
    (hj : ∀ k < m, 0 < twoTypeRosterCount (x k)) (hk : ∀ k < m, twoTypeRosterCount (x k) < N) :
    (cond (selectedLinkedWord hN w hw r (x 0) m) (fullRosterEvent x m)).map (fun z t => (z t).1) =
      Measure.pi (fun t : Fin m => Measure.pi (rosterParentRow hN x w hw r t.val)) := by
  have ha (t : Fin m) (i : Fin N) :
      physicalRosterPair hN (w t) (hw t).le 1 0 (x t) (Prod.snd ⁻¹' {x (t.val+1) i}) ≠ 0 := by
    rw [physicalRosterPair,dite_eq_left ⟨hj t t.isLt,hk t t.isLt⟩,twoTypeRosterParentChildPair_type_prob]
    exact (ENNReal.ofReal_pos.mpr (inherited_roster_likelihood_pos (x t) (w t) (hw t) _ (hj _ t.isLt) (hk _ t.isLt))).ne'
  have hb (t : Fin m) (i : Fin N) : bernoulliMeasure true false
      (rosterChildParameter (w t) (hw t).le 1 0 (precedingAdultArray (x 0) (fun k : Fin m => x (k.val+1)) t)) {x (t.val+1) i} ≠ 0 := by
    rw [roster_input_preceding]
    have h := congrArg (fun μ : Measure Bool => μ {x (t.val+1) i})
      (physicalRosterPair_map_snd hN (w t) (hw t).le 1 0 (x t))
    simp only [Measure.map_apply measurable_snd (measurableSet_singleton _)] at h
    exact h ▸ ha t i
  have hc := conditional_selected_WF_linked_parents hN (fun t : Fin m => w t) (fun t => hw t)
    (fun t => r t) (x 0) (fun t => x (t.val+1)) hb
  refine hc.trans ?_
  simp only [roster_input_preceding]
  congr 1
  funext t
  congr 1
  funext i
  exact (recombiningChild_posterior _ _ _ _ (ha t i)).symm

theorem actual_selected_roster_genealogy (H : LinkedPairState → ℝ) (m : ℕ)
    (hj : ∀ k < m, 0 < twoTypeRosterCount (x k)) (hk : ∀ k < m, twoTypeRosterCount (x k) < N)
    (a b : Fin N) :
    (∫ z, H (actualTrace x m (fun t => (z t).1) a b)
      ∂(cond (selectedLinkedWord hN w hw r (x 0) m) (fullRosterEvent x m))) =
      rosterWordRead hN x w hw r H m (typedPair (x m) a b) := by
  have h := roster_trace_integral hN x w hw r H m hj hk a b
  rw [← selectedWord_conditional_parents hN x w hw r m hj hk] at h
  rw [integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable] at h
  exact h

theorem rosterWordRead_count_congr (y : ℕ → Fin N → Bool) (H : LinkedPairState → ℝ) (m : ℕ)
    (hc : ∀ k < m, twoTypeRosterCount (x k) = twoTypeRosterCount (y k)) :
    rosterWordRead hN x w hw r H m = rosterWordRead hN y w hw r H m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have he := ih (fun k hk => hc k (Nat.lt_succ_of_lt hk))
    have hj : twoTypeRosterCountIndex (x m) = twoTypeRosterCountIndex (y m) := Fin.ext (hc m (Nat.lt_succ_self m))
    have hd : rosterShare hN (x m) = rosterShare hN (y m) := by
      apply Subtype.ext
      change (twoTypeRosterCount (x m):ℝ)/N = (twoTypeRosterCount (y m):ℝ)/N
      rw [hc m (Nat.lt_succ_self m)]
    funext z
    rcases z with ⟨a,b⟩ | a
    · simp only [rosterWordRead,he,hj,hd]
    · rfl

end Rhone.MarkovChain.TwoTypeAugmented
