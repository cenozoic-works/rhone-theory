/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.TwoTypeAncestry.ConditionalParentAssignment

/-! # Relabeling finite two-type rosters -/

@[expose] public section

noncomputable section

namespace Rhone.MarkovChain

open MeasureTheory

def twoTypeRosterCount {N : ℕ} (roster : Fin N → Bool) : ℕ :=
  Fintype.card {p // roster p = true}

def rosterComplementEquiv {N : ℕ} (roster : Fin N → Bool) :
    {p // roster p = true} ≃ {p // ¬ roster p = false} :=
  Equiv.subtypeEquivRight (fun p => by cases roster p <;> simp)

theorem lowRosterCount {N : ℕ} (roster : Fin N → Bool) :
    Fintype.card {p // roster p = false} = N - twoTypeRosterCount roster := by
  have h := Fintype.card_congr (Equiv.sumCompl (fun p => roster p = false))
  rw [Fintype.card_sum, ← Fintype.card_congr (rosterComplementEquiv roster),
    Fintype.card_fin] at h
  unfold twoTypeRosterCount
  omega

def rosterEnumeration {N j : ℕ} (roster : Fin N → Bool) (hcount : twoTypeRosterCount roster = j) :
    Fin (N - j) ⊕ Fin j ≃ Fin N :=
  let lo := (finCongr ((lowRosterCount roster).trans (congrArg (N - ·) hcount)).symm).trans
    (Fintype.equivFin {p // roster p = false}).symm
  let hi := (finCongr hcount.symm).trans (Fintype.equivFin {p // roster p = true}).symm
  (Equiv.sumCongr lo (hi.trans (rosterComplementEquiv roster))).trans
    (Equiv.sumCompl (fun p => roster p = false))

theorem rosterEnumeration_type {N j : ℕ} (roster : Fin N → Bool)
    (hcount : twoTypeRosterCount roster = j) (p : Fin (N - j) ⊕ Fin j) :
    roster (rosterEnumeration roster hcount p) = Sum.elim (fun _ => false) (fun _ => true) p := by
  cases p with
  | inl p =>
    exact ((Fintype.equivFin {q // roster q = false}).symm
      (finCongr ((lowRosterCount roster).trans (congrArg (N - ·) hcount)).symm p)).2
  | inr p =>
    exact ((Fintype.equivFin {q // roster q = true}).symm (finCongr hcount.symm p)).2

private theorem measurable_rosterEquiv {l h N : ℕ} (e : Fin l ⊕ Fin h ≃ Fin N) :
    Measurable e := by
  intro s _
  exact measurableSet_sum_iff.mpr ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete⟩

theorem twoTypeRosterPosterior_singleton {N j : ℕ} (hj : 0 < j) (hjN : j < N)
    (roster : Fin N → Bool) (e : Fin (N - j) ⊕ Fin j ≃ Fin N)
    (he : ∀ p, roster (e p) = Sum.elim (fun _ => false) (fun _ => true) p)
    (a ρ ε : unitInterval) (b : Bool) (p : Fin N) :
    (twoTypeParentPosterior (Nat.sub_pos_of_lt hjN) hj a ρ ε b).map e {p} =
      if roster p then ENNReal.ofReal (twoTypeHighParentPosterior a ρ ε b) / j
      else ENNReal.ofReal (1 - twoTypeHighParentPosterior a ρ ε b) / (N - j) := by
  rw [Measure.map_apply (measurable_rosterEquiv e) (measurableSet_singleton p)]
  have hpre : e ⁻¹' {p} = {e.symm p} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Equiv.eq_symm_apply]
  rw [hpre]
  have hp := he (e.symm p)
  rw [e.apply_symm_apply] at hp
  cases hq : e.symm p with
  | inl q =>
    simpa [hq, hp] using twoTypeParentPosterior_singleton_low (Nat.sub_pos_of_lt hjN) hj a ρ ε b q
  | inr q =>
    simpa [hq, hp] using twoTypeParentPosterior_singleton_high (Nat.sub_pos_of_lt hjN) hj a ρ ε b q

theorem twoTypeRosterPosterior_relabel {N j : ℕ} (hj : 0 < j) (hjN : j < N)
    (r s : Fin N → Bool) (hr : twoTypeRosterCount r = j) (hs : twoTypeRosterCount s = j)
    (τ : Equiv.Perm (Fin N)) (hτ : ∀ p, s (τ p) = r p)
    (a ρ ε : unitInterval) (b : Bool) :
    ((twoTypeParentPosterior (Nat.sub_pos_of_lt hjN) hj a ρ ε b).map
        (rosterEnumeration r hr)).map τ =
      (twoTypeParentPosterior (Nat.sub_pos_of_lt hjN) hj a ρ ε b).map (rosterEnumeration s hs) := by
  apply Measure.ext_of_singleton
  intro p
  have hpre : τ ⁻¹' {p} = {τ.symm p} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Equiv.eq_symm_apply]
  have hp := hτ (τ.symm p)
  rw [τ.apply_symm_apply] at hp
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton p), hpre,
    twoTypeRosterPosterior_singleton hj hjN r _ (rosterEnumeration_type r hr),
    twoTypeRosterPosterior_singleton hj hjN s _ (rosterEnumeration_type s hs), hp]

theorem exists_rosterRelabel {N : ℕ} (r s : Fin N → Bool)
    (h : twoTypeRosterCount r = twoTypeRosterCount s) :
    ∃ τ : Equiv.Perm (Fin N), ∀ p, s (τ p) = r p := by
  let e := rosterEnumeration r h
  let f := rosterEnumeration s rfl
  refine ⟨e.symm.trans f, ?_⟩
  intro p
  change s (f (e.symm p)) = r p
  rw [rosterEnumeration_type s rfl]
  have hp := (rosterEnumeration_type r h (e.symm p)).symm
  change _ = r (e (e.symm p)) at hp
  simpa only [e.apply_symm_apply] using hp

def twoTypeRosterPosterior {N j : ℕ} (hj : 0 < j) (hjN : j < N)
    (r : Fin N → Bool) (hr : twoTypeRosterCount r = j) (a ρ ε : unitInterval) (b : Bool) :
    Measure (Fin N) :=
  (twoTypeParentPosterior (Nat.sub_pos_of_lt hjN) hj a ρ ε b).map (rosterEnumeration r hr)

private theorem rosterPosterior_isProbabilityMeasure {N j : ℕ} (hj : 0 < j) (hjN : j < N)
    (r : Fin N → Bool) (hr : twoTypeRosterCount r = j) (a ρ ε : unitInterval) {b : Bool}
    (hb : 0 < twoTypeChildLikelihood a ρ ε b) :
    IsProbabilityMeasure (twoTypeRosterPosterior hj hjN r hr a ρ ε b) := by
  have hne : twoTypeParentChildPair (Nat.sub_pos_of_lt hjN) hj a ρ ε (Prod.snd ⁻¹' {b}) ≠ 0 := by
    rw [twoTypeParentChildPair_type_prob]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hb)
  let _ := ProbabilityTheory.cond_isProbabilityMeasure hne
  unfold twoTypeRosterPosterior
  rw [← conditional_twoTypeParentChildPair_map_fst _ _ a ρ ε b hb]
  infer_instance

theorem twoTypeRosterAssignment_relabel {N j : ℕ} (hj : 0 < j) (hjN : j < N)
    (r s : Fin N → Bool) (hr : twoTypeRosterCount r = j) (hs : twoTypeRosterCount s = j)
    (c d : Fin N → Bool) (τ σ : Equiv.Perm (Fin N))
    (hτ : ∀ p, s (τ p) = r p) (hσ : ∀ i, d (σ i) = c i)
    (a ρ ε : unitInterval) (hpos : ∀ i, 0 < twoTypeChildLikelihood a ρ ε (d i)) :
    (Measure.pi (fun i => twoTypeRosterPosterior hj hjN r hr a ρ ε (c i))).map
        (fun p i => τ (p (σ.symm i))) =
      Measure.pi (fun i => twoTypeRosterPosterior hj hjN s hs a ρ ε (d i)) := by
  let μ i := twoTypeRosterPosterior hj hjN r hr a ρ ε (c i)
  let ν i := twoTypeRosterPosterior hj hjN s hs a ρ ε (d i)
  have hmaps : ∀ i, (μ i).map τ = ν (σ i) := by
    intro i
    change (twoTypeRosterPosterior hj hjN r hr a ρ ε (c i)).map τ =
      twoTypeRosterPosterior hj hjN s hs a ρ ε (d (σ i))
    rw [hσ]
    exact twoTypeRosterPosterior_relabel hj hjN r s hr hs τ hτ a ρ ε (c i)
  let _ (i : Fin N) : IsProbabilityMeasure (ν i) :=
    rosterPosterior_isProbabilityMeasure hj hjN s hs a ρ ε (hpos i)
  let _ (i : Fin N) : IsProbabilityMeasure ((μ i).map τ) := hmaps i ▸ inferInstanceAs
    (IsProbabilityMeasure (ν (σ i)))
  have hm : Measurable (fun p : Fin N → Fin N => fun i => τ (p i)) :=
    Measurable.of_eval fun i => Measurable.of_discrete.comp (measurable_pi_apply i)
  let F := MeasurableEquiv.piCongrLeft (fun _ => Fin N) σ
  have he : (fun p : Fin N → Fin N => fun i => τ (p (σ.symm i))) =
      F ∘ (fun p => fun i => τ (p i)) := by
    funext p i
    obtain ⟨k, rfl⟩ := σ.surjective i
    simp only [Function.comp_apply, Equiv.symm_apply_apply, F,
      MeasurableEquiv.piCongrLeft_apply_apply]
  rw [he, ← Measure.map_map F.measurable hm]
  rw [Measure.pi_map_pi (μ := μ) (f := fun _ => τ)
    (fun _ => Measurable.of_discrete.aemeasurable)]
  simp_rw [hmaps]
  exact Measure.pi_map_piCongrLeft σ ν

def twoTypeRosterParentChildPair {N j : ℕ} (hj : 0 < j) (hjN : j < N)
    (r : Fin N → Bool) (hr : twoTypeRosterCount r = j) (a ρ ε : unitInterval) :
    Measure (Fin N × Bool) :=
  (twoTypeParentChildPair (Nat.sub_pos_of_lt hjN) hj a ρ ε).map
    (fun p => (rosterEnumeration r hr p.1, p.2))

instance {N j : ℕ} (hj : 0 < j) (hjN : j < N) (r : Fin N → Bool)
    (hr : twoTypeRosterCount r = j) (a ρ ε : unitInterval) :
    IsProbabilityMeasure (twoTypeRosterParentChildPair hj hjN r hr a ρ ε) := by
  unfold twoTypeRosterParentChildPair
  infer_instance

theorem twoTypeRosterParentChildPair_type_prob {N j : ℕ} (hj : 0 < j) (hjN : j < N)
    (r : Fin N → Bool) (hr : twoTypeRosterCount r = j) (a ρ ε : unitInterval) (b : Bool) :
    twoTypeRosterParentChildPair hj hjN r hr a ρ ε (Prod.snd ⁻¹' {b}) =
      ENNReal.ofReal (twoTypeChildLikelihood a ρ ε b) := by
  have he := measurable_rosterEquiv (rosterEnumeration r hr)
  have hf : Measurable (fun p : (Fin (N - j) ⊕ Fin j) × Bool =>
      (rosterEnumeration r hr p.1, p.2)) := (he.comp measurable_fst).prodMk measurable_snd
  rw [twoTypeRosterParentChildPair, Measure.map_apply hf
    (measurable_snd (measurableSet_singleton b))]
  exact twoTypeParentChildPair_type_prob _ _ a ρ ε b

theorem conditional_twoTypeRosterParentChildPair {N j : ℕ} (hj : 0 < j) (hjN : j < N)
    (r : Fin N → Bool) (hr : twoTypeRosterCount r = j) (a ρ ε : unitInterval) (b : Bool)
    (hb : 0 < twoTypeChildLikelihood a ρ ε b) :
    (ProbabilityTheory.cond (twoTypeRosterParentChildPair hj hjN r hr a ρ ε)
        (Prod.snd ⁻¹' {b})).map Prod.fst =
      twoTypeRosterPosterior hj hjN r hr a ρ ε b := by
  let e := rosterEnumeration r hr
  have he : Measurable e := measurable_rosterEquiv e
  rw [twoTypeRosterPosterior, ← conditional_twoTypeParentChildPair_map_fst _ _ a ρ ε b hb]
  ext A hA
  rw [Measure.map_apply measurable_fst hA, Measure.map_apply he hA,
    Measure.map_apply measurable_fst (he hA)]
  rw [ProbabilityTheory.cond_apply (measurable_snd (measurableSet_singleton b)),
    ProbabilityTheory.cond_apply (measurable_snd (measurableSet_singleton b))]
  have hf : Measurable (fun p : (Fin (N - j) ⊕ Fin j) × Bool => (e p.1, p.2)) :=
    (he.comp measurable_fst).prodMk measurable_snd
  rw [twoTypeRosterParentChildPair, Measure.map_apply hf
    ((measurable_snd (measurableSet_singleton b)).inter (measurable_fst hA)),
    Measure.map_apply hf (measurable_snd (measurableSet_singleton b))]
  rfl

end Rhone.MarkovChain
