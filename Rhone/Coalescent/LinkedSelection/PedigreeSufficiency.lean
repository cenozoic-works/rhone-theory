/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.LinkedSelection.FixedBackground
public import Rhone.Coalescent.LinkedSelection.RosterCounts

/-! # Fitness information in selected counts and the whole labelled pedigree -/

@[expose] public section
namespace Rhone.MarkovChain.TwoTypeAugmented
open MeasureTheory ProbabilityTheory Finset Set TwoTypeCapture
open scoped ENNReal

variable {N : ℕ}

def supportedRosterStep (x y : Fin N → Bool) : Prop :=
  (0<twoTypeRosterCount x ∧ twoTypeRosterCount x<N) ∨ ∃ b : Bool, x=(fun _ => b) ∧ y=(fun _ => b)

private theorem physicalChildEvent_pos (hN : 0<N) (x y : Fin N → Bool) (w : ℝ) (hw : 0<w) (r : unitInterval)
    (h : supportedRosterStep x y) (i : Fin N) :
    physicalLinkedChild hN w hw r x (Prod.snd ⁻¹' {y i}) ≠ 0 := by
  rcases h with ⟨hj,hk⟩ | ⟨b,rfl,rfl⟩
  · have H := congrArg (fun μ : Measure Bool => μ {y i}) (recombiningChild_marginal r
      (physicalRosterPair hN w hw.le 1 0 x) (uniformParent N hN))
    simp only [Measure.map_apply measurable_snd (measurableSet_singleton _)] at H
    change recombiningChild r _ _ _ ≠ 0
    rw [H,physicalRosterPair,dite_eq_left ⟨hj,hk⟩,twoTypeRosterParentChildPair_type_prob]
    exact (ENNReal.ofReal_pos.mpr (inherited_roster_likelihood_pos x w hw _ hj hk)).ne'
  · rw [physicalLinkedChild_fixed]
    simp [← Measure.map_apply measurable_snd (measurableSet_singleton b),Measure.map_snd_prod]

private theorem supported_row_fitness_invariant (hN : 0<N) (x y : Fin N → Bool) (w v : ℝ)
    (hw : 0<w) (hv : 0<v) (r : unitInterval) (h : supportedRosterStep x y) (i : Fin N) :
    (cond (physicalLinkedChild hN w hw r x) (Prod.snd ⁻¹' {y i})).map Prod.fst =
      (cond (physicalLinkedChild hN v hv r x) (Prod.snd ⁻¹' {y i})).map Prod.fst := by
  rcases h with h | ⟨b,rfl,rfl⟩
  · have hprob (s : ℝ) (hs : 0<s) :
        IsProbabilityMeasure ((cond (physicalLinkedChild hN s hs r x) (Prod.snd ⁻¹' {y i})).map Prod.fst) := by
      let : IsProbabilityMeasure (physicalLinkedChild hN s hs r x) := recombiningChild_probability _ _ _
      let : IsProbabilityMeasure (cond (physicalLinkedChild hN s hs r x) (Prod.snd ⁻¹' {y i})) :=
        cond_isProbabilityMeasure (physicalChildEvent_pos hN x y s hs r (.inl h) i)
      exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
    let := hprob w hw
    let := hprob v hv
    apply Measure.ext_of_singleton
    intro j
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    change (Measure.real _ {j})=Measure.real _ {j}
    rw [physical_linked_posterior_singleton hN x w hw r _ _ h.1 h.2 (inherited_roster_likelihood_pos _ _ hw _ h.1 h.2),
      physical_linked_posterior_singleton hN x v hv r _ _ h.1 h.2 (inherited_roster_likelihood_pos _ _ hv _ h.1 h.2)]
  · rw [physicalLinkedChild_fixed,physicalLinkedChild_fixed]

theorem selectedWord_supported_parents (hN : 0<N) (x : ℕ → Fin N → Bool) (w : ℕ → ℝ)
    (hw : ∀ k,0<w k) (r : ℕ → unitInterval) (m : ℕ) (h : ∀ k<m, supportedRosterStep (x k) (x (k+1))) :
    (cond (selectedLinkedWord hN w hw r (x 0) m) (fullRosterEvent x m)).map (fun z t => (z t).1) =
      Measure.pi (fun t : Fin m => Measure.pi (rosterParentRow hN x w hw r t.val)) := by
  let μ (t : Fin m) (y : Fin N → Bool) (_ : Fin N) := physicalLinkedChild hN (w t) (hw t) (r t) y
  let inst : ∀ t y i, IsFiniteMeasure (μ t y i) := fun t y i => by
    let : IsProbabilityMeasure (μ t y i) := recombiningChild_probability _ _ _
    infer_instance
  have hp (t : Fin m) (i : Fin N) : μ t (precedingAdultArray (x 0) (fun j : Fin m => x (j.val+1)) t) i
      (Prod.snd ⁻¹' {x (t.val+1) i}) ≠ 0 := by
    rw [roster_input_preceding]
    exact physicalChildEvent_pos _ _ _ _ _ _ (h _ t.isLt) i
  have H := @conditional_layered_independentParents (Fin N) (Fin N) Bool _ _ _ _ _ _ _ _ m μ inst (x 0) (fun j => x (j.val+1)) hp
  refine H.trans ?_
  simp only [roster_input_preceding]
  congr 1

theorem selectedWord_supported_fitness_invariant (hN : 0<N) (x : ℕ → Fin N → Bool) (w v : ℕ → ℝ)
    (hw : ∀ k,0<w k) (hv : ∀ k,0<v k) (r : ℕ → unitInterval) (m : ℕ)
    (h : ∀ k<m, supportedRosterStep (x k) (x (k+1))) :
    (cond (selectedLinkedWord hN w hw r (x 0) m) (fullRosterEvent x m)).map (fun z t => (z t).1) =
      (cond (selectedLinkedWord hN v hv r (x 0) m) (fullRosterEvent x m)).map (fun z t => (z t).1) := by
  rw [selectedWord_supported_parents hN x w hw r m h,selectedWord_supported_parents hN x v hv r m h]
  congr 1
  funext t
  congr 1
  funext i
  exact supported_row_fitness_invariant _ _ _ _ _ _ _ _ (h _ t.isLt) i

theorem selectedWord_roster_mass (hN : 0<N) (x : ℕ → Fin N → Bool) (w : ℕ → ℝ) (hw : ∀ k,0<w k)
    (r : ℕ → unitInterval) (m : ℕ) :
    selectedLinkedWord hN w hw r (x 0) m (fullRosterEvent x m) =
      ∏ t : Fin m, ∏ i : Fin N, bernoulliMeasure true false (rosterChildParameter (w t) (hw t).le 1 0 (x t))
        {x (t.val+1) i} := by
  let μ (t : Fin m) (y : Fin N → Bool) := independentParentChildArrays
    (fun _ : Fin N => physicalLinkedChild hN (w t) (hw t) (r t) y)
  let inst : ∀ t y, IsFiniteMeasure (μ t y) := fun t y => by
    let : IsProbabilityMeasure (physicalLinkedChild hN (w t) (hw t) (r t) y) := recombiningChild_probability _ _ _
    unfold μ
    infer_instance
  let c (t : Fin m) := x (t.val+1)
  let ν (t : Fin m) := μ t (precedingAdultArray (x 0) c t)
  have hr := restrict_layeredPairWordLaw_eq_restrict_pi μ (x 0) c
  have H := congrArg (fun q : Measure (Fin m → (Fin N → Fin N) × (Fin N → Bool)) => q Set.univ) hr
  simp only [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at H
  refine H.trans ?_
  change (Measure.pi ν) {z | ∀ t, (z t).2=c t} = _
  rw [show {z | ∀ t, (z t).2=c t} = Set.univ.pi (fun t => Prod.snd ⁻¹' {c t}) by ext; simp]
  rw [Measure.pi_pi]
  apply prod_congr rfl
  intro t _
  change independentParentChildArrays (fun _ : Fin N => physicalLinkedChild hN (w t) (hw t) (r t)
    (precedingAdultArray (x 0) c t)) (Prod.snd ⁻¹' {c t}) = _
  dsimp only [c]
  rw [roster_input_preceding]
  let : IsProbabilityMeasure (physicalLinkedChild hN (w t) (hw t) (r t) (x t)) := recombiningChild_probability _ _ _
  rw [independentParentChildArrays_child_prob]
  apply prod_congr rfl
  intro i _
  have hh := congrArg (fun q : Measure Bool => q {x (t.val+1) i}) (physicalLinkedChild_selected hN (w t) (hw t) (r t) (x t))
  simpa only [Measure.map_apply measurable_snd (measurableSet_singleton _)] using hh

private theorem prod_roster_count_congr (x y : Fin N → Bool) (hxy : twoTypeRosterCount x=twoTypeRosterCount y)
    (f : Bool → ℝ≥0∞) : (∏ i, f (x i)) = ∏ i, f (y i) := by
  let ex := rosterEnumeration x rfl
  let ey := rosterEnumeration y hxy.symm
  refine Fintype.prod_equiv (ex.symm.trans ey) _ _ ?_
  intro i
  obtain ⟨j,rfl⟩ := ex.surjective i
  change f (x (ex j))=f (y (ey (ex.symm (ex j))))
  rw [ex.symm_apply_apply]
  exact congrArg f ((rosterEnumeration_type x rfl j).trans (rosterEnumeration_type y hxy.symm j).symm)

theorem selectedWord_roster_mass_count_congr (hN : 0<N) (x y : ℕ → Fin N → Bool) (w : ℕ → ℝ)
    (hw : ∀ k,0<w k) (r d : ℕ → unitInterval) (m : ℕ)
    (h : ∀ k≤m, twoTypeRosterCount (x k)=twoTypeRosterCount (y k)) :
    selectedLinkedWord hN w hw r (x 0) m (fullRosterEvent x m) =
      selectedLinkedWord hN w hw d (y 0) m (fullRosterEvent y m) := by
  rw [selectedWord_roster_mass,selectedWord_roster_mass]
  apply prod_congr rfl
  intro t _
  have hp : rosterChildParameter (w t) (hw t).le 1 0 (x t)=rosterChildParameter (w t) (hw t).le 1 0 (y t) := by
    apply Subtype.ext
    change highChildProb _ _ _ _ _=highChildProb _ _ _ _ _
    rw [h _ t.isLt.le]
  rw [hp]
  exact prod_roster_count_congr _ _ (h _ t.isLt) (fun b => bernoulliMeasure true false (rosterChildParameter (w t) (hw t).le 1 0 (y t)) {b})

theorem supportedRoster_positive (hN : 0<N) (x : ℕ → Fin N → Bool) (w : ℕ → ℝ)
    (hw : ∀ k,0<w k) (r : ℕ → unitInterval) (m : ℕ) (h : ∀ k<m, supportedRosterStep (x k) (x (k+1))) :
    selectedLinkedWord hN w hw r (x 0) m (fullRosterEvent x m) ≠ 0 := by
  rw [selectedWord_roster_mass]
  apply Finset.prod_ne_zero_iff.mpr
  intro t _
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [← physicalLinkedChild_selected hN (w t) (hw t) (r t),Measure.map_apply measurable_snd (measurableSet_singleton _)]
  exact physicalChildEvent_pos hN _ _ _ _ _ (h _ t.isLt) i

theorem selectedWord_givenRoster_eq (hN : 0<N) (x : ℕ → Fin N → Bool) (w v : ℕ → ℝ)
    (hw : ∀ k,0<w k) (hv : ∀ k,0<v k) (r : ℕ → unitInterval) (m : ℕ)
    (h : ∀ k<m, supportedRosterStep (x k) (x (k+1))) :
    cond (selectedLinkedWord hN w hw r (x 0) m) (fullRosterEvent x m) =
      cond (selectedLinkedWord hN v hv r (x 0) m) (fullRosterEvent x m) := by
  let F := fun (z : Fin m → (Fin N → Fin N) × (Fin N → Bool)) t => (z t).1
  let G := fun (p : Fin m → Fin N → Fin N) t => (p t,x (t.val+1))
  have rebuild (ν : Measure (Fin m → (Fin N → Fin N) × (Fin N → Bool))) :
      ((cond ν (fullRosterEvent x m)).map F).map G=cond ν (fullRosterEvent x m) := by
    rw [Measure.map_map (measurable_of_countable G) (measurable_of_countable F)]
    have hgf : G ∘ F =ᵐ[cond ν (fullRosterEvent x m)] id := by
      apply ae_cond_of_forall_mem MeasurableSet.of_discrete
      intro z hz
      exact funext fun t => Prod.ext rfl (hz t).symm
    exact (Measure.map_congr hgf).trans Measure.map_id
  rw [← rebuild (selectedLinkedWord hN w hw r (x 0) m),← rebuild (selectedLinkedWord hN v hv r (x 0) m)]
  exact congrArg (Measure.map G) (selectedWord_supported_fitness_invariant hN x w v hw hv r m h)

private theorem endpoint_roster_of_count (x : Fin N → Bool) (b : Bool)
    (h : twoTypeRosterCount x=twoTypeRosterCount (fun _ : Fin N => b)) : x=fun _ => b := by
  cases b with
  | false =>
    have hz : twoTypeRosterCount x=0 := by simpa [twoTypeRosterCount] using h
    funext i
    cases hi : x i with
    | false => rfl
    | true => exact ((Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩ : 0<twoTypeRosterCount x).ne' hz).elim
  | true =>
    have hz : Fintype.card {i // x i=false}=0 := by rw [lowRosterCount,h]; simp [twoTypeRosterCount]
    funext i
    cases hi : x i with
    | true => rfl
    | false => exact ((Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩ : 0<Fintype.card {i // x i=false}).ne' hz).elim

theorem supportedRosterStep_of_counts {x y u v : Fin N → Bool} (h : supportedRosterStep x y)
    (ha : twoTypeRosterCount u=twoTypeRosterCount x) (hb : twoTypeRosterCount v=twoTypeRosterCount y) :
    supportedRosterStep u v := by
  rcases h with h | ⟨b,rfl,rfl⟩
  · exact Or.inl (ha.symm ▸ h)
  · exact Or.inr ⟨b,endpoint_roster_of_count u b ha,endpoint_roster_of_count v b hb⟩

private theorem cond_smul_weight {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Set Ω)
    (p : ℝ≥0∞) (h0 : p ≠ 0) (ht : p ≠ ⊤) : cond (p • μ) A=cond μ A := by
  simp only [ProbabilityTheory.cond,Measure.smul_apply,smul_eq_mul,Measure.restrict_smul,smul_smul]
  congr 1
  rw [ENNReal.mul_inv]
  · rw [mul_right_comm,ENNReal.inv_mul_cancel h0 ht,one_mul]
  all_goals simp [h0,ht]

private theorem weighted_cond_fiber {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Set Ω) (h0 : μ A ≠ 0) : μ A • cond μ A=μ.restrict A := by
  rw [ProbabilityTheory.cond,smul_smul,ENNReal.mul_inv_cancel h0 (measure_ne_top _ _),one_smul]

private theorem uniform_fiber_cond_eq {Ω C : Type*} [MeasurableSpace Ω] [Countable C]
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (g : Ω → C) (S : Set C)
    (p q : ℝ≥0∞) (hp : p ≠ 0) (hq : q ≠ 0) (hp' : p ≠ ⊤) (hq' : q ≠ ⊤)
    (hf : ∀ c ∈ S, μ (g ⁻¹' {c}) = p ∧ ν (g ⁻¹' {c})=q ∧ cond μ (g ⁻¹' {c})=cond ν (g ⁻¹' {c})) :
    cond μ (g ⁻¹' S)=cond ν (g ⁻¹' S) := by
  let A := g ⁻¹' S
  have hu : A=⋃ c ∈ S, g ⁻¹' {c} := by ext ω; simp [A]
  have hr : (q • μ).restrict A=(p • ν).restrict A := by
    rw [hu,Measure.restrict_biUnion_congr (Set.to_countable S)]
    intro c hc
    obtain ⟨hm,hn,he⟩ := hf c hc
    rw [Measure.restrict_smul,Measure.restrict_smul,
      ← weighted_cond_fiber μ _ (hm ▸ hp),← weighted_cond_fiber ν _ (hn ▸ hq),hm,hn,he,smul_comm]
  have hmass := congrArg (fun v : Measure Ω => v Set.univ) hr
  simp only [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at hmass
  change cond μ A=cond ν A
  rw [← cond_smul_weight μ A q hq hq',← cond_smul_weight ν A p hp hp',ProbabilityTheory.cond,ProbabilityTheory.cond,hr,hmass]

theorem selectedWord_givenCounts_eq (hN : 0<N) (x : ℕ → Fin N → Bool) (w v : ℕ → ℝ)
    (hw : ∀ k,0<w k) (hv : ∀ k,0<v k) (r : ℕ → unitInterval) (m : ℕ)
    (h : ∀ k<m, supportedRosterStep (x k) (x (k+1))) :
    let S := {y : Fin m → Fin N → Bool | ∀ t, twoTypeRosterCount (y t)=twoTypeRosterCount (x (t.val+1))}
    cond (selectedLinkedWord hN w hw r (x 0) m) (wordRosters ⁻¹' S) =
      cond (selectedLinkedWord hN v hv r (x 0) m) (wordRosters ⁻¹' S) := by
  dsimp only
  let μ := selectedLinkedWord hN w hw r (x 0) m
  let ν := selectedLinkedWord hN v hv r (x 0) m
  let : IsProbabilityMeasure μ := selectedLinkedWord_probability _ _ _ _ _ _
  let : IsProbabilityMeasure ν := selectedLinkedWord_probability _ _ _ _ _ _
  apply uniform_fiber_cond_eq μ ν wordRosters _ (μ (fullRosterEvent x m)) (ν (fullRosterEvent x m))
    (supportedRoster_positive _ _ _ _ _ _ h) (supportedRoster_positive _ _ _ _ _ _ h)
    (measure_ne_top _ _) (measure_ne_top _ _)
  intro y hy
  let u := extendSelectedRoster (x 0) y
  have hc (k : ℕ) (hk : k ≤ m) : twoTypeRosterCount (u k)=twoTypeRosterCount (x k) := by
    cases k with
    | zero => rfl
    | succ n =>
      have hi := extendSelectedRoster_succ (x 0) y (⟨n,by omega⟩ : Fin m)
      exact (congrArg twoTypeRosterCount hi).trans (hy ⟨n,by omega⟩)
  have hu(k : ℕ) (hk : k<m) : supportedRosterStep (u k) (u (k+1)) :=
    supportedRosterStep_of_counts (h k hk) (hc k hk.le) (hc (k+1) hk)
  rw [roster_fiber (x 0) y]
  exact ⟨selectedWord_roster_mass_count_congr hN u x w hw r r m hc,
    selectedWord_roster_mass_count_congr hN u x v hv r r m hc,selectedWord_givenRoster_eq hN u w v hw hv r m hu⟩

theorem selectedWord_complete_likelihood_factors (hN : 0<N) (x : ℕ → Fin N → Bool)
    (w : ℕ → ℝ) (hw : ∀ k,0<w k) (r : ℕ → unitInterval) (m : ℕ)
    (h : ∀ k<m, supportedRosterStep (x k) (x (k+1)))
    (z : Fin m → (Fin N → Fin N) × (Fin N → Bool)) (hz : z ∈ fullRosterEvent x m) :
    selectedLinkedWord hN w hw r (x 0) m {z} =
      (∏ t : Fin m, ∏ i : Fin N, bernoulliMeasure true false (rosterChildParameter (w t) (hw t).le 1 0 (x t))
        {x (t.val+1) i}) *
      cond (selectedLinkedWord hN (fun _ => 1) (fun _ => zero_lt_one) r (x 0) m) (fullRosterEvent x m) {z} := by
  let μ := selectedLinkedWord hN w hw r (x 0) m
  let : IsProbabilityMeasure μ := selectedLinkedWord_probability _ _ _ _ _ _
  have H := cond_mul_eq_inter (MeasurableSet.of_discrete (s := fullRosterEvent x m)) {z} μ
  rw [Set.inter_singleton_of_mem hz] at H
  rw [← selectedWord_roster_mass hN x w hw r m,
    ← selectedWord_givenRoster_eq hN x w (fun _ => 1) hw (fun _ => zero_lt_one) r m h,mul_comm]
  exact H.symm

theorem selectedWord_likelihood_cross_product (hN : 0<N) (x : ℕ → Fin N → Bool) (w v : ℕ → ℝ)
    (hw : ∀ k,0<w k) (hv : ∀ k,0<v k) (r d : ℕ → unitInterval) (m : ℕ)
    (h : ∀ k<m, supportedRosterStep (x k) (x (k+1)))
    (z : Fin m → (Fin N → Fin N) × (Fin N → Bool)) (hz : z ∈ fullRosterEvent x m) :
    selectedLinkedWord hN w hw r (x 0) m {z} * selectedLinkedWord hN v hv d (x 0) m {z} =
      selectedLinkedWord hN w hw d (x 0) m {z} * selectedLinkedWord hN v hv r (x 0) m {z} := by
  rw [selectedWord_complete_likelihood_factors hN x w hw r m h z hz,
    selectedWord_complete_likelihood_factors hN x v hv d m h z hz,
    selectedWord_complete_likelihood_factors hN x w hw d m h z hz,
    selectedWord_complete_likelihood_factors hN x v hv r m h z hz]
  ac_rfl

end Rhone.MarkovChain.TwoTypeAugmented
