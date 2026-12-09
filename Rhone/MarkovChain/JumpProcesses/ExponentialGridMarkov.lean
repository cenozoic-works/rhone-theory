/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.ExponentialGridLaw
public import Rhone.MarkovChain.JumpProcesses.DiscretePastTransition

/-! # Conditional transitions on the independent exponential event clock -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Rhone.Probability
open scoped NNReal ENNReal

namespace Rhone.MarkovChain

private theorem gridIncrements_append (w : ℕ → ℝ) (s t : ℝ≥0) (ds : List ℝ≥0) :
    exponentialGridIncrements w s (ds ++ [t]) =
      exponentialGridIncrements w s ds ++
        [exponentialArrivalCount ((s + ds.sum) + t : ℝ≥0) w -
          exponentialArrivalCount (s + ds.sum : ℝ≥0) w] := by
  induction ds generalizing s with
  | nil => simp [exponentialGridIncrements]
  | cons d ds ih =>
    simp only [List.cons_append, exponentialGridIncrements, ih, List.sum_cons, add_assoc]

private theorem countEnd_of_pattern (w : ℕ → ℝ) {S : Type*} (g : List (GridTest S))
    (hmono : Monotone (fun s : ℝ≥0 ↦ exponentialArrivalCount s w))
    (s : ℝ≥0) (n : ℕ) (hn : exponentialArrivalCount s w = n)
    (h : exponentialGridIncrements w s (g.map Prod.fst) = g.map (fun p ↦ p.2.1)) :
    exponentialArrivalCount (s + (g.map Prod.fst).sum : ℝ≥0) w =
      n + (g.map (fun p ↦ p.2.1)).sum := by
  induction g generalizing s n with
  | nil => simpa using hn
  | cons p g ih =>
    simp only [List.map_cons, exponentialGridIncrements, List.cons.injEq] at h
    have hnext : exponentialArrivalCount (s + p.1 : ℝ≥0) w = n + p.2.1 := by
      have hm : exponentialArrivalCount s w ≤ exponentialArrivalCount (s + p.1 : ℝ≥0) w :=
        hmono (le_add_right le_rfl)
      omega
    simpa only [List.map_cons, List.sum_cons, ← add_assoc] using
      ih (s + p.1) (n + p.2.1) hnext h.2

theorem exponentialClock_increment_map_restrict {r : ℝ≥0} (hr : 0 < r)
    (g : List (ℝ≥0 × ℕ)) (t : ℝ≥0) :
    let ds := g.map Prod.fst
    let E : Set (ℕ → ℝ) := {w | exponentialGridIncrements w 0 ds = g.map Prod.snd}
    ((exponentialClock r).restrict E).map (fun w ↦
      exponentialArrivalCount (ds.sum + t : ℝ≥0) w - exponentialArrivalCount ds.sum w) =
      exponentialClock r E • poissonMeasure (r * t) := by
  dsimp only
  let ds := g.map Prod.fst
  let E : Set (ℕ → ℝ) := {w | exponentialGridIncrements w 0 ds = g.map Prod.snd}
  let N := fun w ↦ exponentialArrivalCount (ds.sum + t : ℝ≥0) w - exponentialArrivalCount ds.sum w
  have hN : Measurable N :=
    (Measurable.of_discrete (f := fun p : ℕ × ℕ ↦ p.1 - p.2)).comp
      ((measurable_exponentialArrivalCount _).prodMk (measurable_exponentialArrivalCount _))
  change ((exponentialClock r).restrict E).map N = exponentialClock r E • _
  apply Measure.ext_of_singleton
  intro k
  rw [Measure.map_apply hN (measurableSet_singleton _),
    Measure.restrict_apply (hN (measurableSet_singleton _)), Measure.smul_apply, smul_eq_mul]
  have he : N ⁻¹' {k} ∩ E =
      {w | exponentialGridIncrements w 0 ((g ++ [(t,k)]).map Prod.fst) =
        (g ++ [(t,k)]).map Prod.snd} := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      List.map_append, List.map_cons, List.map_nil, gridIncrements_append, zero_add]
    constructor
    · rintro ⟨h₁, h₂⟩
      change N w = k at h₁
      change exponentialGridIncrements w 0 ds = g.map Prod.snd at h₂
      change exponentialGridIncrements w 0 ds ++ [N w] = g.map Prod.snd ++ [k]
      rw [h₂, h₁]
    · intro h
      have hh := List.append_inj' h rfl
      exact ⟨(List.cons.inj hh.2).1, hh.1⟩
  rw [he, exponentialClock_gridIncrements hr]
  have h := exponentialClock_gridIncrements hr g
  change exponentialClock r E = _ at h
  rw [h, List.map_append, List.prod_append]
  simp

variable {S : Type*} [MeasurableSpace S]

noncomputable def clockedEval (t : ℝ≥0) (q : (ℕ → S) × (ℕ → ℝ)) : S :=
  q.1 (exponentialArrivalCount t q.2)

theorem measurable_clockedEval (t : ℝ≥0) : Measurable (clockedEval (S := S) t) := by
  have h : Measurable (fun p : (ℕ → S) × ℕ ↦ p.1 p.2) :=
    measurable_from_prod_countable_left measurable_pi_apply
  exact h.comp (measurable_fst.prodMk ((measurable_exponentialArrivalCount t).comp measurable_snd))

private theorem grid_past_measurable (g : List (GridTest S)) (n : ℕ)
    (hg : ∀ a ∈ g, MeasurableSet a.2.2) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) (n + (g.map (fun p ↦ p.2.1)).sum)]
      (indexGridEvent n g) := by
  induction g generalizing n with
  | nil => exact MeasurableSet.univ
  | cons a g ih =>
    have he : n + ((a :: g).map (fun p ↦ p.2.1)).sum =
        n + a.2.1 + (g.map (fun p ↦ p.2.1)).sum := by simp [Nat.add_assoc]
    rw [he]
    change MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S)
      (n + a.2.1 + (g.map (fun p ↦ p.2.1)).sum)]
      ((fun ω : ℕ → S ↦ ω (n + a.2.1)) ⁻¹' a.2.2 ∩ indexGridEvent (n + a.2.1) g)
    apply MeasurableSet.inter
    · exact ((DiscreteProcess.measurable_eval_piLE (S := S) (n + a.2.1)).mono
        (Filtration.piLE.mono (Nat.le_add_right _ _)) le_rfl) (hg a (List.mem_cons_self ..))
    · exact ih _ (fun a h ↦ hg a (List.mem_cons_of_mem _ h))

set_option maxHeartbeats 800000 in
private theorem clocked_grid_atom (P : DiscreteProcess S) (x : S) {r : ℝ≥0} (hr : 0 < r)
    (g : List (GridTest S)) (hg : ∀ a ∈ g, MeasurableSet a.2.2) (t : ℝ≥0)
    {A : Set S} (hA : MeasurableSet A) :
    let E : Set (ℕ → ℝ) :=
      {w | exponentialGridIncrements w 0 (g.map Prod.fst) = g.map (fun p ↦ p.2.1)}
    let B := timeGridEvent 0 g ∩ Prod.snd ⁻¹' E
    (∫⁻ q in B, A.indicator (1 : S → ℝ≥0∞) (clockedEval ((g.map Prod.fst).sum + t) q)
      ∂(P.pathLaw x).prod (exponentialClock r)) =
    ∫⁻ q in B, poissonizedKernel P.step (r * t) (clockedEval (g.map Prod.fst).sum q) A
      ∂(P.pathLaw x).prod (exponentialClock r) := by
  dsimp only
  let H := P.pathLaw x
  let E : Set (ℕ → ℝ) :=
    {w | exponentialGridIncrements w 0 (g.map Prod.fst) = g.map (fun p ↦ p.2.1)}
  let B := timeGridEvent 0 g ∩ Prod.snd ⁻¹' E
  let D := indexGridEvent 0 g
  let s := (g.map Prod.fst).sum
  let n := (g.map (fun p ↦ p.2.1)).sum
  let N := fun w ↦ exponentialArrivalCount (s + t : ℝ≥0) w - exponentialArrivalCount s w
  let W := exponentialClock (r : ℝ)
  let _ : IsProbabilityMeasure (expMeasure (r : ℝ)) :=
    isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  have hE : MeasurableSet E := measurableSet_gridIncrements_eq _ _ _
  have hD : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) n] D := by
    have hd := grid_past_measurable g 0 hg
    rwa [show 0 + (g.map (fun p ↦ p.2.1)).sum = n from Nat.zero_add _] at hd
  have hProd : (H.prod W).restrict B = (H.restrict D).prod (W.restrict E) := by
    rw [Measure.prod_restrict]
    apply Measure.restrict_congr_set
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (exponentialArrivalCount_ae_zero hr),
      Measure.quasiMeasurePreserving_snd.ae (ae_exponentialClock_nonneg (r : ℝ)),
      Measure.quasiMeasurePreserving_snd.ae (exponentialArrivalCount_ae_all_brackets hr)]
      with q hz hw hb
    change (_ ∧ q.2 ∈ E) = (q.1 ∈ D ∧ q.2 ∈ E)
    have hm := exponentialArrivalCount_monotone_of_brackets q.2 hw hb
    exact propext (and_congr_left (fun he ↦ timeGridEvent_iff_of_increments q.1 q.2 hm g 0 0 hz he))
  have hcount : ∀ᵐ w ∂W.restrict E,
      exponentialArrivalCount s w = n ∧ exponentialArrivalCount (s + t : ℝ≥0) w = n + N w := by
    filter_upwards [ae_restrict_mem hE, (exponentialArrivalCount_ae_zero hr).filter_mono
        (ae_mono Measure.restrict_le_self),
      (ae_exponentialClock_nonneg (r : ℝ)).filter_mono (ae_mono Measure.restrict_le_self),
      (exponentialArrivalCount_ae_all_brackets hr).filter_mono (ae_mono Measure.restrict_le_self)]
      with w hw hz hnn hb
    have hm := exponentialArrivalCount_monotone_of_brackets w hnn hb
    have he : exponentialArrivalCount s w = n := by
      simpa only [zero_add] using countEnd_of_pattern w g hm 0 0 hz hw
    refine ⟨he, ?_⟩
    have hle : exponentialArrivalCount s w ≤ exponentialArrivalCount (s+t : ℝ≥0) w :=
      hm (le_add_right le_rfl)
    change exponentialArrivalCount (s+t : ℝ≥0) w =
      n + (exponentialArrivalCount (s+t : ℝ≥0) w - exponentialArrivalCount s w)
    rw [← he, Nat.add_sub_of_le hle]
  have hN : Measurable N :=
    (Measurable.of_discrete (f := fun p : ℕ × ℕ ↦ p.1 - p.2)).comp
      ((measurable_exponentialArrivalCount _).prodMk (measurable_exponentialArrivalCount _))
  have hmap : (W.restrict E).map N = W E • poissonMeasure (r * t) := by
    simpa only [List.map_map, Function.comp_def] using
      exponentialClock_increment_map_restrict hr (g.map (fun p ↦ (p.1,p.2.1))) t
  change (∫⁻ q, A.indicator (1 : S → ℝ≥0∞) (clockedEval (s + t) q) ∂(H.prod W).restrict B) =
    ∫⁻ q, poissonizedKernel P.step (r * t) (clockedEval s q) A ∂(H.prod W).restrict B
  rw [hProd]
  have hm (F G : ((ℕ → S) × (ℕ → ℝ)) → ℝ≥0∞)
      (he : ∀ q, exponentialArrivalCount s q.2 = n →
        exponentialArrivalCount (s + t : ℝ≥0) q.2 = n + N q.2 → F q = G q) :
      (∫⁻ q, F q ∂(H.restrict D).prod (W.restrict E)) =
        ∫⁻ q, G q ∂(H.restrict D).prod (W.restrict E) := by
    apply lintegral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hcount] with q hq
    exact he q hq.1 hq.2
  have hleft := hm
    (fun q ↦ A.indicator (1 : S → ℝ≥0∞) (clockedEval (s+t) q))
    (fun q ↦ A.indicator (1 : S → ℝ≥0∞) (q.1 (n + N q.2))) (fun q _ h ↦ by
      simp only [clockedEval, h])
  have hright := hm
    (fun q ↦ poissonizedKernel P.step (r*t) (clockedEval s q) A)
    (fun q ↦ poissonizedKernel P.step (r*t) (q.1 n) A) (fun q h _ ↦ by
      simp only [clockedEval, h])
  rw [hleft, hright]
  have htest : Measurable (fun q : (ℕ → S) × ℕ ↦ A.indicator (1 : S → ℝ≥0∞) (q.1 (n + q.2))) :=
    measurable_from_prod_countable_left (fun k ↦
      (measurable_const.indicator hA).comp (measurable_pi_apply (n + k)))
  have htest' : Measurable (fun q : (ℕ → S) × (ℕ → ℝ) ↦
      poissonizedKernel P.step (r*t) (q.1 n) A) :=
    (Kernel.measurable_coe _ hA).comp ((measurable_pi_apply n).comp measurable_fst)
  let Φ := fun q : (ℕ → S) × ℕ ↦ A.indicator (1 : S → ℝ≥0∞) (q.1 (n + q.2))
  change (∫⁻ q, Φ (Prod.map id N q) ∂(H.restrict D).prod (W.restrict E)) = _
  rw [← lintegral_map htest (measurable_id.prodMap hN), ← Measure.map_prod_map _ _ measurable_id hN,
    Measure.map_id, hmap, lintegral_prod_symm _ htest.aemeasurable, lintegral_smul_measure,
    lintegral_prod _ htest'.aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ, smul_eq_mul]
  have hΦ (k : ℕ) : (∫⁻ ω in D, Φ (ω, k) ∂H) =
      ∫⁻ ω in D, (P.step ^ k) (ω n) A ∂H := by
    have hpre : MeasurableSet ((fun ω : ℕ → S ↦ ω (n + k)) ⁻¹' A) :=
      (measurable_pi_apply (n + k)) hA
    have he : (fun ω : ℕ → S ↦ Φ (ω, k)) =
        (((fun ω : ℕ → S ↦ ω (n + k)) ⁻¹' A).indicator (1 : (ℕ → S) → ℝ≥0∞)) := by
      funext ω
      by_cases h : ω (n+k) ∈ A <;> simp [Φ, Set.indicator, h]
    rw [he, lintegral_indicator_one hpre, Measure.restrict_apply hpre]
    exact P.lintegral_eval_add_past x n k hD hA
  change W E * (∫⁻ k, ∫⁻ ω in D, Φ (ω, k) ∂H ∂poissonMeasure (r*t)) = _
  simp_rw [hΦ]
  have hkernel : Measurable (fun q : ℕ × (ℕ → S) ↦ (P.step ^ q.1) (q.2 n) A) :=
    measurable_from_prod_countable_right (fun k ↦ (Kernel.measurable_coe (P.step ^ k) hA).comp
      (measurable_pi_apply n))
  rw [lintegral_lintegral_swap hkernel.aemeasurable]
  simp_rw [← poissonizedKernel_apply_set P.step (r*t) _ hA]
  rw [lintegral_mul_const' (W E) _ (measure_ne_top _ _), mul_comm]

private theorem clocked_grid_test (P : DiscreteProcess S) (x : S) {r : ℝ≥0} (hr : 0 < r)
    (g : List (GridTest S)) (hg : ∀ a ∈ g, MeasurableSet a.2.2) (t : ℝ≥0)
    {A : Set S} (hA : MeasurableSet A) :
    (∫⁻ q in timeGridEvent 0 g,
        A.indicator (1 : S → ℝ≥0∞) (clockedEval ((g.map Prod.fst).sum + t) q)
        ∂(P.pathLaw x).prod (exponentialClock r)) =
      ∫⁻ q in timeGridEvent 0 g,
        poissonizedKernel P.step (r * t) (clockedEval (g.map Prod.fst).sum q) A
        ∂(P.pathLaw x).prod (exponentialClock r) := by
  let B (ns : {l : List ℕ // l.length = g.length}) :
      Set ((ℕ → S) × (ℕ → ℝ)) :=
    timeGridEvent 0 g ∩ {q | exponentialGridIncrements q.2 0 (g.map Prod.fst) = ns.1}
  have hB (ns : {l : List ℕ // l.length = g.length}) : MeasurableSet (B ns) :=
    (measurableSet_timeGridEvent 0 g hg).inter
      (measurable_snd (measurableSet_gridIncrements_eq 0 _ ns.1))
  have hd : Pairwise (Function.onFun Disjoint B) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro q ha hb
    exact hab (Subtype.ext (ha.2.symm.trans hb.2))
  have hall : timeGridEvent 0 g = ⋃ ns, B ns := by
    ext q
    constructor
    · intro h
      refine Set.mem_iUnion.mpr ⟨⟨exponentialGridIncrements q.2 0 (g.map Prod.fst), ?_⟩, h, rfl⟩
      rw [gridIncrements_length, List.length_map]
    · intro h
      obtain ⟨ns, hn⟩ := Set.mem_iUnion.mp h
      exact hn.1
  rw [hall, lintegral_iUnion hB hd, lintegral_iUnion hB hd]
  apply tsum_congr
  intro ns
  obtain ⟨hdur, hcnt, hev⟩ := withGridCounts_spec g ns.1 ns.2 0
  have htests (p : GridTest S) (hp : p ∈ withGridCounts g ns.1) : MeasurableSet p.2.2 := by
    have hm (l : List (GridTest S)) (ns : List ℕ)
        (hl : ∀ a ∈ l, MeasurableSet a.2.2) (a : GridTest S) (ha : a ∈ withGridCounts l ns) :
        MeasurableSet a.2.2 := by
      induction l generalizing ns with
      | nil => simp [withGridCounts] at ha
      | cons b l ih =>
        cases ns with
        | nil => simp [withGridCounts] at ha
        | cons n ns =>
          simp only [withGridCounts, List.zipWith_cons_cons, List.mem_cons] at ha
          rcases ha with rfl | ha
          · exact hl b (List.mem_cons_self ..)
          · exact ih ns (fun c hc ↦ hl c (List.mem_cons_of_mem _ hc)) ha
    exact hm g ns.1 hg p hp
  have h := clocked_grid_atom P x hr (withGridCounts g ns.1) htests t hA
  dsimp only at h
  rw [hdur, hcnt, hev] at h
  exact h

noncomputable def exponentialClockPath (q : (ℕ → S) × (ℕ → ℝ)) : ℝ≥0 → S :=
  fun t ↦ clockedEval t q

theorem measurable_exponentialClockPath : Measurable (exponentialClockPath (S := S)) :=
  Measurable.of_eval measurable_clockedEval

noncomputable def DiscreteProcess.exponentialClockPathLaw (P : DiscreteProcess S) (x : S) (r : ℝ≥0) :
    Measure (ℝ≥0 → S) :=
  ((P.pathLaw x).prod (exponentialClock r)).map exponentialClockPath

omit [MeasurableSpace S] in
private theorem timeGridEvent_append (s : ℝ≥0) (g h : List (GridTest S)) :
    timeGridEvent s (g ++ h) =
      timeGridEvent s g ∩ timeGridEvent (s + (g.map Prod.fst).sum) h := by
  induction g generalizing s with
  | nil => simp [timeGridEvent]
  | cons p g ih =>
    simp only [List.cons_append, timeGridEvent, ih, List.map_cons, List.sum_cons, add_assoc, inter_assoc]

private theorem grid_represent_box (s : ℝ≥0) (I : Finset ℝ≥0) (A : ℝ≥0 → Set S)
    (hI : ∀ i ∈ I, i ≤ s) (hA : ∀ i ∈ I, MeasurableSet (A i)) :
    ∃ g : List (GridTest S), (g.map Prod.fst).sum = s ∧ (∀ p ∈ g, MeasurableSet p.2.2) ∧
      exponentialClockPath ⁻¹' ((I : Set ℝ≥0).pi A) = timeGridEvent 0 g := by
  classical
  induction I using Finset.induction_on_max generalizing s with
  | empty =>
    refine ⟨[(s, 0, Set.univ)], by simp, ?_, ?_⟩
    · simp
    · simp [timeGridEvent]
  | insert a I hlt ih =>
    have has := hI _ (Finset.mem_insert_self _ _)
    obtain ⟨g, hs, hg, he⟩ := ih a (fun i hi ↦ (hlt i hi).le)
      (fun i hi ↦ hA _ (Finset.mem_insert_of_mem hi))
    refine ⟨g ++ [(0,0,A a), (s-a,0,Set.univ)], ?_, ?_, ?_⟩
    · simp [hs, add_comm a, tsub_add_cancel_of_le has]
    · intro p hp
      rcases List.mem_append.mp hp with h | h
      · exact hg _ h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact hA _ (Finset.mem_insert_self _ _)
        · exact MeasurableSet.univ
    · rw [timeGridEvent_append, hs, zero_add, ← he]
      ext q
      simp [timeGridEvent, exponentialClockPath, clockedEval, Set.mem_pi, and_comm]

theorem DiscreteProcess.exponentialClockPathLaw_transition_box (P : DiscreteProcess S)
    (x : S) {r : ℝ≥0} (hr : 0 < r) (s t : ℝ≥0) (I : Finset ℝ≥0) (D : ℝ≥0 → Set S)
    (hI : ∀ i ∈ I, i ≤ s) (hD : ∀ i ∈ I, MeasurableSet (D i)) {A : Set S} (hA : MeasurableSet A) :
    let L := P.exponentialClockPathLaw x r
    let B := (I : Set ℝ≥0).pi D
    L ((fun ω : ℝ≥0 → S ↦ ω (s+t)) ⁻¹' A ∩ B) =
      ∫⁻ ω in B, poissonizedKernel P.step (r * t) (ω s) A ∂L := by
  obtain ⟨g, hgs, hg, he⟩ := grid_represent_box s I D hI hD
  have hB : MeasurableSet ((I : Set ℝ≥0).pi D) :=
    MeasurableSet.pi (I.countable_toSet) (by simpa using hD)
  have ht : MeasurableSet ((fun ω : ℝ≥0 → S ↦ ω (s + t)) ⁻¹' A) :=
    (measurable_pi_apply _) hA
  have hQ : Measurable (fun ω : ℝ≥0 → S ↦ poissonizedKernel P.step (r*t) (ω s) A) :=
    (Kernel.measurable_coe _ hA).comp (measurable_pi_apply s)
  dsimp only
  unfold DiscreteProcess.exponentialClockPathLaw
  rw [Measure.map_apply measurable_exponentialClockPath (ht.inter hB),
    setLIntegral_map hB hQ measurable_exponentialClockPath, Set.preimage_inter, he]
  have h := clocked_grid_test P x hr g hg t hA
  rw [hgs] at h
  have hh : MeasurableSet (clockedEval (S := S) (s+t) ⁻¹' A) := (measurable_clockedEval _) hA
  have hfun : (fun q ↦ A.indicator (1 : S → ℝ≥0∞) (clockedEval (s+t) q)) =
      (clockedEval (S := S) (s+t) ⁻¹' A).indicator (1 : ((ℕ → S) × (ℕ → ℝ)) → ℝ≥0∞) := by
    funext q
    by_cases hq : clockedEval (s+t) q ∈ A <;> simp [Set.indicator, hq]
  rw [hfun, lintegral_indicator_one hh, Measure.restrict_apply hh] at h
  exact h

end Rhone.MarkovChain
