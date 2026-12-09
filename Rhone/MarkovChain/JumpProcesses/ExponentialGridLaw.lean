/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.ExponentialArrivalCount

/-! # Path observations on deterministic grids with an exponential event clock -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open Rhone.Probability
open scoped NNReal ENNReal

namespace Rhone.MarkovChain

variable {S : Type*}

abbrev GridTest (S : Type*) := ℝ≥0 × ℕ × Set S

def indexGridEvent (n : ℕ) : List (GridTest S) → Set (ℕ → S)
  | [] => Set.univ
  | p :: rest =>
    (fun ω ↦ ω (n + p.2.1)) ⁻¹' p.2.2 ∩ indexGridEvent (n + p.2.1) rest

def timeGridEvent (t : ℝ≥0) : List (GridTest S) → Set ((ℕ → S) × (ℕ → ℝ))
  | [] => Set.univ
  | p :: rest =>
    (fun q ↦ q.1 (exponentialArrivalCount (t + p.1 : ℝ≥0) q.2)) ⁻¹' p.2.2 ∩
      timeGridEvent (t + p.1) rest

theorem timeGridEvent_iff_of_increments (ω : ℕ → S) (w : ℕ → ℝ)
    (hmono : Monotone (fun t : ℝ≥0 ↦ exponentialArrivalCount t w))
    (g : List (GridTest S)) (t : ℝ≥0) (n : ℕ) (hn : exponentialArrivalCount t w = n)
    (h : exponentialGridIncrements w t (g.map Prod.fst) = g.map (fun p ↦ p.2.1)) :
    (ω, w) ∈ timeGridEvent t g ↔ ω ∈ indexGridEvent n g := by
  induction g generalizing t n with
  | nil => simp [timeGridEvent, indexGridEvent]
  | cons p rest ih =>
    have he : (exponentialArrivalCount (t + p.1 : ℝ≥0) w - exponentialArrivalCount t w = p.2.1) ∧
        (exponentialGridIncrements w (t + p.1) (rest.map Prod.fst) =
          rest.map (fun p ↦ p.2.1)) := by
      simpa only [List.map_cons, exponentialGridIncrements, List.cons.injEq] using h
    have hnext : exponentialArrivalCount (t + p.1 : ℝ≥0) w = n + p.2.1 := by
      have hcount : exponentialArrivalCount (t + p.1 : ℝ≥0) w - n = p.2.1 := by
        simpa only [hn] using he.1
      have hle : n ≤ exponentialArrivalCount (t + p.1 : ℝ≥0) w := hn ▸ hmono (le_add_right le_rfl)
      omega
    simp only [timeGridEvent, indexGridEvent, Set.mem_inter_iff, Set.mem_preimage]
    rw [hnext, ih (t + p.1) (n + p.2.1) hnext he.2]

theorem exponentialTimeGrid_joint [MeasurableSpace S] (H : Measure (ℕ → S))
    [IsProbabilityMeasure H] {r : ℝ≥0} (hr : 0 < r) (g : List (GridTest S)) :
    (H.prod (exponentialClock r)) {q | q ∈ timeGridEvent 0 g ∧
      exponentialGridIncrements q.2 0 (g.map Prod.fst) = g.map (fun p ↦ p.2.1)} =
      H (indexGridEvent 0 g) *
        (g.map (fun p ↦ poissonMeasure (r * p.1) {p.2.1})).prod := by
  let _ : IsProbabilityMeasure (expMeasure (r : ℝ)) :=
    isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  let E : Set (ℕ → ℝ) :=
    {w | exponentialGridIncrements w 0 (g.map Prod.fst) = g.map (fun p ↦ p.2.1)}
  have he : {q | q ∈ timeGridEvent 0 g ∧
      exponentialGridIncrements q.2 0 (g.map Prod.fst) = g.map (fun p ↦ p.2.1)}
      =ᵐ[H.prod (exponentialClock r)] indexGridEvent 0 g ×ˢ E := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (exponentialArrivalCount_ae_zero hr),
      Measure.quasiMeasurePreserving_snd.ae (ae_exponentialClock_nonneg (r : ℝ)),
      Measure.quasiMeasurePreserving_snd.ae (exponentialArrivalCount_ae_all_brackets hr)]
      with q hzero hnonneg hbrackets
    obtain ⟨ω, w⟩ := q
    change ( (ω, w) ∈ timeGridEvent 0 g ∧ w ∈ E) = (ω ∈ indexGridEvent 0 g ∧ w ∈ E)
    have hm := exponentialArrivalCount_monotone_of_brackets w hnonneg hbrackets
    exact propext ⟨fun ⟨h, he⟩ ↦ ⟨(timeGridEvent_iff_of_increments ω w hm g 0 0 hzero he).mp h, he⟩,
      fun ⟨h, he⟩ ↦ ⟨(timeGridEvent_iff_of_increments ω w hm g 0 0 hzero he).mpr h, he⟩⟩
  rw [measure_congr he, Measure.prod_prod]
  have hgrid := exponentialClock_gridIncrements hr (g.map (fun p ↦ (p.1, p.2.1)))
  simpa only [List.map_map, Function.comp_def, E] using congrArg (H (indexGridEvent 0 g) * ·) hgrid

theorem measurableSet_timeGridEvent [MeasurableSpace S] (t : ℝ≥0) (g : List (GridTest S))
    (hg : ∀ p ∈ g, MeasurableSet p.2.2) : MeasurableSet (timeGridEvent t g) := by
  induction g generalizing t with
  | nil => exact MeasurableSet.univ
  | cons p g ih =>
    have hev : Measurable (fun q : (ℕ → S) × ℕ ↦ q.1 q.2) :=
      measurable_from_prod_countable_left measurable_pi_apply
    have hm := hev.comp (measurable_fst.prodMk
      ((measurable_exponentialArrivalCount ((t + p.1 : ℝ≥0) : ℝ)).comp measurable_snd))
    exact (hm (hg p (List.mem_cons_self ..))).inter
      (ih _ (fun b hb ↦ hg b (List.mem_cons_of_mem _ hb)))

theorem gridIncrements_length (w : ℕ → ℝ) (t : ℝ≥0) (ds : List ℝ≥0) :
    (exponentialGridIncrements w t ds).length = ds.length := by
  induction ds generalizing t with
  | nil => rfl
  | cons d ds ih => simp [exponentialGridIncrements, ih]

theorem measurableSet_gridIncrements_eq (t : ℝ≥0) (ds : List ℝ≥0) (ns : List ℕ) :
    MeasurableSet {w | exponentialGridIncrements w t ds = ns} := by
  induction ds generalizing t ns with
  | nil =>
    cases ns with
    | nil =>
      rw [show {w | exponentialGridIncrements w t [] = []} = Set.univ by
        ext w; simp [exponentialGridIncrements]]
      exact MeasurableSet.univ
    | cons n ns =>
      rw [show {w | exponentialGridIncrements w t [] = n :: ns} = ∅ by
        ext w; simp [exponentialGridIncrements]]
      exact MeasurableSet.empty
  | cons d ds ih =>
    cases ns with
    | nil =>
      rw [show {w | exponentialGridIncrements w t (d :: ds) = []} = ∅ by
        ext w; simp [exponentialGridIncrements]]
      exact MeasurableSet.empty
    | cons n ns =>
      have hmeas : Measurable (fun w ↦ exponentialArrivalCount (t + d : ℝ≥0) w -
          exponentialArrivalCount t w) :=
        (Measurable.of_discrete (f := fun p : ℕ × ℕ ↦ p.1 - p.2)).comp
          ((measurable_exponentialArrivalCount _).prodMk (measurable_exponentialArrivalCount _))
      have he : {w | exponentialGridIncrements w t (d :: ds) = n :: ns} =
          (fun w ↦ exponentialArrivalCount (t + d : ℝ≥0) w - exponentialArrivalCount t w) ⁻¹' {n} ∩
            {w | exponentialGridIncrements w (t + d) ds = ns} := by
        ext w
        simp [exponentialGridIncrements]
      rw [he]
      exact (hmeas (measurableSet_singleton _)).inter (ih _ _)

def withGridCounts (g : List (GridTest S)) (ns : List ℕ) : List (GridTest S) :=
  g.zipWith (fun p n ↦ (p.1, n, p.2.2)) ns

theorem withGridCounts_spec (g : List (GridTest S)) (ns : List ℕ)
    (hlen : ns.length = g.length) (t : ℝ≥0) :
    (withGridCounts g ns).map Prod.fst = g.map Prod.fst ∧
      (withGridCounts g ns).map (fun p ↦ p.2.1) = ns ∧
      timeGridEvent t (withGridCounts g ns) = timeGridEvent t g := by
  induction g generalizing ns t with
  | nil =>
    cases ns with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons n ns => simp at hlen
  | cons p g ih =>
    cases ns with
    | nil => simp at hlen
    | cons n ns =>
      have hlen' : ns.length = g.length := Nat.succ.inj hlen
      obtain ⟨hdur, hcnt, hev⟩ := ih ns hlen' (t + p.1)
      simp only [withGridCounts, List.zipWith_cons_cons] at hdur hcnt hev ⊢
      simp only [List.map_cons, timeGridEvent, hdur, hcnt, hev, and_self]

theorem exponentialTimeGrid_apply [MeasurableSpace S] (H : Measure (ℕ → S))
    [IsProbabilityMeasure H] {r : ℝ≥0} (hr : 0 < r) (g : List (GridTest S))
    (hg : ∀ p ∈ g, MeasurableSet p.2.2) :
    (H.prod (exponentialClock r)) (timeGridEvent 0 g) =
      ∑' ns : {l : List ℕ // l.length = g.length},
        H (indexGridEvent 0 (withGridCounts g ns.1)) *
          (((withGridCounts g ns.1).map (fun p ↦ poissonMeasure (r * p.1) {p.2.1})).prod) := by
  let _ : IsProbabilityMeasure (expMeasure (r : ℝ)) :=
    isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  let E (ns : {l : List ℕ // l.length = g.length}) :
      Set ((ℕ → S) × (ℕ → ℝ)) :=
    timeGridEvent 0 g ∩ {q | exponentialGridIncrements q.2 0 (g.map Prod.fst) = ns.1}
  have hE (ns : {l : List ℕ // l.length = g.length}) : MeasurableSet (E ns) :=
    (measurableSet_timeGridEvent 0 g hg).inter
      (measurable_snd (measurableSet_gridIncrements_eq 0 _ ns.1))
  have hd : Pairwise (Function.onFun Disjoint E) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro q ha hb
    exact hab (Subtype.ext (ha.2.symm.trans hb.2))
  have hall : timeGridEvent 0 g = ⋃ ns, E ns := by
    ext q
    constructor
    · intro h
      refine Set.mem_iUnion.mpr ⟨⟨exponentialGridIncrements q.2 0 (g.map Prod.fst), ?_⟩, h, rfl⟩
      rw [gridIncrements_length, List.length_map]
    · intro h
      obtain ⟨ns, hn⟩ := Set.mem_iUnion.mp h
      exact hn.1
  rw [hall, measure_iUnion hd hE]
  apply tsum_congr
  intro ns
  obtain ⟨hdur, hcnt, hev⟩ := withGridCounts_spec g ns.1 ns.2 0
  have h := exponentialTimeGrid_joint H hr (withGridCounts g ns.1)
  rw [hdur, hcnt, hev] at h
  exact h

end Rhone.MarkovChain
