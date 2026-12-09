/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.Skorokhod.DenseOrderedCrossing
public import Mathlib.Probability.Martingale.Upcrossing
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Finite ordered crossing witnesses and Doob's estimate -/

@[expose] public section

namespace Rhone.Probability

open MeasureTheory Filter Topology
open scoped ENNReal

variable {Ω : Type*}

theorem length_add_le_upcrossingsBefore {f : ℕ → Ω → ℝ} {ω : Ω}
    {a b : ℝ} (hab : a < b) {D : Set ℕ} {w : List (ℕ × ℕ)}
    (hw : OrderedUpcrossings (fun i => f i ω) D a b w)
    {N M : ℕ} (hNM : N ≤ M) (hbounds : ∀ p ∈ w, N ≤ p.1 ∧ p.2 < M) :
    w.length + upcrossingsBefore a b f N ω ≤ upcrossingsBefore a b f M ω := by
  induction w generalizing N with
  | nil =>
    simpa using upcrossingsBefore_mono (f := f) hab hNM ω
  | cons p w ih =>
    have ha := hw.2 p List.mem_cons_self
    have hb := hbounds p List.mem_cons_self
    have hstep := upcrossingsBefore_lt_of_exists_upcrossing (N := N) hab hb.1
      ha.2.2.2.1 ha.2.2.1.le ha.2.2.2.2
    have hrest : OrderedUpcrossings (fun i => f i ω) D a b w :=
      ⟨(List.pairwise_cons.mp hw.1).2, fun q hq => hw.2 q (List.mem_cons_of_mem _ hq)⟩
    have hbound' : ∀ q ∈ w, p.2 + 1 ≤ q.1 ∧ q.2 < M := by
      intro q hq
      exact ⟨Nat.succ_le_of_lt ((List.pairwise_cons.mp hw.1).1 q hq),
        (hbounds q (List.mem_cons_of_mem _ hq)).2⟩
    have h : w.length + upcrossingsBefore a b f (p.2 + 1) ω ≤ upcrossingsBefore a b f M ω :=
      ih hrest (Nat.succ_le_of_lt hb.2) hbound'
    simp only [List.length_cons]
    omega

theorem length_le_upcrossingsBefore {f : ℕ → Ω → ℝ} {ω : Ω}
    {a b : ℝ} (hab : a < b) {D : Set ℕ} {w : List (ℕ × ℕ)}
    (hw : OrderedUpcrossings (fun i => f i ω) D a b w)
    {M : ℕ} (hbounds : ∀ p ∈ w, p.2 < M) :
    w.length ≤ upcrossingsBefore a b f M ω := by
  have h := length_add_le_upcrossingsBefore hab hw (Nat.zero_le M)
    (fun p hp => ⟨Nat.zero_le _, hbounds p hp⟩)
  omega

theorem le_upcrossings_of_orderedUpcrossings_in_range {X : Type*} [LinearOrder X]
    (t : ℕ → X) (ht : StrictMono t) (f : X → Ω → ℝ) (ω : Ω)
    {a b : ℝ} (hab : a < b) {w : List (X × X)}
    (hw : OrderedUpcrossings (fun s => f s ω) (Set.range t) a b w) :
    (w.length : ℝ≥0∞) ≤ upcrossings a b (fun n => f (t n)) ω := by
  classical
  let inv (s : X) : ℕ := if h : s ∈ Set.range t then h.choose else 0
  have hinv (s : X) (hs : s ∈ Set.range t) : t (inv s) = s := by
    simp only [inv, dite_eq_left hs]
    exact hs.choose_spec
  let w' := w.map fun p => (inv p.1, inv p.2)
  have hw' : OrderedUpcrossings (fun n => f (t n) ω) Set.univ a b w' := by
    constructor
    · apply List.pairwise_map.mpr
      refine hw.1.imp_of_mem ?_
      intro p q hp hq hpq
      change inv p.2 < inv q.1
      apply ht.lt_iff_lt.mp
      rwa [hinv _ (hw.2 p hp).2.1, hinv _ (hw.2 q hq).1]
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      obtain ⟨hp₁, hp₂, hp₁₂, hpₗ, hpₕ⟩ := hw.2 p hp
      exact ⟨Set.mem_univ _, Set.mem_univ _,
        ht.lt_iff_lt.mp (by rwa [hinv _ hp₁, hinv _ hp₂]),
        by change f (t (inv p.1)) ω < a; rwa [hinv _ hp₁],
        by change b < f (t (inv p.2)) ω; rwa [hinv _ hp₂]⟩
  let V : Finset ℕ := w'.toFinset.image Prod.snd
  let M : ℕ := V.sup id + 1
  have hb (p : ℕ × ℕ) (hp : p ∈ w') : p.2 < M :=
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (b := p.2)
      (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hp)))
  have hh := length_le_upcrossingsBefore hab hw' hb
  rw [show w.length = w'.length by simp [w']]
  exact (Nat.cast_le.mpr hh).trans (le_iSup (fun n =>
    (upcrossingsBefore a b (fun n => f (t n)) n ω : ℝ≥0∞)) M)

theorem ae_bounded_orderedUpcrossings_of_grid_bounds {X : Type*} [LinearOrder X]
    [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → X → ℝ) {D : Set X} {a b : ℝ}
    {grid : ℕ → Set X} (hg : Monotone grid) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hcover : ∀ (ω : Ω) (w : List (X × X)), OrderedUpcrossings (f ω) D a b w →
      ∃ j, OrderedUpcrossings (f ω) (grid j) a b w)
    (hbound : ∀ j k : ℕ, μ {ω | ∃ w, OrderedUpcrossings (f ω) (grid j) a b w ∧
      k ≤ w.length} ≤ C * (k : ℝ≥0∞)⁻¹) :
    ∀ᵐ ω ∂μ, ∃ n, ∀ w, OrderedUpcrossings (f ω) D a b w → w.length < n := by
  let E (k j : ℕ) : Set Ω := {ω | ∃ w, OrderedUpcrossings (f ω) (grid j) a b w ∧ k ≤ w.length}
  let bad : Set Ω := {ω | ¬ ∃ n, ∀ w, OrderedUpcrossings (f ω) D a b w → w.length < n}
  have hmono (k : ℕ) : Monotone (E k) := by
    intro i j hij ω hw
    obtain ⟨w, hw, hlen⟩ := hw
    exact ⟨w, hw.mono (hg hij), hlen⟩
  have hsub (k : ℕ) : bad ⊆ ⋃ j, E k j := by
    intro ω hω
    change ¬ ∃ n, ∀ w, OrderedUpcrossings (f ω) D a b w → w.length < n at hω
    push Not at hω
    obtain ⟨w, hw, hk⟩ := hω k
    obtain ⟨j, hj⟩ := hcover ω w hw
    exact Set.mem_iUnion.mpr ⟨j, ⟨w, hj, hk⟩⟩
  have hb (k : ℕ) : μ bad ≤ C * (k : ℝ≥0∞)⁻¹ := by
    refine (measure_mono (hsub k)).trans ?_
    rw [(hmono k).measure_iUnion]
    exact iSup_le fun j => hbound j k
  have ht : Tendsto (fun k : ℕ => C * (k : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa [mul_comm] using ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hC)
  exact ae_iff.mpr (le_antisymm (ge_of_tendsto' ht hb) zero_le)

end Rhone.Probability
