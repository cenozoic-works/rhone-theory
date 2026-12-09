/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.Skorokhod.DenseCadlagExtension
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Rat

/-! # One-sided limits from finite ordered upcrossings -/

@[expose] public section

namespace Rhone.Probability

open Filter Topology Set

variable {X : Type*} [LinearOrder X]

def OrderedUpcrossings (f : X → ℝ) (D : Set X) (a b : ℝ) (w : List (X × X)) : Prop :=
  w.Pairwise (fun p q => p.2 < q.1) ∧
    ∀ p ∈ w, p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 < p.2 ∧ f p.1 < a ∧ b < f p.2

theorem OrderedUpcrossings.mono {f : X → ℝ} {D E : Set X} {a b : ℝ} {w : List (X × X)}
    (h : OrderedUpcrossings f D a b w) (hDE : D ⊆ E) : OrderedUpcrossings f E a b w := by
  refine ⟨h.1, fun p hp => ?_⟩
  obtain ⟨h₁, h₂, hrest⟩ := h.2 p hp
  exact ⟨hDE h₁, hDE h₂, hrest⟩

theorem OrderedUpcrossings.append {f : X → ℝ} {D : Set X} {a b : ℝ} {u v : List (X × X)}
    (hu : OrderedUpcrossings f D a b u) (hv : OrderedUpcrossings f D a b v)
    (h : ∀ p ∈ u, ∀ q ∈ v, p.2 < q.1) : OrderedUpcrossings f D a b (u ++ v) := by
  refine ⟨List.pairwise_append.mpr ⟨hu.1, hv.1, h⟩, fun p hp => ?_⟩
  exact (List.mem_append.mp hp).elim (hu.2 p) (hv.2 p)

theorem OrderedUpcrossings.exists_stage_of_iUnion {f : X → ℝ} {a b : ℝ}
    {grid : ℕ → Set X} {w : List (X × X)}
    (h : OrderedUpcrossings f (⋃ j, grid j) a b w) (hg : Monotone grid) :
    ∃ j, OrderedUpcrossings f (grid j) a b w := by
  induction w with
  | nil => exact ⟨0, by simp [OrderedUpcrossings]⟩
  | cons p w ih =>
    obtain ⟨hp₁, hp₂, hpt⟩ := h.2 p List.mem_cons_self
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp₁
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp₂
    have htail : OrderedUpcrossings f (⋃ j, grid j) a b w :=
      ⟨(List.pairwise_cons.mp h.1).2, fun q hq => h.2 q (List.mem_cons_of_mem _ hq)⟩
    obtain ⟨k, hk⟩ := ih htail
    let m := max (max i j) k
    refine ⟨m, h.1, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨hg (le_max_left _ _ |>.trans (le_max_left _ _)) hi,
        hg (le_max_right _ _ |>.trans (le_max_left _ _)) hj, hpt⟩
    · exact (hk.mono (hg (le_max_right _ _))).2 q hq

variable [PseudoMetricSpace X] [OrderTopology X]

omit [LinearOrder X] [OrderTopology X] in
private theorem frequent_pick {S U : Set X} {t : X} {p : X → Prop}
    (h : ∃ᶠ z in 𝓝[S] t, p z) (hu : IsOpen U) (htu : t ∈ U) :
    ∃ z, z ∈ S ∧ z ∈ U ∧ p z := by
  have hS : ∀ᶠ z in 𝓝[S] t, z ∈ S := self_mem_nhdsWithin
  have hU : ∀ᶠ z in 𝓝[S] t, z ∈ U :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (hu.mem_nhds htu)
  obtain ⟨z, hp, hS, hU⟩ := (h.and_eventually (hS.and hU)).exists
  exact ⟨z, hS, hU, hp⟩

theorem exists_orderedUpcrossings_right {D : Set X} {f : X → ℝ} {a b : ℝ} {t : X}
    (hLo : ∃ᶠ z in 𝓝[Set.Ioi t ∩ D] t, f z < a)
    (hHi : ∃ᶠ z in 𝓝[Set.Ioi t ∩ D] t, b < f z)
    (n : ℕ) {u : X} (htu : t < u) :
    ∃ w : List (X × X), w.length = n ∧ OrderedUpcrossings f (Set.Ioo t u ∩ D) a b w := by
  induction n generalizing u with
  | zero =>
    exact ⟨[], rfl, by simp [OrderedUpcrossings]⟩
  | succ n ih =>
    obtain ⟨y, ⟨hty, hyD⟩, hyu, hy⟩ := frequent_pick hHi isOpen_Iio htu
    obtain ⟨x, ⟨htx, hxD⟩, hxy, hx⟩ := frequent_pick hLo isOpen_Iio hty
    obtain ⟨w, hwlen, hw⟩ := ih htx
    have hp : OrderedUpcrossings f (Set.Ioo t u ∩ D) a b [(x, y)] := by
      refine ⟨by simp, ?_⟩
      intro p hp
      obtain rfl := List.mem_singleton.mp hp
      exact ⟨⟨⟨htx, hxy.trans hyu⟩, hxD⟩, ⟨⟨hty, hyu⟩, hyD⟩, hxy, hx, hy⟩
    have hm : (Set.Ioo t x ∩ D) ⊆ Set.Ioo t u ∩ D :=
      fun _ h => ⟨⟨h.1.1, h.1.2.trans (hxy.trans hyu)⟩, h.2⟩
    refine ⟨w ++ [(x, y)], by simp [hwlen], (hw.mono hm).append hp ?_⟩
    intro p hp q hq
    obtain rfl := List.mem_singleton.mp hq
    exact (hw.2 p hp).2.1.1.2

theorem exists_orderedUpcrossings_left {D : Set X} {f : X → ℝ} {a b : ℝ} {t : X}
    (hLo : ∃ᶠ z in 𝓝[Set.Iio t ∩ D] t, f z < a)
    (hHi : ∃ᶠ z in 𝓝[Set.Iio t ∩ D] t, b < f z)
    (n : ℕ) {u : X} (hut : u < t) :
    ∃ w : List (X × X), w.length = n ∧ OrderedUpcrossings f (Set.Ioo u t ∩ D) a b w := by
  induction n generalizing u with
  | zero =>
    exact ⟨[], rfl, by simp [OrderedUpcrossings]⟩
  | succ n ih =>
    obtain ⟨x, ⟨hxt, hxD⟩, hux, hx⟩ := frequent_pick hLo isOpen_Ioi hut
    obtain ⟨y, ⟨hyt, hyD⟩, hxy, hy⟩ := frequent_pick hHi isOpen_Ioi hxt
    obtain ⟨w, hwlen, hw⟩ := ih hyt
    have hp : OrderedUpcrossings f (Set.Ioo u t ∩ D) a b [(x, y)] := by
      refine ⟨by simp, ?_⟩
      intro p hp
      obtain rfl := List.mem_singleton.mp hp
      exact ⟨⟨⟨hux, hxt⟩, hxD⟩, ⟨⟨hux.trans hxy, hyt⟩, hyD⟩, hxy, hx, hy⟩
    have hm : (Set.Ioo y t ∩ D) ⊆ Set.Ioo u t ∩ D :=
      fun _ h => ⟨⟨(hux.trans hxy).trans h.1.1, h.1.2⟩, h.2⟩
    refine ⟨[(x, y)] ++ w, by simp [hwlen], hp.append (hw.mono hm) ?_⟩
    intro p hp q hq
    obtain rfl := List.mem_singleton.mp hp
    exact (hw.2 q hq).1.1.1

variable [DenselyOrdered X] [NoMaxOrder X]

theorem exists_cadlag_of_bounded_orderedUpcrossings {D : Set X} (hD : Dense D)
    {f : X → ℝ} (hf : ∀ t ∈ D, f t ∈ Set.Icc 0 1)
    (hcount : ∀ a b : ℚ, a < b →
      ∃ n, ∀ w, OrderedUpcrossings f D (a : ℝ) (b : ℝ) w → w.length < n) :
    ∃ g : X → ℝ, IsCadlag g ∧ ∀ t, Tendsto f (𝓝[Set.Ioi t ∩ D] t) (𝓝 (g t)) := by
  have hbdd (S : Set X) (t : X) : (𝓝[S ∩ D] t).IsBoundedUnder (· ≤ ·) f ∧
      (𝓝[S ∩ D] t).IsBoundedUnder (· ≥ ·) f := by
    have h : ∀ᶠ z in 𝓝[S ∩ D] t, z ∈ S ∩ D := self_mem_nhdsWithin
    exact ⟨⟨1, eventually_map.mpr (h.mono fun _ hz => (hf _ hz.2).2)⟩,
      ⟨0, eventually_map.mpr (h.mono fun _ hz => (hf _ hz.2).1)⟩⟩
  have hr (t : X) : ∃ y : ℝ, Tendsto f (𝓝[Set.Ioi t ∩ D] t) (𝓝 y) := by
    refine tendsto_of_no_upcrossings Rat.denseRange_cast ?_ (hbdd _ _).1 (hbdd _ _).2
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab ⟨ha, hb⟩
    obtain ⟨n, hn⟩ := hcount a b (by exact_mod_cast hab)
    obtain ⟨u, hu⟩ := exists_gt t
    obtain ⟨w, hw, h⟩ := exists_orderedUpcrossings_right ha hb n hu
    exact (not_lt_of_ge hw.ge) (hn w (h.mono Set.inter_subset_right))
  have hl (t : X) : ∃ y : ℝ, Tendsto f (𝓝[Set.Iio t ∩ D] t) (𝓝 y) := by
    refine tendsto_of_no_upcrossings Rat.denseRange_cast ?_ (hbdd _ _).1 (hbdd _ _).2
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab ⟨ha, hb⟩
    obtain ⟨n, hn⟩ := hcount a b (by exact_mod_cast hab)
    obtain ⟨u, _, hu, _⟩ := (ha.and_eventually self_mem_nhdsWithin).exists
    obtain ⟨w, hw, h⟩ := exists_orderedUpcrossings_left ha hb n hu
    exact (not_lt_of_ge hw.ge) (hn w (h.mono Set.inter_subset_right))
  choose g hg using hr
  exact ⟨g, isCadlag_denseRightExtension hD hg hl, hg⟩

end Rhone.Probability
