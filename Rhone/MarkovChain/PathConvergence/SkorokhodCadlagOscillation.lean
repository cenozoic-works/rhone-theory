/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Skorokhod.HalfLineJ1Equivalence
public import Rhone.MarkovChain.PathConvergence.IntegerGridPath
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Data.Finset.Sort

/-! # Finite oscillation controls for compact càdlàg paths -/

@[expose] public section

namespace Rhone.MarkovChain.External.RandomTrees.Skorokhod
open Filter Topology

private theorem local_oneSided_smallOscillation {T : ℝ} {E : Type*} [MetricSpace E]
    (f : D T E) (a : Set.Icc (0 : ℝ) T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : Set.Icc (0 : ℝ) T, dist x a < δ → dist y a < δ →
      ((x < a ∧ y < a) ∨ (a ≤ x ∧ a ≤ y)) → dist (f x) (f y) < ε := by
  obtain ⟨l,hl⟩ := (isCadlag f).tendsto_nhdsLT a
  have htR : ContinuousWithinAt f (Set.Ici a) a := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    exact (isCadlag f).isRightContinuous a
  obtain ⟨r,hr,hR⟩ := Metric.continuousWithinAt_iff.mp htR (ε / 2) (by positivity)
  have hleft := Metric.tendsto_nhds.mp hl (ε / 2) (by positivity)
  obtain ⟨S,hS,hL⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hleft
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp hS
  refine ⟨min s r,lt_min hs hr,fun x y hx hy hside => ?_⟩
  rcases hside with h | h
  · have hx' := hL ⟨hsub (hx.trans_le (min_le_left _ _)), h.1⟩
    have hy' := hL ⟨hsub (hy.trans_le (min_le_left _ _)), h.2⟩
    change dist (f x) l < ε / 2 at hx'
    change dist (f y) l < ε / 2 at hy'
    have hp := dist_triangle (f x) l (f y)
    rw [dist_comm l (f y)] at hp
    linarith
  · have hx' := hR h.1 (hx.trans_le (min_le_right _ _))
    have hy' := hR h.2 (hy.trans_le (min_le_right _ _))
    have hp := dist_triangle (f x) (f a) (f y)
    rw [dist_comm (f a) (f y)] at hp
    linarith

theorem exists_finiteCut_smallOscillation {T : ℝ} {E : Type*} [MetricSpace E]
    (f : D T E) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Finset (Set.Icc (0 : ℝ) T), ∃ δ > 0,
      ∀ x y : Set.Icc (0 : ℝ) T, x ≤ y → dist x y < δ →
        (∀ a ∈ A, a ∉ Set.Ioc x y) → dist (f x) (f y) < ε := by
  classical
  let S := Set.Icc (0 : ℝ) T
  have hC : IsCompact (Set.univ : Set S) := isCompact_univ
  choose r hr hosc using fun a : S => local_oneSided_smallOscillation f a hε
  let U (a : S) := Metric.ball a (r a)
  have hOpen (a : S) : IsOpen (U a) := Metric.isOpen_ball
  have hcover : (Set.univ : Set S) ⊆ ⋃ a : S, U a := fun a _ =>
    Set.mem_iUnion.mpr ⟨a, Metric.mem_ball_self (hr a)⟩
  obtain ⟨A,hAf⟩ := hC.elim_finite_subcover U hOpen hcover
  have hcover' : (Set.univ : Set S) ⊆ ⋃ a : A, U a.val := by
    intro a ha
    obtain ⟨b,hb,hmem⟩ := Set.mem_iUnion₂.mp (hAf ha)
    exact Set.mem_iUnion.mpr ⟨⟨b,hb⟩,hmem⟩
  obtain ⟨δ,hδ,hleb⟩ := lebesgue_number_lemma_of_metric hC (fun a : A => hOpen a) hcover'
  refine ⟨A,δ,hδ,fun x y hxy hnear hA => ?_⟩
  obtain ⟨a,ha⟩ := hleb x (Set.mem_univ x)
  have hx : x ∈ U a.val := ha (Metric.mem_ball_self hδ)
  have hy : y ∈ U a.val := ha (by simpa only [Metric.mem_ball, dist_comm] using hnear)
  apply hosc a x y hx hy
  by_cases hax : a.val ≤ x
  · exact Or.inr ⟨hax,hax.trans hxy⟩
  · have hxa := lt_of_not_ge hax
    have hya : y < a.val := lt_of_not_ge (fun hay => hA a a.property ⟨hxa,hay⟩)
    exact Or.inl ⟨hxa,hya⟩

noncomputable def snapToGrid (c t : ℝ) : ℝ := (⌈t / c⌉₊ : ℝ) * c

private theorem snapToGrid_bounds {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    t ≤ snapToGrid c t ∧ snapToGrid c t < t + c := by
  have hl := (div_le_iff₀ hc).mp (Nat.le_ceil (t / c))
  have hu : (⌈t / c⌉₊ : ℝ) < t / c + 1 :=
    Nat.ceil_lt_add_one (div_nonneg ht hc.le)
  have hu' := mul_lt_mul_of_pos_right hu hc
  rw [add_mul, div_mul_cancel₀ _ hc.ne', one_mul] at hu'
  exact ⟨hl,hu'⟩

theorem exists_clock_aligning_grid {T : ℝ} (hT : 0 < T)
    (A : Finset (Set.Icc (0 : ℝ) T)) :
    ∃ d > 0, ∀ c : ℝ, 0 < c → c < d →
      ∃ σ : TimeChange T,
        (∀ x : Set.Icc (0 : ℝ) T, |(σ x : ℝ) - x| ≤ c) ∧
        ∀ x ∈ A, (x : ℝ) < T → (σ x : ℝ) = snapToGrid c x := by
  classical
  let S := Set.Icc (0 : ℝ) T
  let bot : S := ⟨0,le_rfl,hT.le⟩
  let top : S := ⟨T,hT.le,le_rfl⟩
  let B := insert bot (insert top A)
  have hbot : bot ∈ B := Finset.mem_insert_self _ _
  have htop : top ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hbT : bot < top := hT
  have hcard : 2 ≤ B.card := Finset.one_lt_card.2 ⟨bot,hbot,top,htop,hbT.ne⟩
  obtain ⟨n,hn⟩ : ∃ n, B.card = n + 2 := ⟨B.card - 2, by omega⟩
  let a := B.orderEmbOfFin hn
  have ha : StrictMono a := (B.orderEmbOfFin hn).strictMono
  have ha0 : a 0 = bot := by
    have hne : B.Nonempty := ⟨bot,hbot⟩
    have he : B.min' hne = bot := le_antisymm (Finset.min'_le _ _ hbot)
      (B.min' hne).property.1
    exact (Finset.orderEmbOfFin_zero hn (by omega)).trans he
  have ha1 : a (Fin.last (n+1)) = top := by
    have hne : B.Nonempty := ⟨top,htop⟩
    have he : B.max' hne = top := le_antisymm (B.max' hne).property.2
      (Finset.le_max' _ _ htop)
    exact (Finset.orderEmbOfFin_last hn (by omega)).trans he
  have hsmall : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ i j : Fin (n+2), i < j →
      d < (a j : ℝ) - (a i : ℝ) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · have hpos : 0 < (a j : ℝ) - (a i : ℝ) := sub_pos.mpr (ha hij)
      have he : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), u < (a j : ℝ) - (a i : ℝ) :=
        nhdsWithin_le_nhds (gt_mem_nhds hpos)
      exact he.mono (fun _ h _ => h)
    · exact Eventually.of_forall fun _ h => (hij h).elim
  obtain ⟨d,hd,hgap⟩ := ((show ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d from self_mem_nhdsWithin).and hsmall).exists
  refine ⟨d,hd,fun c hc hcd => ?_⟩
  let bReal (i : Fin (n+2)) := if i = Fin.last (n+1) then T else snapToGrid c (a i)
  have hbBounds (i : Fin (n+2)) :
      (a i : ℝ) ≤ bReal i ∧ bReal i < (a i : ℝ) + c := by
    by_cases hi : i = Fin.last (n+1)
    · subst i
      simp only [bReal, ite_true, ha1, top]
      exact ⟨le_rfl, lt_add_of_pos_right _ hc⟩
    · simpa only [bReal, ite_eq_right hi] using snapToGrid_bounds hc (a i).property.1
  have hbTle (i : Fin (n+2)) : bReal i ≤ T := by
    by_cases hi : i = Fin.last (n+1)
    · simp [bReal, hi]
    · have hil : i < Fin.last (n+1) := lt_of_le_of_ne (Fin.le_last i) hi
      have hh := hcd.trans (hgap i _ hil)
      have haTop : (a (Fin.last (n+1)) : ℝ) = T := congrArg Subtype.val ha1
      rw [haTop] at hh
      exact (hbBounds i).2.le.trans (by linarith)
  let b (i : Fin (n+2)) : S := ⟨bReal i,(a i).property.1.trans (hbBounds i).1,hbTle i⟩
  have hmono : StrictMono b := by
    intro i j hij
    change bReal i < bReal j
    have hg := hcd.trans (hgap i j hij)
    exact (hbBounds i).2.trans_le ((show (a i : ℝ) + c ≤ a j by linarith).trans (hbBounds j).1)
  have hb0 : (b 0 : ℝ) = 0 := by
    change bReal 0 = 0
    have hz : (0 : Fin (n+2)) ≠ Fin.last (n+1) := by intro h; have := congrArg Fin.val h; simp at this
    simp [bReal,hz,ha0,bot,snapToGrid]
  have hb1 : (b (Fin.last (n+1)) : ℝ) = T := by simp [b,bReal]
  obtain ⟨σ,hσ,_,hdisp⟩ := exists_affine_interval_alignment a b ha hmono
    (congrArg Subtype.val ha0) hb0 (congrArg Subtype.val ha1) hb1 (ε := c) (fun i => by
      change |bReal i - (a i : ℝ)| ≤ c
      rw [abs_of_nonneg (sub_nonneg.mpr (hbBounds i).1)]
      linarith [(hbBounds i).2])
  refine ⟨σ,hdisp,fun x hx hxT => ?_⟩
  have hxB : x ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  have hr : x ∈ Set.range a := by
    rw [Finset.range_orderEmbOfFin]
    exact hxB
  obtain ⟨i,rfl⟩ := hr
  have hi : i ≠ Fin.last (n+1) := by
    intro hi
    rw [hi,ha1] at hxT
    exact lt_irrefl T hxT
  rw [hσ i]
  change bReal i = _
  exact ite_eq_right hi

private noncomputable def sampleFloor (c t : ℝ) : ℝ := (⌊t / c⌋₊ : ℝ) * c

private theorem sampleFloor_bounds {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    sampleFloor c t ≤ t ∧ t < sampleFloor c t + c := by
  have hl := (le_div_iff₀ hc).mp (Nat.floor_le (div_nonneg ht hc.le))
  have hh := (div_lt_iff₀ hc).mp (Nat.lt_floor_add_one (t / c))
  rw [add_mul, one_mul] at hh
  exact ⟨hl,hh⟩

private theorem sampleFloor_lt_iff {c t a : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    sampleFloor c t < a ↔ t < snapToGrid c a := by
  unfold sampleFloor snapToGrid
  rw [← lt_div_iff₀ hc, ← Nat.lt_ceil, Nat.floor_lt (div_nonneg ht hc.le), div_lt_iff₀ hc]

private theorem dist_le_of_aligned_values {T : ℝ} {E : Type*} [MetricSpace E]
    (hT : 0 ≤ T) (p q : D T E) (σ : TimeChange T) {e : ℝ}
    (ht : ∀ t : Set.Icc (0 : ℝ) T, |(σ t : ℝ) - t| ≤ e)
    (hv : ∀ t : Set.Icc (0 : ℝ) T, dist (p t) (q (σ t)) ≤ e) :
    dist p q ≤ e := by
  have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
  rw [dist_eq_j1Dist, j1Dist]
  refine (ciInf_le ⟨0,?_⟩ σ).trans (max_le (ciSup_le ht) (ciSup_le hv))
  rintro _ ⟨τ,rfl⟩
  have hval := le_ciSup (bddAbove_range_dist p q τ) (⟨0,le_rfl,hT⟩ : Set.Icc (0 : ℝ) T)
  exact (dist_nonneg.trans hval).trans (le_max_right _ _)

theorem cadlag_grid_dist_small_at_continuous_cut {T : ℝ} {E : Type*} [MetricSpace E]
    (hT : 0 < T) (p : D T E)
    (hp : ContinuousAt (fun t : Set.Icc (0 : ℝ) T => p t) ⟨T,hT.le,le_rfl⟩)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ (c : ℝ) (hc : 0 < c), c < δ → ∀ w : ℕ → E,
      (∀ (k : ℕ) (hk : (k : ℝ) * c ≤ T),
        w k = p ⟨(k : ℝ)*c,mul_nonneg (Nat.cast_nonneg k) hc.le,hk⟩) →
      dist (integerGridPath c hT w) p < ε := by
  let tTop : Set.Icc (0 : ℝ) T := ⟨T,hT.le,le_rfl⟩
  obtain ⟨A,δ1,hδ1,hguard⟩ := exists_finiteCut_smallOscillation p (show 0 < ε/2 by positivity)
  obtain ⟨δ2,hδ2,hclock⟩ := exists_clock_aligning_grid hT A
  obtain ⟨δ3,hδ3,hcut⟩ := Metric.continuousAt_iff.mp hp (ε/2) (by positivity)
  let δ := min (ε/2) (min (δ1/2) (min δ2 δ3))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (lt_min hδ2 hδ3))
  refine ⟨δ,hδ,fun c hc hcd w hw => ?_⟩
  have hεc : c < ε/2 := hcd.trans_le (min_le_left _ _)
  have hc1 : c < δ1/2 := hcd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hc2 : c < δ2 := hcd.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hc3 : c < δ3 := hcd.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨σ,hσ,hAlign⟩ := hclock c hc hc2
  rw [dist_comm]
  refine (dist_le_of_aligned_values hT.le p (integerGridPath c hT w) σ
    (fun t => (hσ t).trans hεc.le) ?_).trans_lt (by linarith : ε / 2 < ε)
  intro t
  let x : Set.Icc (0 : ℝ) T :=
    ⟨sampleFloor c (σ t : ℝ), by unfold sampleFloor; positivity,
      (sampleFloor_bounds hc (σ t).property.1).1.trans (σ t).property.2⟩
  have hfloor := sampleFloor_bounds hc (σ t).property.1
  have heq : integerGridPath c hT w (σ t) = p x := by
    rw [integerGridPath_apply hc hT]
    exact hw _ x.property.2
  rw [heq, dist_comm]
  by_cases ht : t = tTop
  · subst t
    have hxnear : dist x tTop < δ3 := by
      change |(x : ℝ) - T| < δ3
      rw [abs_of_nonpos (sub_nonpos.mpr x.property.2)]
      have hσtop : σ tTop = tTop := TimeChange.apply_top σ hT.le
      have hh : T < (x : ℝ) + c := by
        change T < sampleFloor c (σ tTop : ℝ) + c
        simpa only [hσtop] using hfloor.2
      linarith
    exact (hcut hxnear).le
  · have htT : t < tTop := lt_of_le_of_ne t.property.2 ht
    have hσT : σ t < tTop := by
      have hσtop : σ tTop = tTop := TimeChange.apply_top σ hT.le
      exact hσtop ▸ σ.strictMono htT
    have hxT : x < tTop := hfloor.1.trans_lt hσT
    have hnear : dist x t < δ1 := by
      calc
        dist x t ≤ dist x (σ t) + dist (σ t) t := dist_triangle _ _ _
        _ < δ1 := by
          change |(x : ℝ) - (σ t : ℝ)| + |(σ t : ℝ) - (t : ℝ)| < δ1
          rw [abs_of_nonpos (sub_nonpos.mpr hfloor.1)]
          linarith [hfloor.2,hσ t]
    have sameSide (a : Set.Icc (0 : ℝ) T) (ha : a ∈ A) : x < a ↔ t < a := by
      by_cases haT : (a : ℝ) < T
      · change sampleFloor c (σ t : ℝ) < (a : ℝ) ↔ t < a
        rw [sampleFloor_lt_iff hc (σ t).property.1, ← hAlign a ha haT]
        exact σ.strictMono.lt_iff_lt
      · have he : a = tTop := Subtype.ext (le_antisymm a.property.2 (le_of_not_gt haT))
        rw [he]
        exact ⟨fun _ => htT,fun _ => hxT⟩
    rcases le_total x t with hxt | htx
    · refine (hguard x t hxt hnear fun a ha hc => ?_).le
      exact (not_lt_of_ge hc.2) ((sameSide a ha).mp hc.1)
    · rw [dist_comm]
      refine (hguard t x htx (by rwa [dist_comm]) fun a ha hc => ?_).le
      exact (not_lt_of_ge hc.2) ((sameSide a ha).mpr hc.1)

end Rhone.MarkovChain.External.RandomTrees.Skorokhod
