/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Skorokhod.LogClockMetric
public import Rhone.MarkovChain.PathConvergence.SkorokhodCadlagOscillation

/-! # Compact clock control by finite affine replacement -/

@[expose] public section

namespace Rhone.MarkovChain
open External.RandomTrees.Skorokhod Filter Topology

private theorem monotone_of_adjacentMesh {n : ℕ} {l u : ℝ}
    (a : Fin (n + 1) → Set.Icc l u) (ha : Monotone a)
    (h0 : (a 0 : ℝ) = l) (h1 : (a (Fin.last n) : ℝ) = u)
    (g : Set.Icc l u → ℝ)
    (h : ∀ j : Fin n, MonotoneOn g (Set.Icc (a j.castSucc) (a j.succ))) : Monotone g := by
  have hbound : ∀ j : Fin (n + 1), ∀ x y, x ≤ y → y ≤ a j → g x ≤ g y := by
    intro j
    induction j using Fin.induction with
    | zero =>
      intro x y hxy hy
      have hmin (t : Set.Icc l u) : a 0 ≤ t := h0.le.trans t.property.1
      have hx : x = a 0 := le_antisymm (hxy.trans hy) (hmin x)
      have hy' : y = a 0 := le_antisymm hy (hmin y)
      rw [hx,hy']
    | succ j ih =>
      intro x y hxy hy
      by_cases hy₀ : y ≤ a j.castSucc
      · exact ih x y hxy hy₀
      · have hjy : a j.castSucc ≤ y := (lt_of_not_ge hy₀).le
        by_cases hx : a j.castSucc ≤ x
        · exact h j ⟨hx,hxy.trans hy⟩ ⟨hjy,hy⟩ hxy
        · have hx' : x ≤ a j.castSucc := (lt_of_not_ge hx).le
          have hmid : a j.castSucc ≤ a j.succ := ha (Fin.castSucc_le_succ j)
          exact (ih x _ hx' le_rfl).trans (h j ⟨le_rfl,hmid⟩ ⟨hjy,hy⟩ hjy)
  intro x y hxy
  exact hbound (Fin.last n) x y hxy (y.property.2.trans h1.ge)

theorem affine_interval_alignment_slope_bounds {n : ℕ} {l u : ℝ}
    (a b : Fin (n + 2) → Set.Icc l u) (ha : StrictMono a) (hb : StrictMono b)
    (ha₀ : (a 0 : ℝ) = l) (hb₀ : (b 0 : ℝ) = l)
    (ha₁ : (a (Fin.last (n + 1)) : ℝ) = u) (hb₁ : (b (Fin.last (n + 1)) : ℝ) = u)
    {ε L U : ℝ} (hε : ∀ i, |(b i : ℝ) - a i| ≤ ε)
    (hr : ∀ i : Fin (n + 1),
      L ≤ ((b i.succ : ℝ) - b i.castSucc) / ((a i.succ : ℝ) - a i.castSucc) ∧
      ((b i.succ : ℝ) - b i.castSucc) / ((a i.succ : ℝ) - a i.castSucc) ≤ U) :
    ∃ σ : Set.Icc l u ≃o Set.Icc l u,
      (∀ i, σ (a i) = b i) ∧ (∀ x, |(σ x : ℝ) - x| ≤ ε) ∧
      (∀ x y : Set.Icc l u, x ≤ y → L * ((y : ℝ) - x) ≤ (σ y : ℝ) - σ x ∧
        (σ y : ℝ) - σ x ≤ U * ((y : ℝ) - x)) := by
  obtain ⟨σ,hσ,hseg,hdisp⟩ := exists_affine_interval_alignment a b ha hb ha₀ hb₀ ha₁ hb₁ hε
  have hlin (i : Fin (n + 1)) (x y : Set.Icc l u)
      (hx : x ∈ Set.Icc (a i.castSucc) (a i.succ))
      (hy : y ∈ Set.Icc (a i.castSucc) (a i.succ)) :
      (σ y : ℝ) - σ x =
        (((b i.succ : ℝ) - b i.castSucc) / ((a i.succ : ℝ) - a i.castSucc)) * ((y : ℝ) - x) := by
    rw [hseg i x hx.1 hx.2,hseg i y hy.1 hy.2]
    unfold affineTime
    ring
  have hlo : Monotone (fun x : Set.Icc l u => (σ x : ℝ) - L * (x : ℝ)) := by
    apply monotone_of_adjacentMesh a ha.monotone ha₀ ha₁
    intro i x hx y hy hxy
    have h := mul_le_mul_of_nonneg_right (hr i).1 (sub_nonneg.mpr hxy)
    have he := hlin i x y hx hy
    dsimp
    nlinarith
  have hhi : Monotone (fun x : Set.Icc l u => U * (x : ℝ) - (σ x : ℝ)) := by
    apply monotone_of_adjacentMesh a ha.monotone ha₀ ha₁
    intro i x hx y hy hxy
    have h := mul_le_mul_of_nonneg_right (hr i).2 (sub_nonneg.mpr hxy)
    have he := hlin i x y hx hy
    dsimp
    nlinarith
  refine ⟨σ,hσ,hdisp,fun x y hxy => ?_⟩
  have hl := hlo hxy
  have hu := hhi hxy
  dsimp at hl hu
  constructor <;> linarith

theorem exists_logBudget_of_small_displacement {T : ℝ} {E : Type*} [MetricSpace E]
    (hT : 0 < T) (p : D T E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (q : D T E) (κ : TimeChange T),
      (∀ t, dist (κ t) t ≤ δ) →
      (∀ t, dist (p t) (q (κ t)) ≤ δ) →
      CompactJ1LogBudget p q ε := by
  classical
  obtain ⟨A,r,hr,hA⟩ := exists_finiteCut_smallOscillation p (show 0 < ε / 2 by positivity)
  let S := Set.Icc (0 : ℝ) T
  let bot : S := ⟨0,le_rfl,hT.le⟩
  let top : S := ⟨T,hT.le,le_rfl⟩
  let B := insert bot (insert top A)
  have hbot : bot ∈ B := Finset.mem_insert_self _ _
  have htop : top ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hbT : bot < top := hT
  have hcard : 2 ≤ B.card := Finset.one_lt_card.2 ⟨bot,hbot,top,htop,hbT.ne⟩
  obtain ⟨n,hn⟩ : ∃ n, B.card = n + 2 := ⟨B.card - 2,by omega⟩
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
  let gap (i : Fin (n + 1)) : ℝ := (a i.succ : ℝ) - a i.castSucc
  have hg (i : Fin (n + 1)) : 0 < gap i :=
    sub_pos.mpr (ha Fin.castSucc_lt_succ)
  have hlow : 0 < 1 - Real.exp (-ε) := by
    have h := Real.exp_lt_exp.mpr (neg_neg_of_pos hε)
    rw [Real.exp_zero] at h
    linarith
  have hhigh : 0 < Real.exp ε - 1 := by
    have h := Real.exp_lt_exp.mpr hε
    rw [Real.exp_zero] at h
    linarith
  have hsmall : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ i, 2 * d <
      min (1 - Real.exp (-ε)) (Real.exp ε - 1) * gap i := by
    refine eventually_all.mpr fun i => ?_
    have hh := mul_pos (lt_min hlow hhigh) (hg i)
    have he : ∀ᶠ u : ℝ in 𝓝[>] 0, u <
        min (1 - Real.exp (-ε)) (Real.exp ε - 1) * gap i / 2 :=
      nhdsWithin_le_nhds (gt_mem_nhds (half_pos hh))
    exact he.mono (fun _ hx => by linarith)
  have hsmall' : ∀ᶠ d in 𝓝[>] (0 : ℝ), d < min (r / 2) (ε / 2) :=
    nhdsWithin_le_nhds (gt_mem_nhds (lt_min (half_pos hr) (half_pos hε)))
  obtain ⟨d,hd,hds,hdsmall⟩ := ((show ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d from
    self_mem_nhdsWithin).and (hsmall'.and hsmall)).exists
  refine ⟨d,hd,fun q κ hm hp => ?_⟩
  have hhalf := hds.trans_le (min_le_right _ _)
  have hrhalf := hds.trans_le (min_le_left _ _)
  let b (i : Fin (n + 2)) := κ (a i)
  have hb : StrictMono b := κ.strictMono.comp ha
  have hbotκ : κ bot = bot := by
    have h := κ.monotone (show bot ≤ κ.symm bot from (κ.symm bot).property.1)
    rw [κ.apply_symm_apply] at h
    exact le_antisymm h (κ bot).property.1
  have hb0 : (b 0 : ℝ) = 0 := by simp [b,ha0,hbotκ,bot]
  have hb1 : (b (Fin.last (n+1)) : ℝ) = T := by
    change (κ (a (Fin.last (n+1))) : ℝ) = T
    rw [ha1]
    exact congrArg Subtype.val (TimeChange.apply_top κ hT.le)
  have hm' (i : Fin (n + 2)) : |(b i : ℝ) - a i| ≤ d := hm (a i)
  obtain ⟨σ,hσ,hσd,hsl⟩ := affine_interval_alignment_slope_bounds a b ha hb
    (congrArg Subtype.val ha0) hb0 (congrArg Subtype.val ha1) hb1 (ε := d) hm'
    (L := Real.exp (-ε)) (U := Real.exp ε) (by
      intro i
      have h₁ := abs_le.mp (hm' i.succ)
      have h₂ := abs_le.mp (hm' i.castSucc)
      have hl := (hdsmall i).trans_le
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (hg i).le)
      have hu := (hdsmall i).trans_le
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (hg i).le)
      change Real.exp (-ε) ≤ ((b i.succ : ℝ) - b i.castSucc) / gap i ∧
        ((b i.succ : ℝ) - b i.castSucc) / gap i ≤ Real.exp ε
      rw [le_div_iff₀ (hg i),div_le_iff₀ (hg i)]
      dsimp [gap] at hl hu ⊢
      constructor <;> nlinarith)
  refine ⟨hε.le,σ,fun t => (hσd t).trans (by linarith),hsl,?_⟩
  intro t
  let u := κ.symm (σ t)
  have hu : κ u = σ t := κ.apply_symm_apply _
  have hn : dist t u < r := by
    have h := hm u
    rw [hu] at h
    have h' : dist (σ t) t ≤ d := hσd t
    linarith [dist_triangle u (σ t) t,dist_comm t u,dist_comm u (σ t)]
  have hside : ∀ x ∈ A, x ≤ t ↔ x ≤ u := by
    intro x hx
    have hxB : x ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
    have hxR : x ∈ Set.range a := by rw [Finset.range_orderEmbOfFin]; exact hxB
    obtain ⟨i,rfl⟩ := hxR
    rw [← σ.le_iff_le, hσ i]
    change κ (a i) ≤ σ t ↔ a i ≤ u
    rw [← hu, κ.le_iff_le]
  have hosc : dist (p t) (p u) < ε / 2 := by
    rcases le_total t u with htu | hut
    · exact hA t u htu hn fun x hx htu' => htu'.1.not_ge ((hside x hx).mpr htu'.2)
    · rw [dist_comm]
      exact hA u t hut (by rwa [dist_comm]) fun x hx hut' => hut'.1.not_ge ((hside x hx).mp hut'.2)
  have hal := hp u
  rw [hu] at hal
  linarith [dist_triangle (p t) (p u) (q (σ t))]

private theorem exists_displacement_alignment_of_j1Dist_lt {T : ℝ} {E : Type*} [MetricSpace E]
    (hT : 0 ≤ T) {p q : D T E} {δ : ℝ} (h : j1Dist p q < δ) :
    ∃ κ : TimeChange T, (∀ t, dist (κ t) t ≤ δ) ∧
      (∀ t, dist (p t) (q (κ t)) ≤ δ) := by
  let cost (σ : TimeChange T) : ℝ :=
    max (⨆ t, |(σ t : ℝ) - t|) (⨆ t, dist (p t) (q (σ t)))
  obtain ⟨κ,hκ⟩ := exists_lt_of_ciInf_lt (f := cost) h
  have hm : BddAbove (Set.range fun t : Set.Icc (0 : ℝ) T => |(κ t : ℝ) - t|) := by
    refine ⟨T, ?_⟩
    rintro _ ⟨t,rfl⟩
    exact TimeChange.abs_sub_le κ hT t
  refine ⟨κ,fun t => ?_,fun t => ?_⟩
  · change |(κ t : ℝ) - t| ≤ δ
    exact ((le_ciSup hm t).trans (le_max_left _ _)).trans hκ.le
  · exact ((le_ciSup (bddAbove_range_dist p q κ) t).trans (le_max_right _ _)).trans hκ.le

theorem compactJ1LogMetric_topology {T : ℝ} {E : Type*} [MetricSpace E] (hT : 0 ≤ T) :
    (compactJ1LogMetric (E := E) hT).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (D T E)) := by
  let old : MetricSpace (D T E) := inferInstance
  let new : MetricSpace (D T E) := compactJ1LogMetric hT
  apply le_antisymm
  · apply continuous_id_iff_le.mp
    apply (@continuous_iff_continuousAt _ _ new.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      old.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace id).mpr
    intro p
    apply (@Metric.continuousAt_iff (D T E) (D T E) new.toPseudoMetricSpace
      old.toPseudoMetricSpace id p).2
    intro ε hε
    refine ⟨ε,hε,fun q hq => ?_⟩
    exact (j1Dist_le_compactJ1LogDist hT q p).trans_lt hq
  · apply continuous_id_iff_le.mp
    apply (@continuous_iff_continuousAt _ _ old.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      new.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace id).mpr
    intro p
    apply (@Metric.continuousAt_iff (D T E) (D T E) old.toPseudoMetricSpace
      new.toPseudoMetricSpace id p).2
    intro ε hε
    by_cases hpos : 0 < T
    · obtain ⟨δ,hδ,h⟩ := exists_logBudget_of_small_displacement hpos p (half_pos hε)
      refine ⟨δ,hδ,fun q hq => ?_⟩
      have hqp : j1Dist q p < δ := hq
      have hpq : j1Dist p q < δ := by
        have hswap := @dist_comm (D T E) old.toPseudoMetricSpace p q
        change j1Dist p q = j1Dist q p at hswap
        exact hswap.symm ▸ hqp
      obtain ⟨κ,hm,hs⟩ := exists_displacement_alignment_of_j1Dist_lt hT hpq
      exact ((h q κ hm hs).symm.logDist_le).trans_lt (by linarith)
    · have hzero : T = 0 := le_antisymm (le_of_not_gt hpos) hT
      refine ⟨ε,hε,fun q hq => ?_⟩
      have hs : Subsingleton (Set.Icc (0 : ℝ) T) := ⟨fun x y => Subtype.ext (by
        linarith [x.property.1,x.property.2,y.property.1,y.property.2])⟩
      have hbase : CompactJ1LogBudget q p (j1Dist q p) := by
        have ha : 0 ≤ j1Dist q p := @dist_nonneg (D T E) old.toPseudoMetricSpace q p
        refine ⟨ha,OrderIso.refl _,fun t => by simpa using ha,?_ ,?_⟩
        · intro x y _
          rw [hs.elim x y]
          simp
        · intro t
          apply le_of_not_gt
          intro hbad
          simp only [OrderIso.refl_apply] at hbad
          let r := (j1Dist q p + dist (q t) (p t)) / 2
          have hr : j1Dist q p < r := by dsimp [r]; linarith
          obtain ⟨η,_,hη⟩ := exists_displacement_alignment_of_j1Dist_lt hT hr
          have h := hη t
          rw [hs.elim (η t) t] at h
          dsimp [r] at h
          linarith
      exact hbase.logDist_le.trans_lt hq

end Rhone.MarkovChain
