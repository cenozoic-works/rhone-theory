/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.External.RandomTrees.Skorokhod.Basic
public import Rhone.Probability.Skorokhod.FiniteTimeAlignment
import Mathlib.Tactic.FinCases

/-! # Restriction at continuity times in the compact Skorokhod metric -/

public section

namespace Rhone.MarkovChain

open Filter Topology
open External.RandomTrees.Skorokhod

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
@[expose]
def liftSkorokhodTime {T U : ℝ} (h : T ≤ U) (t : Set.Icc (0 : ℝ) T) :
    Set.Icc (0 : ℝ) U :=
  ⟨t, t.property.1, t.property.2.trans h⟩

private theorem continuous_liftSkorokhodTime {T U : ℝ} (h : T ≤ U) :
    Continuous (liftSkorokhodTime h) :=
  continuous_subtype_val.subtype_mk _

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
noncomputable def skorokhodHorizonRestrict {T U : ℝ} (h : T ≤ U) {S : Type*}
    [TopologicalSpace S] (f : D U S) : D T S := by
  refine ⟨f ∘ liftSkorokhodTime h, ?_⟩
  constructor
  · intro t
    apply ((External.RandomTrees.Skorokhod.isCadlag f).isRightContinuous
      (liftSkorokhodTime h t)).comp
    · exact (continuous_liftSkorokhodTime h).continuousWithinAt
    · exact fun _ hlt => hlt
  · intro t
    obtain ⟨x, hx⟩ := (External.RandomTrees.Skorokhod.isCadlag f).tendsto_nhdsLT
      (liftSkorokhodTime h t)
    refine ⟨x, hx.comp (tendsto_nhdsWithin_iff.mpr ?_)⟩
    have hm : ∀ᶠ s in 𝓝[<] t, s ∈ Set.Iio t := self_mem_nhdsWithin
    exact ⟨(continuous_liftSkorokhodTime h).continuousWithinAt, hm.mono fun _ hlt => hlt⟩

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem skorokhodHorizonRestrict_apply {T U : ℝ} (h : T ≤ U) {S : Type*}
    [TopologicalSpace S] (f : D U S) (t : Set.Icc (0 : ℝ) T) :
    skorokhodHorizonRestrict h f t = f (liftSkorokhodTime h t) := by
  unfold skorokhodHorizonRestrict
  rfl

private def cutTimeChange {T U : ℝ} (h : T ≤ U) (hT : 0 ≤ T) (σ : TimeChange U)
    (hfix : σ ⟨T, hT, h⟩ = ⟨T, hT, h⟩) : TimeChange T where
  toFun t := ⟨σ (liftSkorokhodTime h t), (σ (liftSkorokhodTime h t)).property.1, by
    have ht : liftSkorokhodTime h t ≤ ⟨T, hT, h⟩ := t.property.2
    have hh := σ.monotone ht
    rw [hfix] at hh
    exact hh⟩
  invFun t := ⟨σ.symm (liftSkorokhodTime h t), (σ.symm (liftSkorokhodTime h t)).property.1, by
    have ht : liftSkorokhodTime h t ≤ ⟨T, hT, h⟩ := t.property.2
    have hh : σ.symm ⟨T, hT, h⟩ = ⟨T, hT, h⟩ := (σ.symm_apply_eq.mpr hfix.symm)
    have hh' := σ.symm.monotone ht
    rw [hh] at hh'
    exact hh'⟩
  left_inv t := by
    apply Subtype.ext
    exact congrArg (fun z : Set.Icc (0 : ℝ) U => (z : ℝ))
      (σ.symm_apply_apply (liftSkorokhodTime h t))
  right_inv t := by
    apply Subtype.ext
    exact congrArg (fun z : Set.Icc (0 : ℝ) U => (z : ℝ))
      (σ.apply_symm_apply (liftSkorokhodTime h t))
  map_rel_iff' := σ.le_iff_le

private theorem lift_cutTimeChange {T U : ℝ} (h : T ≤ U) (hT : 0 ≤ T) (σ : TimeChange U)
    (hfix : σ ⟨T, hT, h⟩ = ⟨T, hT, h⟩) (t : Set.Icc (0 : ℝ) T) :
    liftSkorokhodTime h (cutTimeChange h hT σ hfix t) = σ (liftSkorokhodTime h t) :=
  Subtype.ext rfl

theorem exists_timeChange_fix_to {s v w U ε : ℝ}
    (hs : 0 < s) (hsv : s < v) (hsw : s < w) (hv : v < U) (hw : w < U)
    (hε : |w - v| ≤ ε) :
    ∃ σ : TimeChange U,
      σ ⟨v, hs.le.trans hsv.le, hv.le⟩ = ⟨w, hs.le.trans hsw.le, hw.le⟩ ∧
      (∀ t : Set.Icc (0 : ℝ) U, (t : ℝ) ≤ s → σ t = t) ∧
      ∀ t : Set.Icc (0 : ℝ) U, |(σ t : ℝ) - t| ≤ ε := by
  let hU := hs.le.trans (hsv.le.trans hv.le)
  let a : Fin 4 → Set.Icc (0 : ℝ) U :=
    ![⟨0, le_rfl, hU⟩, ⟨s, hs.le, hsv.le.trans hv.le⟩,
      ⟨v, hs.le.trans hsv.le, hv.le⟩, ⟨U, hU, le_rfl⟩]
  let b : Fin 4 → Set.Icc (0 : ℝ) U :=
    ![⟨0, le_rfl, hU⟩, ⟨s, hs.le, hsv.le.trans hv.le⟩,
      ⟨w, hs.le.trans hsw.le, hw.le⟩, ⟨U, hU, le_rfl⟩]
  have ha : StrictMono a := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact hs
    · exact hsv
    · exact hv
  have hb : StrictMono b := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact hs
    · exact hsw
    · exact hw
  have he : 0 ≤ ε := (abs_nonneg _).trans hε
  obtain ⟨σ, heq, hseg, hmove⟩ := exists_affine_interval_alignment a b ha hb
    rfl rfl rfl rfl (ε := ε) (by
      intro i
      fin_cases i
      · simpa [a, b]
      · simpa [a, b]
      · exact hε
      · simpa [a, b])
  refine ⟨σ, heq 2, ?_, hmove⟩
  intro t ht
  apply Subtype.ext
  have heq' := hseg 0 t t.property.1 ht
  change (σ t : ℝ) = affineTime 0 s 0 s t at heq'
  rw [heq']
  simp [affineTime, hs.ne']

theorem j1Dist_le_of_bounds {T : ℝ} (hT : 0 ≤ T) {S : Type*} [MetricSpace S]
    (f g : D T S) (σ : TimeChange T) {e : ℝ}
    (ht : ∀ t : Set.Icc (0 : ℝ) T, |(σ t : ℝ) - t| ≤ e)
    (hv : ∀ t : Set.Icc (0 : ℝ) T, dist (f t) (g (σ t)) ≤ e) :
    dist f g ≤ e := by
  have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
  rw [dist_eq_j1Dist, j1Dist]
  refine (ciInf_le ⟨0, ?_⟩ σ).trans (max_le (ciSup_le ht) (ciSup_le hv))
  rintro _ ⟨τ, rfl⟩
  have hval := le_ciSup (bddAbove_range_dist f g τ) (⟨0, le_rfl, hT⟩ : Set.Icc (0 : ℝ) T)
  exact (dist_nonneg.trans hval).trans (le_max_right _ _)

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem continuousAt_skorokhodHorizonRestrict {T U : ℝ} (hT : 0 < T) (hTU : T < U)
    {S : Type*} [MetricSpace S] {f : D U S}
    (hf : ContinuousAt (fun t : Set.Icc (0 : ℝ) U => f t) ⟨T, hT.le, hTU.le⟩) :
    ContinuousAt (skorokhodHorizonRestrict hTU.le) f := by
  let tCut : Set.Icc (0 : ℝ) U := ⟨T, hT.le, hTU.le⟩
  let F := skorokhodHorizonRestrict (S := S) hTU.le
  obtain ⟨σ, hmove, hvalue⟩ := tendsto_iff_exists_timeChange.mp
    (tendsto_id : Tendsto (id : D U S → D U S) (𝓝 f) (𝓝 f))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨η, hη, hclose⟩ := Metric.continuousAt_iff.mp hf (ε / 4) (by positivity)
  let d := min (T / 4) (min (η / 4) (ε / 8))
  have hd : 0 < d := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hdT : d ≤ T / 4 := min_le_left _ _
  have hdη : d ≤ η / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hdε : d ≤ ε / 8 := (min_le_right _ _).trans (min_le_right _ _)
  let s := T - 2 * d
  have hs : 0 < s := by dsimp [s]; linarith
  have hsT : s < T := by dsimp [s]; linarith
  filter_upwards [hmove.eventually_lt_const hd, hvalue.eventually_lt_const
    (show 0 < ε / 4 by positivity)] with g hgtime hgvalue
  have hm (t : Set.Icc (0 : ℝ) U) : |(σ g t : ℝ) - t| ≤ d := by
    have hb : BddAbove (Set.range fun t : Set.Icc (0 : ℝ) U => |(σ g t : ℝ) - t|) :=
      ⟨U, by rintro _ ⟨t, rfl⟩; exact TimeChange.abs_sub_le _ (hT.le.trans hTU.le) t⟩
    exact (le_ciSup hb t).trans hgtime.le
  have hv (t : Set.Icc (0 : ℝ) U) : dist (g (σ g t)) (f t) ≤ ε / 4 := by
    have hb : BddAbove (Set.range fun t : Set.Icc (0 : ℝ) U => dist (g (σ g t)) (f t)) := by
      simpa only [dist_comm] using bddAbove_range_dist f g (σ g)
    exact (le_ciSup hb t).trans hgvalue.le
  let q := (σ g).symm tCut
  have hqmove : |(q : ℝ) - T| ≤ d := by
    simpa only [abs_sub_comm, q, OrderIso.apply_symm_apply] using hm q
  have hsq : s < (q : ℝ) := by
    have hb := (abs_le.mp hqmove).1
    dsimp [s]
    linarith
  have hqU : (q : ℝ) < U := by
    have ht : tCut < ⟨U, hT.le.trans hTU.le, le_rfl⟩ := hTU
    have he := (σ g).symm.strictMono ht
    rwa [TimeChange.apply_top (σ g).symm (hT.le.trans hTU.le)] at he
  obtain ⟨τ, hτ, hτid, hτmove⟩ := exists_timeChange_fix_to hs hsT hsq hTU hqU hqmove
  have hfix : (τ.trans (σ g)) tCut = tCut := by
    change σ g (τ tCut) = tCut
    rw [hτ]
    exact (σ g).apply_symm_apply tCut
  let ζ := cutTimeChange hTU.le hT.le (τ.trans (σ g)) hfix
  have hζ (t : Set.Icc (0 : ℝ) T) :
      liftSkorokhodTime hTU.le (ζ t) = σ g (τ (liftSkorokhodTime hTU.le t)) :=
    lift_cutTimeChange hTU.le hT.le (τ.trans (σ g)) hfix t
  have hbound1 (t : Set.Icc (0 : ℝ) T) : |(ζ t : ℝ) - t| ≤ 3 * ε / 4 := by
    let v := liftSkorokhodTime hTU.le t
    have he : (ζ t : ℝ) = σ g (τ v) := congrArg Subtype.val (hζ t)
    rw [he]
    calc
      |(σ g (τ v) : ℝ) - (t : ℝ)| ≤
        |(σ g (τ v) : ℝ) - (τ v : ℝ)| + |(τ v : ℝ) - (v : ℝ)| := abs_sub_le _ _ _
      _ ≤ 3 * ε / 4 := by linarith [hm (τ v), hτmove v]
  have hbound2 (t : Set.Icc (0 : ℝ) T) : dist (F f t) (F g (ζ t)) ≤ 3 * ε / 4 := by
    let v := liftSkorokhodTime hTU.le t
    change dist (skorokhodHorizonRestrict hTU.le f t)
      (skorokhodHorizonRestrict hTU.le g (ζ t)) ≤ _
    rw [skorokhodHorizonRestrict_apply, skorokhodHorizonRestrict_apply, hζ]
    change dist (f v) (g (σ g (τ v))) ≤ _
    have hfv : dist (f v) (f (τ v)) ≤ ε / 2 := by
      rcases le_or_gt (v : ℝ) s with h | h
      · rw [hτid v h, dist_self]
        positivity
      · have hvt : (v : ℝ) ≤ T := t.property.2
        have hnear : dist v tCut < η := by
          change |(v : ℝ) - T| < η
          rw [abs_of_nonpos (sub_nonpos.mpr hvt)]
          dsimp [s] at h
          linarith
        have hτnear : dist (τ v) tCut < η := by
          calc
            dist (τ v) tCut ≤ dist (τ v) v + dist v tCut := dist_triangle _ _ _
            _ < η := by
              change |(τ v : ℝ) - v| + |(v : ℝ) - T| < η
              rw [abs_of_nonpos (sub_nonpos.mpr hvt)]
              dsimp [s] at h
              linarith [hτmove v]
        calc
          dist (f v) (f (τ v)) ≤ dist (f v) (f tCut) + dist (f tCut) (f (τ v)) :=
            dist_triangle _ _ _
          _ ≤ ε / 2 := by
            rw [dist_comm (f tCut)]
            linarith [hclose hnear, hclose hτnear]
    calc
      dist (f v) (g (σ g (τ v))) ≤ dist (f v) (f (τ v)) + dist (f (τ v)) (g (σ g (τ v))) :=
        dist_triangle _ _ _
      _ ≤ 3 * ε / 4 := by linarith [hfv, dist_comm (f (τ v)) (g (σ g (τ v))), hv (τ v)]
  change dist (F g) (F f) < ε
  rw [dist_comm]
  exact (j1Dist_le_of_bounds hT.le (F f) (F g) ζ hbound1 hbound2).trans_lt (by linarith)

end Rhone.MarkovChain
