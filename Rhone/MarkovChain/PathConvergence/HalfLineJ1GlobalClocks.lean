/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.PathConvergence.HalfLineJ1LimitGluing

/-! # Coherent half-line time changes for local J1 sequences -/

@[expose] public section

namespace Rhone.MarkovChain
open External.RandomTrees.Skorokhod Filter Topology
open scoped NNReal

abbrev HalfLineTimeChange := ℝ≥0 ≃o ℝ≥0

private noncomputable def extendHalfLineClockFun {T : ℝ} (σ : TimeChange T) (t : ℝ≥0) : ℝ≥0 :=
  if ht : (t : ℝ) ≤ T then HalfLineCadlag.timeFromCompact (σ ⟨t,t.property,ht⟩) else t

private theorem extendHalfLineClockFun_left {T : ℝ} (σ : TimeChange T) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ T) :
    extendHalfLineClockFun σ t = HalfLineCadlag.timeFromCompact (σ ⟨t,t.property,ht⟩) :=
  dite_eq_left ht

private theorem extendHalfLineClockFun_right {T : ℝ} (σ : TimeChange T) {t : ℝ≥0}
    (ht : T < (t : ℝ)) : extendHalfLineClockFun σ t = t := dite_eq_right ht.not_ge

private theorem extendHalfLineClockFun_strictMono {T : ℝ} (σ : TimeChange T) :
    StrictMono (extendHalfLineClockFun σ) := by
  intro s t hst
  have hreal : (s : ℝ) < t := hst
  rcases le_or_gt (t : ℝ) T with hle | hgt
  · rw [extendHalfLineClockFun_left σ (hreal.le.trans hle),extendHalfLineClockFun_left σ hle]
    exact σ.strictMono hreal
  · rw [extendHalfLineClockFun_right σ hgt]
    rcases le_or_gt (s : ℝ) T with hle | hgt'
    · rw [extendHalfLineClockFun_left σ hle]
      exact (σ ⟨s,s.property,hle⟩).property.2.trans_lt hgt
    · rw [extendHalfLineClockFun_right σ hgt']
      exact hst

private theorem extendHalfLineClockFun_inverse {T : ℝ} (σ : TimeChange T) :
    Function.LeftInverse (extendHalfLineClockFun σ.symm) (extendHalfLineClockFun σ) := by
  intro t
  rcases le_or_gt (t : ℝ) T with ht | ht
  · rw [extendHalfLineClockFun_left σ ht,
      extendHalfLineClockFun_left σ.symm (t := HalfLineCadlag.timeFromCompact (σ ⟨t,t.property,ht⟩)) (σ ⟨t,t.property,ht⟩).property.2]
    exact congrArg HalfLineCadlag.timeFromCompact (σ.symm_apply_apply ⟨t,t.property,ht⟩)
  · rw [extendHalfLineClockFun_right σ ht,extendHalfLineClockFun_right σ.symm ht]

private noncomputable def extendHalfLineClock {T : ℝ} (σ : TimeChange T) : HalfLineTimeChange where
  toFun := extendHalfLineClockFun σ
  invFun := extendHalfLineClockFun σ.symm
  left_inv := extendHalfLineClockFun_inverse σ
  right_inv := extendHalfLineClockFun_inverse σ.symm
  map_rel_iff' := (extendHalfLineClockFun_strictMono σ).le_iff_le

private theorem extendHalfLineClock_apply_le {T : ℝ} (σ : TimeChange T) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ T) :
    extendHalfLineClock σ t = HalfLineCadlag.timeFromCompact (σ ⟨t,t.property,ht⟩) :=
  extendHalfLineClockFun_left σ ht

private theorem extendHalfLineClock_apply_gt {T : ℝ} (σ : TimeChange T) {t : ℝ≥0}
    (ht : T < (t : ℝ)) : extendHalfLineClock σ t = t := extendHalfLineClockFun_right σ ht

theorem exists_halfLineTimeChange_extending {T : ℝ} (σ : TimeChange T) :
    ∃ κ : HalfLineTimeChange,
      (∀ (t : ℝ≥0) (ht : (t : ℝ) ≤ T),
        κ t = HalfLineCadlag.timeFromCompact (σ ⟨t,t.property,ht⟩)) ∧
      (∀ t : ℝ≥0, T < (t : ℝ) → κ t = t) :=
  ⟨extendHalfLineClock σ,fun _ ht => extendHalfLineClock_apply_le σ ht,
    fun _ ht => extendHalfLineClock_apply_gt σ ht⟩

theorem HalfLineTimeChange.apply_zero (σ : HalfLineTimeChange) : σ 0 = 0 :=
  σ.map_bot

theorem exists_alignment_on_horizon_of_tendsto_averagedHalfLine
    {E I : Type*} [MetricSpace E] {l : Filter I} [l.IsCountablyGenerated]
    {f : I → HalfLineCadlag E} {g : HalfLineCadlag E}
    (h : Tendsto f l (@nhds _ (averagedHalfLineTopology E) g))
    (H : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ σ : HalfLineTimeChange, ∀ t : ℝ≥0, (t : ℝ) ≤ H →
      dist (σ t) t < ε ∧ dist ((f i).val (σ t)) (g.val t) < ε := by
  let a := max H 0
  let bad : Set ℝ := (fun t : ℝ≥0 => (t : ℝ)) '' {t | ¬ ContinuousAt g.val t}
  have hb : bad.Countable :=
    (countable_not_continuousAt_of_rightContinuous g.property.isRightContinuous).image _
  obtain ⟨S,hS,hgood⟩ : ∃ S ∈ Set.Ioo a (a+1), S ∉ bad := by
    by_contra! hn
    have he := Cardinal.Real.Ioo_countable_iff.mp (hb.mono hn)
    linarith
  have hSpos : 0 < S := (le_max_right H 0).trans_lt hS.1
  have hgc : ContinuousAt g.val ⟨S,hSpos.le⟩ := by
    by_contra hn
    exact hgood ⟨⟨S,hSpos.le⟩,hn,rfl⟩
  obtain ⟨κ,hm,hs⟩ := tendsto_iff_exists_timeChange.mp
    (tendsto_compactCut_of_averagedHalfLine h hSpos hgc)
  filter_upwards [hm.eventually_lt_const hε,hs.eventually_lt_const hε] with i hi hj
  refine ⟨extendHalfLineClock (κ i),fun t ht => ?_⟩
  have htS : (t : ℝ) ≤ S := ht.trans ((le_max_left H 0).trans hS.1.le)
  let s : Set.Icc (0 : ℝ) S := ⟨t,t.property,htS⟩
  rw [extendHalfLineClock_apply_le _ htS]
  constructor
  · change |(κ i s : ℝ) - s| < ε
    have hbd : BddAbove (Set.range fun x : Set.Icc (0 : ℝ) S => |(κ i x : ℝ) - x|) :=
      ⟨S,by rintro _ ⟨x,rfl⟩; exact TimeChange.abs_sub_le _ hSpos.le x⟩
    exact (le_ciSup hbd s).trans_lt hi
  · change dist ((f i).restrict S (κ i s)) (g.restrict S s) < ε
    have hbd : BddAbove (Set.range fun x : Set.Icc (0 : ℝ) S =>
        dist ((f i).restrict S (κ i x)) (g.restrict S x)) := by
      simp_rw [dist_comm ((f i).restrict S (κ i _))]
      exact bddAbove_range_dist (g.restrict S) ((f i).restrict S) (κ i)
    exact (le_ciSup hbd s).trans_lt hj

def HalfLineJ1GlobalClockAlignment {E : Type*} [MetricSpace E]
    (f : ℕ → HalfLineCadlag E) (g : HalfLineCadlag E)
    (σ : ℕ → HalfLineTimeChange) : Prop :=
  ∀ H ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ℝ≥0, (t : ℝ) ≤ H →
    dist (σ n t) t < ε ∧ dist ((f n).val (σ n t)) (g.val t) < ε

theorem exists_globalAlignment_of_tendsto_averagedHalfLine
    {E : Type*} [MetricSpace E] {f : ℕ → HalfLineCadlag E} {g : HalfLineCadlag E}
    (h : Tendsto f atTop (@nhds _ (averagedHalfLineTopology E) g)) :
    ∃ σ : ℕ → HalfLineTimeChange, HalfLineJ1GlobalClockAlignment f g σ := by
  classical
  have hex (m : ℕ) :
      ∃ N : ℕ, ∀ n ≥ N, ∃ κ : HalfLineTimeChange, ∀ t : ℝ≥0, (t : ℝ) ≤ windowEnd m →
        dist (κ t) t < 1 / windowEnd m ∧ dist ((f n).val (κ t)) (g.val t) < 1 / windowEnd m :=
    eventually_atTop.mp (exists_alignment_on_horizon_of_tendsto_averagedHalfLine h (windowEnd m)
      (one_div_pos.mpr (windowEnd_pos m)))
  choose N hN using hex
  let k (n : ℕ) := Nat.findGreatest (fun m => N m ≤ n) n
  let σ (n : ℕ) : HalfLineTimeChange :=
    if hn : N (k n) ≤ n then (hN (k n) n hn).choose else OrderIso.refl _
  refine ⟨σ,fun H ε hε => ?_⟩
  obtain ⟨m₁,hm₁⟩ := exists_nat_gt H
  obtain ⟨m₂,hm₂⟩ := exists_nat_one_div_lt hε
  let m := max m₁ m₂
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop (N m)] with n hnm hnN
  have hk : m ≤ k n := Nat.le_findGreatest hnm hnN
  have hkn : N (k n) ≤ n := Nat.findGreatest_spec (P := fun j => N j ≤ n) hnm hnN
  have hm₁k : (m₁ : ℝ) ≤ k n := by exact_mod_cast (le_max_left m₁ m₂).trans hk
  have hm₂k : (m₂ : ℝ) ≤ k n := by exact_mod_cast (le_max_right m₁ m₂).trans hk
  have hH : H ≤ windowEnd (k n) := by unfold windowEnd; linarith
  have hbound : 1 / windowEnd (k n) < ε :=
    (one_div_le_one_div_of_le (by positivity : 0 < (m₂ : ℝ)+1)
      (by unfold windowEnd; linarith)).trans_lt hm₂
  intro t ht
  have hσ := (hN (k n) n hkn).choose_spec t (ht.trans hH)
  rw [show σ n = (hN (k n) n hkn).choose by exact dite_eq_left hkn]
  exact ⟨hσ.1.trans hbound,hσ.2.trans hbound⟩

private def cutGlobalClock {T : ℝ} (hT : 0 ≤ T) (σ : HalfLineTimeChange)
    (hfix : σ ⟨T,hT⟩ = ⟨T,hT⟩) : TimeChange T where
  toFun x := ⟨σ (HalfLineCadlag.timeFromCompact x),
    (σ (HalfLineCadlag.timeFromCompact x)).property,by
      have h := σ.monotone (show HalfLineCadlag.timeFromCompact x ≤ ⟨T,hT⟩ from x.property.2)
      rwa [hfix] at h⟩
  invFun x := ⟨σ.symm (HalfLineCadlag.timeFromCompact x),
    (σ.symm (HalfLineCadlag.timeFromCompact x)).property,by
      have h := σ.symm.monotone (show HalfLineCadlag.timeFromCompact x ≤ ⟨T,hT⟩ from x.property.2)
      have h' : σ.symm ⟨T,hT⟩ = ⟨T,hT⟩ := σ.symm_apply_eq.mpr hfix.symm
      rwa [h'] at h⟩
  left_inv x := by
    apply Subtype.ext
    exact congrArg (fun z : ℝ≥0 => (z : ℝ)) (σ.symm_apply_apply (HalfLineCadlag.timeFromCompact x))
  right_inv x := by
    apply Subtype.ext
    exact congrArg (fun z : ℝ≥0 => (z : ℝ)) (σ.apply_symm_apply (HalfLineCadlag.timeFromCompact x))
  map_rel_iff' := σ.le_iff_le

private theorem cutGlobalClock_toHalfLine {T : ℝ} (hT : 0 ≤ T) (σ : HalfLineTimeChange)
    (hfix : σ ⟨T,hT⟩ = ⟨T,hT⟩) (x : Set.Icc 0 T) :
    HalfLineCadlag.timeFromCompact (cutGlobalClock hT σ hfix x) =
      σ (HalfLineCadlag.timeFromCompact x) := Subtype.ext rfl

theorem tendsto_averagedHalfLine_of_globalAlignment
    {E : Type*} [MetricSpace E] {f : ℕ → HalfLineCadlag E} {g : HalfLineCadlag E}
    {σ : ℕ → HalfLineTimeChange} (h : HalfLineJ1GlobalClockAlignment f g σ) :
    Tendsto f atTop (@nhds _ (averagedHalfLineTopology E) g) := by
  apply averagedHalfLine_iff_compact_continuityCuts.mpr
  intro T hT hg
  let t₀ : ℝ≥0 := ⟨T,hT.le⟩
  let U : ℝ := T+1
  let u : ℝ≥0 := ⟨U,by dsimp [U]; positivity⟩
  have htU : T < U := by dsimp [U]; linarith
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨η,hη,hclose⟩ := Metric.continuousAt_iff.mp hg (ε / 4) (by positivity)
  let d := min (T/4) (min (η/4) (min (ε/8) (1/4)))
  have hd : 0 < d := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  have hdT : d ≤ T/4 := min_le_left _ _
  have hdη : d ≤ η/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hdε : d ≤ ε/8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd1 : d ≤ 1/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let s := T - 2*d
  have hs : 0 < s := by dsimp [s]; linarith
  have hst : s < T := by dsimp [s]; linarith
  filter_upwards [h U d hd] with n hn
  have hvU : (σ n).symm t₀ < u := by
    have hh := (hn u le_rfl).1
    change |(σ n u : ℝ) - U| < d at hh
    have htu' : t₀ < σ n u := by
      change T < (σ n u : ℝ)
      have h := (abs_lt.mp hh).1
      dsimp [U] at h
      linarith
    exact (σ n).symm_apply_lt.mpr htu'
  let v := (σ n).symm t₀
  have hvfix : σ n v = t₀ := (σ n).apply_symm_apply t₀
  have hU' : (v : ℝ) < U := hvU
  have hdelta : |(v : ℝ)-T| ≤ d := by
    have hh := (hn v hU'.le).1
    rw [hvfix,dist_comm] at hh
    exact hh.le
  have hsv : s < (v : ℝ) := by
    have hh := (abs_le.mp hdelta).1
    dsimp [s]
    linarith
  obtain ⟨θ,hθ,hθid,hθmove⟩ := exists_timeChange_fix_to hs hst hsv htU hU' hdelta
  let F := extendHalfLineClock θ
  have hF : F t₀ = v := by
    rw [extendHalfLineClock_apply_le _ htU.le]
    apply Subtype.ext
    exact congrArg (fun x : Set.Icc (0 : ℝ) U => (x : ℝ)) hθ
  let κ := F.trans (σ n)
  have hκ : κ t₀ = t₀ := by
    change σ n (F t₀) = t₀
    rw [hF,hvfix]
  let κ' := cutGlobalClock hT.le κ hκ
  rw [dist_comm]
  refine (j1Dist_le_of_bounds hT.le (g.restrict T) ((f n).restrict T) κ' ?_ ?_).trans_lt
    (show 3*ε/4 < ε by linarith)
  · intro w
    let t := HalfLineCadlag.timeFromCompact w
    have ht : (t : ℝ) ≤ U := w.property.2.trans htU.le
    have htF : (F t : ℝ) ≤ U := by
      rw [show F t = _ from extendHalfLineClock_apply_le θ ht]
      exact (θ ⟨t,t.property,ht⟩).property.2
    have hmove : dist (F t) t ≤ d := by
      rw [show F t = _ from extendHalfLineClock_apply_le θ ht]
      exact hθmove ⟨t,t.property,ht⟩
    have he : dist (κ t) t ≤ 2*d := by
      have htri := dist_triangle (σ n (F t)) (F t) t
      change dist (σ n (F t)) t ≤ 2*d
      linarith [(hn (F t) htF).1]
    change dist (HalfLineCadlag.timeFromCompact (κ' w)) t ≤ 3*ε/4
    rw [cutGlobalClock_toHalfLine]
    linarith
  · intro w
    let t := HalfLineCadlag.timeFromCompact w
    have ht : (t : ℝ) ≤ U := w.property.2.trans htU.le
    have hf_eq : F t = HalfLineCadlag.timeFromCompact (θ ⟨t,t.property,ht⟩) :=
      extendHalfLineClock_apply_le θ ht
    have htF : (F t : ℝ) ≤ U := hf_eq ▸ (θ ⟨t,t.property,ht⟩).property.2
    have he := (hn (F t) htF).2
    change dist (g.val t) ((f n).val (HalfLineCadlag.timeFromCompact (κ' w))) ≤ 3*ε/4
    rw [cutGlobalClock_toHalfLine]
    change dist (g.val t) ((f n).val (σ n (F t))) ≤ 3*ε/4
    by_cases ht' : (t : ℝ) ≤ s
    · have hh : F t = t := by rw [hf_eq,hθid _ ht']; rfl
      rw [hh] at he ⊢
      rw [dist_comm]
      linarith
    · have hnear : dist t t₀ < η := by
        change |(t : ℝ)-T| < η
        have htL : s < (t : ℝ) := lt_of_not_ge ht'
        have htR : (t : ℝ) ≤ T := w.property.2
        rw [abs_of_nonpos (sub_nonpos.mpr htR)]
        dsimp [s] at htL
        linarith
      have hnear' : dist (F t) t₀ < η := by
        have hmove : dist (F t) t ≤ d := by
          rw [hf_eq]
          exact hθmove ⟨t,t.property,ht⟩
        have hh : dist t t₀ ≤ 2*d := by
          change |(t : ℝ)-T| ≤ 2*d
          have htL : s < (t : ℝ) := lt_of_not_ge ht'
          have htR : (t : ℝ) ≤ T := w.property.2
          rw [abs_of_nonpos (sub_nonpos.mpr htR)]
          dsimp [s] at htL
          linarith
        linarith [dist_triangle (F t) t t₀]
      have htri := dist_triangle4 (g.val t) (g.val t₀) (g.val (F t)) ((f n).val (σ n (F t)))
      rw [dist_comm (g.val t₀) (g.val (F t)),
        dist_comm (g.val (F t)) ((f n).val (σ n (F t)))] at htri
      linarith [hclose hnear,hclose hnear']

theorem averagedHalfLine_tendsto_iff_globalClockAlignment
    {E : Type*} [MetricSpace E] {f : ℕ → HalfLineCadlag E} {g : HalfLineCadlag E} :
    Tendsto f atTop (@nhds _ (averagedHalfLineTopology E) g) ↔
      ∃ σ : ℕ → HalfLineTimeChange, HalfLineJ1GlobalClockAlignment f g σ :=
  ⟨exists_globalAlignment_of_tendsto_averagedHalfLine,
    fun ⟨_,h⟩ => tendsto_averagedHalfLine_of_globalAlignment h⟩

theorem HalfLineTimeChange.continuous_toFun (σ : HalfLineTimeChange) : Continuous σ :=
  OrderIso.continuous σ

theorem halfLineJ1GlobalClockAlignment_iff_uniformlyOn_compacts
    {E : Type*} [MetricSpace E] {f : ℕ → HalfLineCadlag E} {g : HalfLineCadlag E}
    {σ : ℕ → HalfLineTimeChange} :
    HalfLineJ1GlobalClockAlignment f g σ ↔
      ∀ K : Set ℝ≥0, IsCompact K →
        TendstoUniformlyOn (fun n t => σ n t) id atTop K ∧
        TendstoUniformlyOn (fun n t => (f n).val (σ n t)) g.val atTop K := by
  constructor
  · intro h K hk
    obtain ⟨H,hH⟩ := hk.bddAbove
    constructor
    · apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [h H ε hε] with n hn t ht
      rw [id_eq,dist_comm]
      exact (hn t (hH ht)).1
    · apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [h H ε hε] with n hn t ht
      rw [dist_comm]
      exact (hn t (hH ht)).2
  · intro h H ε hε
    let a : ℝ≥0 := ⟨max 0 H,le_max_left _ _⟩
    obtain ⟨hs,hf⟩ := h (Set.Icc 0 a) isCompact_Icc
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hs ε hε,
      Metric.tendstoUniformlyOn_iff.mp hf ε hε] with n hn₁ hn₂ t ht
    have ht' : t ∈ Set.Icc 0 a := ⟨t.property,ht.trans (le_max_right _ _)⟩
    exact ⟨by rw [dist_comm]; exact hn₁ t ht',by rw [dist_comm]; exact hn₂ t ht'⟩

end Rhone.MarkovChain
