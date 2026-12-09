/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpProcesses.FiniteJumpHoldPath
public import Rhone.MarkovChain.PathConvergence.JointHorizonPath
public import Rhone.MarkovChain.JumpProcesses.RelabelPathLaw

/-! # Common-clock continuity of capped rate paths -/

@[expose] public section

noncomputable section

namespace Rhone.MarkovChain

open Filter MeasureTheory Topology
open External.RandomTrees.Skorokhod

private theorem tendsto_jumpChain_P_at_positive (n : ℕ)
    {C : ℕ → RateChain (Fin (n + 1))} {R : RateChain (Fin (n + 1))}
    (hQ : Tendsto (fun m => (C m).Q) atTop (𝓝 R.Q))
    (y : Fin (n + 1)) (hy : R.rate y ≠ 0) :
    Tendsto (fun m => (C m).jumpChain.P y) atTop (𝓝 (R.jumpChain.P y)) := by
  have hr : Tendsto (fun m => (C m).rate y) atTop (𝓝 (R.rate y)) :=
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hQ y) y).neg
  apply tendsto_pi_nhds.mpr
  intro z
  have hpos := lt_of_le_of_ne (R.rate_nonneg y) (Ne.symm hy)
  have hne := (hr.eventually_const_lt hpos).mono fun _ h => h.ne'
  have he : (R.jumpChain.P y z) = if y = z then 0 else R.Q y z / R.rate y := by
    simp [RateChain.jumpChain_P, RateChain.jumpMatrix, hy]
  rw [he]
  split_ifs with hz
  · subst z
    apply tendsto_const_nhds.congr'
    filter_upwards [hne] with m hm
    simp [RateChain.jumpChain_P, RateChain.jumpMatrix, hm]
  · apply ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hQ y) z).div hr hy).congr'
    filter_upwards [hne] with m hm
    exact ((C m).jumpChain_P_of_ne hm hz).symm

private theorem tendsto_exponentialHold {a : ℕ → ℝ} {r e : ℝ}
    (ha : Tendsto a atTop (𝓝 r)) (ha0 : ∀ m, 0 ≤ a m) (hr : 0 ≤ r) (he : 0 < e) :
    Tendsto (fun m => exponentialHold (a m) e) atTop (𝓝 (exponentialHold r e)) := by
  by_cases hz : r = 0
  · subst r
    rw [exponentialHold, ite_eq_left rfl, WithTop.tendsto_nhds_top_iff]
    intro t
    let b := max t 0 + 1
    have hb : 0 < b := by dsimp [b]; positivity
    have htb : t < b := (le_max_left t 0).trans_lt (lt_add_one _)
    filter_upwards [ha.eventually_lt_const (div_pos he hb)] with m hm
    by_cases h : a m = 0
    · simp [exponentialHold, h]
    · rw [exponentialHold, ite_eq_right h, WithTop.coe_lt_coe]
      have hp := lt_of_le_of_ne (ha0 m) (Ne.symm h)
      have hmul : a m * b < e := (lt_div_iff₀ hb).mp hm
      exact htb.trans ((lt_div_iff₀ hp).mpr (by rwa [mul_comm]))
  · rw [exponentialHold, ite_eq_right hz]
    refine ((WithTop.continuous_coe.tendsto _).comp (tendsto_const_nhds.div ha hz)).congr' ?_
    filter_upwards [ha.eventually_const_lt (lt_of_le_of_ne hr (Ne.symm hz))] with m hm
    simp [exponentialHold, hm.ne']

private theorem clockArrival_eq_top_of_hold_eq_top (hold : ℕ → WithTop ℝ) {j k : ℕ}
    (hj : j < k) (h : hold j = ⊤) : clockArrival hold k = ⊤ := by
  induction k with
  | zero => exact Nat.not_lt_zero _ hj |>.elim
  | succ k ih =>
    rw [clockArrival]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
    · rw [ih hlt, WithTop.top_add]
    · subst j
      rw [h, WithTop.add_top]

private theorem tendsto_rateJumpClock_arrivals {n : ℕ}
    {C : ℕ → RateChain (Fin (n + 1))} {R : RateChain (Fin (n + 1))}
    (hQ : Tendsto (fun m => (C m).Q) atTop (𝓝 R.Q))
    (u e : ℕ → ℝ) (hu : ∀ k y i, u k ≠ cumulativeMass (R.jumpChain.P y) i)
    (he : ∀ k, 0 < e k) (x : Fin (n + 1)) :
    (∀ k, Tendsto (fun m => clockArrival ((C m).jumpHold u e x) k) atTop
      (𝓝 (clockArrival (R.jumpHold u e x) k))) ∧
    (∀ k, clockArrival (R.jumpHold u e x) k ≠ ⊤ → ∀ᶠ m in atTop, ∀ j ≤ k,
      (C m).jumpChain.categoricalPath u x j = R.jumpChain.categoricalPath u x j) := by
  have hmarks (k : ℕ) (hk : clockArrival (R.jumpHold u e x) k ≠ ⊤) :
      ∀ᶠ m in atTop, ∀ j ≤ k, (C m).jumpChain.categoricalPath u x j =
        R.jumpChain.categoricalPath u x j := by
    apply eventually_cdfSkeleton_prefix_eq_of_prefix u x k _ (fun j _ => hu j _)
    intro j hj
    let y := R.jumpChain.categoricalPath u x j
    have hy : R.rate y ≠ 0 := by
      intro hz
      apply hk (clockArrival_eq_top_of_hold_eq_top _ hj ?_)
      change exponentialHold (R.rate y) (e j) = ⊤
      simp [exponentialHold, hz]
    exact tendsto_cumulativeMass (tendsto_pi_nhds.mp (tendsto_jumpChain_P_at_positive n hQ y hy))
  refine ⟨tendsto_clockArrival ?_ ?_, hmarks⟩
  · exact Eventually.of_forall fun m j =>
      (exponentialHold_pos ((C m).rate_nonneg _) (he j)).le
  · intro j hj
    let y := R.jumpChain.categoricalPath u x j
    have hR : Tendsto (fun m => (C m).rate y) atTop (𝓝 (R.rate y)) :=
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hQ y) y).neg
    apply (tendsto_exponentialHold hR (fun m => (C m).rate_nonneg y) (R.rate_nonneg y)
      (he j)).congr'
    filter_upwards [hmarks j hj] with m hm
    unfold RateChain.jumpHold
    rw [hm j le_rfl]

private theorem ae_tendsto_finiteRateJumpClockPath {n k : ℕ} {S : Type*} [MetricSpace S]
    {T : ℝ} (hT : 0 < T) {C : ℕ → RateChain (Fin (n + 1))} {R : RateChain (Fin (n + 1))}
    (hQ : Tendsto (fun m => (C m).Q) atTop (𝓝 R.Q))
    (x : Fin (n + 1)) (label : Fin (n + 1) → S) :
    ∀ᵐ w ∂jumpClockMeasure, Tendsto (fun m => (C m).finiteJumpClockPath (k := k) hT x label w)
      atTop (𝓝 (R.finiteJumpClockPath (k := k) hT x label w)) := by
  filter_upwards [ae_jumpClockMeasure_inputs (fun y => cumulativeMass (R.jumpChain.P y)),
    R.ae_jumpClockMeasure_arrival_ne x hT] with w ⟨hu, he⟩ hhit
  obtain ⟨hArr, hMark⟩ := tendsto_rateJumpClock_arrivals hQ w.1 w.2 hu he x
  have hpos (j : ℕ) : 0 < R.jumpHold w.1 w.2 x j :=
    exponentialHold_pos (R.rate_nonneg _) (he j)
  apply tendsto_finiteArrivalPath hT
    (fun _ _ hij => clockArrival_mono (fun j => (hpos j).le) (Nat.succ_le_succ hij))
    (fun i => clockArrival_succ_pos hpos i.val)
    (fun _ _ hij htop => clockArrival_strict_before_top hpos (Nat.succ_lt_succ hij) htop)
    (fun i => hhit (i.val + 1)) (fun i => hArr (i.val + 1))
  · exact tendsto_const_nhds
  · intro i hi
    exact tendsto_const_nhds.congr' <| (hMark (i.val + 1)
      (ne_of_lt (hi.trans_le le_top))).mono fun _ hm => congrArg label (hm _ le_rfl).symm

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem tendstoInDistribution_finiteJumpHoldPath_family
    {H A S : Type*} [Countable H] [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {k : ℕ} (T : H → ℝ) (hT : ∀ h, 0 < T h) {C : ℕ → RateChain A} {R : RateChain A}
    (hQ : Tendsto (fun m => (C m).Q) atTop (𝓝 R.Q))
    (x : A) (label : A → S) :
    let : MeasurableSpace (∀ h, D (T h) S) := borel _
    let : BorelSpace (∀ h, D (T h) S) := ⟨rfl⟩
    TendstoInDistribution
      (fun m p h => (C m).finiteJumpHoldPath (k := k) (hT h) label p) atTop
      (fun p h => R.finiteJumpHoldPath (k := k) (hT h) label p)
      (fun m => (C m).jumpHoldLaw x) (R.jumpHoldLaw x) := by
  let W := ∀ h, D (T h) S
  let : MeasurableSpace W := borel _
  let : BorelSpace W := ⟨rfl⟩
  let F (V : RateChain A) (p : (ℕ → A) × (ℕ → ℝ)) (h : H) :=
    V.finiteJumpHoldPath (k := k) (hT h) label p
  have hF (V : RateChain A) : Measurable (F V) := by
    apply measurable_pi_of_mem_finiteMeshPaths T
    · intro h
      let : MeasurableSpace (D (T h) S) := borel _
      let : BorelSpace (D (T h) S) := ⟨rfl⟩
      exact V.measurable_finiteJumpHoldPath (hT h) label
    · exact fun p h => finiteArrivalPath_mem_finiteMeshPaths (hT h) _ _
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_pos_iff.mpr ⟨x⟩).ne'
  let e : Fin (n + 1) ≃ A := (finCongr hn.symm).trans (Fintype.equivFin A).symm
  let K (V : RateChain A) (w : (ℕ → ℝ) × (ℕ → ℝ)) (h : H) :=
    (V.relabel e).finiteJumpClockPath (k := k) (hT h) (e.symm x) (label ∘ e) w
  let f (V : RateChain A) (w : (ℕ → ℝ) × (ℕ → ℝ)) :=
    (fun j => e ((V.relabel e).jumpChain.categoricalPath w.1 (e.symm x) j), w.2)
  have hf (V : RateChain A) : Measurable (f V) := by
    exact (Measurable.of_eval fun j =>
      (Measurable.of_discrete (f := (e : Fin (n + 1) → A))).comp
        ((measurable_pi_apply j).comp ((measurable_cdfSkeleton _ _).comp measurable_fst))).prodMk
      measurable_snd
  have hK (V : RateChain A) : Measurable (K V) := (hF V).comp (hf V)
  have hmap (V : RateChain A) : jumpClockMeasure.map (K V) = (V.jumpHoldLaw x).map (F V) := by
    let g (w : (ℕ → ℝ) × (ℕ → ℝ)) :=
      ((V.relabel e).jumpChain.categoricalPath w.1 (e.symm x), w.2)
    let f' : ((ℕ → Fin (n + 1)) × (ℕ → ℝ)) → (ℕ → A) × (ℕ → ℝ) :=
      Prod.map (fun w j => e (w j)) id
    have hg : Measurable g :=
      ((measurable_cdfSkeleton _ _).comp measurable_fst).prodMk measurable_snd
    have hf' : Measurable f' :=
      (Measurable.of_eval fun j =>
        (Measurable.of_discrete (f := (e : Fin (n + 1) → A))).comp
          (measurable_pi_apply j)).prodMap measurable_id
    change jumpClockMeasure.map (F V ∘ (f' ∘ g)) = _
    rw [← Measure.map_map (hF V) (hf'.comp hg), ← Measure.map_map hf' hg,
      show jumpClockMeasure.map g = (V.relabel e).jumpHoldLaw (e.symm x) from
        (V.relabel e).map_jumpClockMeasure_jumpHoldLaw (e.symm x),
      V.map_relabel_jumpHoldLaw e (e.symm x), e.apply_symm_apply]
  have hQ' : Tendsto (fun m => ((C m).relabel e).Q) atTop (𝓝 (R.relabel e).Q) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hQ (e i)) (e j)
  have hconv : ∀ᵐ w ∂jumpClockMeasure, ∀ h, Tendsto (fun m => K (C m) w h) atTop
      (𝓝 (K R w h)) :=
    ae_all_iff.mpr fun h =>
      ae_tendsto_finiteRateJumpClockPath (hT h) hQ' (e.symm x) (label ∘ e)
  have hlim := (tendstoInDistribution_of_ae_tendsto
    (fun m => (hK (C m)).aemeasurable) (hK R).aemeasurable
    (hconv.mono fun _ h => tendsto_pi_nhds.mpr h)).tendsto
  refine ⟨fun m => (hF (C m)).aemeasurable, (hF R).aemeasurable, ?_⟩
  let ν : ProbabilityMeasure W := ⟨(R.jumpHoldLaw x).map (F R), inferInstance⟩
  change Tendsto (β := ProbabilityMeasure W)
    (fun m => ⟨((C m).jumpHoldLaw x).map (F (C m)), inferInstance⟩) atTop (𝓝 ν)
  have hTarget : (⟨jumpClockMeasure.map (K R), inferInstance⟩ : ProbabilityMeasure W) =
      ⟨(R.jumpHoldLaw x).map (F R), inferInstance⟩ := Subtype.ext (hmap R)
  rw [hTarget] at hlim
  exact hlim.congr fun m => Subtype.ext (hmap (C m))

end Rhone.MarkovChain
