/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.Independence.InfinitePi
public import Rhone.MarkovChain.JumpProcesses.ExitJumpChain
public import Rhone.MarkovChain.JumpProcesses.FiniteJumpSkeleton
public import Rhone.MarkovChain.JumpProcesses.GeometricHoldingLimit

/-! # Common clocks for finite-chain jump arrivals -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Topology

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
noncomputable def scaledGeometricHold (c p e : ℝ) : WithTop ℝ :=
  if p = 0 then ⊤ else
    (((⌊e / -Real.log (1 - p)⌋₊ + 1 : ℕ) : ℝ) * c : ℝ)

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
noncomputable def exponentialHold (r e : ℝ) : WithTop ℝ :=
  if r = 0 then ⊤ else ((e / r : ℝ) : WithTop ℝ)

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem scaledGeometricHold_nonneg {c : ℝ} (hc : 0 ≤ c) (p e : ℝ) :
    0 ≤ scaledGeometricHold c p e := by
  unfold scaledGeometricHold
  split_ifs
  · exact le_top
  · norm_cast
    positivity

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem tendsto_scaledGeometricHold {ι : Type*} {l : Filter ι} {c p : ι → ℝ}
    {r e : ℝ} (hc : ∀ᶠ m in l, 0 < c m) (hc0 : Tendsto c l (𝓝 0))
    (hp : ∀ᶠ m in l, 0 ≤ p m)
    (hq : Tendsto (fun m => p m / c m) l (𝓝 r)) (hr : 0 ≤ r) (he : 0 < e) :
    Tendsto (fun m => scaledGeometricHold (c m) (p m) e) l (𝓝 (exponentialHold r e)) := by
  have hmul : ∀ᶠ m in l, c m * (p m / c m) = p m := by
    filter_upwards [hc] with m hm
    field_simp
  by_cases hz : r = 0
  · rw [exponentialHold, ite_eq_left hz]
    have hn : ∀ᶠ m in l, 0 ≤ p m / c m := by
      filter_upwards [hc, hp] with m hm hp
      exact div_nonneg hp hm.le
    apply (tendsto_scaled_geometric_quantile_zero hc hc0 (hz ▸ hq) hn he).congr'
    filter_upwards [hc, hmul] with m hm hmul
    simp [scaledGeometricHold, hmul, hm.ne']
  · rw [exponentialHold, ite_eq_right hz]
    have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
    have h := tendsto_scaled_geometric_quantile hc hc0 hq hrp he.le
    apply ((WithTop.continuous_coe.tendsto _).comp h).congr'
    filter_upwards [hc, hmul, hq.eventually_const_lt hrp] with m hm hmul hqpos
    have hpn := ((div_pos_iff_of_pos_right hm).mp hqpos).ne'
    simp [scaledGeometricHold, hpn, hmul]

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
def clockArrival (hold : ℕ → WithTop ℝ) : ℕ → WithTop ℝ
  | 0 => 0
  | k + 1 => clockArrival hold k + hold k

private theorem tendsto_withTop_add_of_ne_top {ι : Type*} {l : Filter ι}
    {a b : ι → WithTop ℝ} {x y : WithTop ℝ} (hx : x ≠ ⊤) (hy : y ≠ ⊤)
    (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 y)) :
    Tendsto (fun m => a m + b m) l (𝓝 (x + y)) := by
  lift x to ℝ using hx
  lift y to ℝ using hy
  have hx' : (x : WithTop ℝ) < ⊤ := WithTop.coe_lt_top _
  have hy' : (y : WithTop ℝ) < ⊤ := WithTop.coe_lt_top _
  have hu := ((WithTop.tendsto_untopD 0 hx'.ne).comp ha).add
    ((WithTop.tendsto_untopD 0 hy'.ne).comp hb)
  have h := (WithTop.continuous_coe.tendsto _).comp hu
  simp only [WithTop.untopD_coe, WithTop.coe_add] at h
  apply h.congr'
  filter_upwards [ha.eventually_lt_const hx', hb.eventually_lt_const hy'] with m hm hn
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hm.ne
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hn.ne
  simp only [Function.comp_def, ← hs, ← ht, WithTop.untopD_coe, WithTop.coe_add]

private theorem tendsto_withTop_add_of_top_left {ι : Type*} {l : Filter ι}
    {a b : ι → WithTop ℝ} (ha : Tendsto a l (𝓝 ⊤)) (hb : ∀ᶠ m in l, 0 ≤ b m) :
    Tendsto (fun m => a m + b m) l (𝓝 ⊤) := by
  rw [WithTop.tendsto_nhds_top_iff] at ha ⊢
  intro z
  filter_upwards [ha z, hb] with m hm hb
  exact hm.trans_le (le_add_of_nonneg_right hb)

private theorem tendsto_withTop_add_of_top_right {ι : Type*} {l : Filter ι}
    {a b : ι → WithTop ℝ} (ha : ∀ᶠ m in l, 0 ≤ a m) (hb : Tendsto b l (𝓝 ⊤)) :
    Tendsto (fun m => a m + b m) l (𝓝 ⊤) := by
  simpa only [add_comm] using tendsto_withTop_add_of_top_left hb ha

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem clockArrival_nonneg {hold : ℕ → WithTop ℝ} (h : ∀ j, 0 ≤ hold j) (k : ℕ) :
    0 ≤ clockArrival hold k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact add_nonneg ih (h k)

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem tendsto_clockArrival {ι : Type*} {l : Filter ι} {a : ι → ℕ → WithTop ℝ}
    {b : ℕ → WithTop ℝ} (hpos : ∀ᶠ m in l, ∀ j, 0 ≤ a m j)
    (h : ∀ j, clockArrival b j ≠ ⊤ → Tendsto (fun m => a m j) l (𝓝 (b j))) (k : ℕ) :
    Tendsto (fun m => clockArrival (a m) k) l (𝓝 (clockArrival b k)) := by
  induction k with
  | zero => exact tendsto_const_nhds
  | succ k ih =>
    rw [clockArrival]
    change Tendsto (fun m => clockArrival (a m) k + a m k) l
      (𝓝 (clockArrival b k + b k))
    by_cases hz : clockArrival b k = ⊤
    · rw [hz, WithTop.top_add]
      rw [hz] at ih
      exact tendsto_withTop_add_of_top_left ih (hpos.mono fun _ hm => hm k)
    · by_cases hw : b k = ⊤
      · rw [hw, WithTop.add_top]
        have hb := h k hz
        rw [hw] at hb
        exact tendsto_withTop_add_of_top_right
          (hpos.mono fun _ hm => clockArrival_nonneg hm k) hb
      · exact tendsto_withTop_add_of_ne_top hz hw ih (h k hz)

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

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
noncomputable def FinChain.categoricalPath {n : ℕ} (C : FinChain (Fin (n + 1)))
    (u : ℕ → ℝ) (x : Fin (n + 1)) : ℕ → Fin (n + 1) :=
  cdfSkeleton (fun y => cumulativeMass (C.P y)) u x

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
noncomputable def FinChain.scaledJumpHold {n : ℕ} (C : FinChain (Fin (n + 1))) (c : ℝ)
    (u e : ℕ → ℝ) (x : Fin (n + 1)) (k : ℕ) : WithTop ℝ :=
  let y := C.discreteGenerator.jumpChain.categoricalPath u x k
  scaledGeometricHold c (1 - C.P y y) (e k)

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
noncomputable def RateChain.jumpHold {n : ℕ} (R : RateChain (Fin (n + 1)))
    (u e : ℕ → ℝ) (x : Fin (n + 1)) (k : ℕ) : WithTop ℝ :=
  let y := R.jumpChain.categoricalPath u x k
  exponentialHold (R.rate y) (e k)

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem tendsto_jumpClock_arrivals {n : ℕ} {ι : Type*} {l : Filter ι}
    {C : ι → FinChain (Fin (n + 1))} {c : ι → ℝ} {R : RateChain (Fin (n + 1))}
    (hc : ∀ᶠ m in l, 0 < c m) (hc0 : Tendsto c l (𝓝 0))
    (hExit : ∀ y, Tendsto (fun m => (1 - (C m).P y y) / c m) l (𝓝 (R.rate y)))
    (hOff : ∀ y z, z ≠ y → Tendsto (fun m => (C m).P y z / c m) l (𝓝 (R.Q y z)))
    (u e : ℕ → ℝ) (hu : ∀ k y i, u k ≠ cumulativeMass (R.jumpChain.P y) i)
    (he : ∀ k, 0 < e k) (x : Fin (n + 1)) :
    (∀ k, Tendsto (fun m => clockArrival ((C m).scaledJumpHold (c m) u e x) k) l
      (𝓝 (clockArrival (R.jumpHold u e x) k))) ∧
    (∀ k, clockArrival (R.jumpHold u e x) k ≠ ⊤ → ∀ᶠ m in l, ∀ j ≤ k,
      (C m).discreteGenerator.jumpChain.categoricalPath u x j =
        R.jumpChain.categoricalPath u x j) := by
  have hmarks (k : ℕ) (hk : clockArrival (R.jumpHold u e x) k ≠ ⊤) :
      ∀ᶠ m in l, ∀ j ≤ k, (C m).discreteGenerator.jumpChain.categoricalPath u x j =
        R.jumpChain.categoricalPath u x j := by
    apply eventually_cdfSkeleton_prefix_eq_of_prefix u x k _ (fun j _ => hu j _)
    intro j hj
    let y := R.jumpChain.categoricalPath u x j
    have hy : R.rate y ≠ 0 := by
      intro hzero
      apply hk (clockArrival_eq_top_of_hold_eq_top _ hj ?_)
      change exponentialHold (R.rate y) (e j) = ⊤
      simp [exponentialHold, hzero]
    have hpos := lt_of_le_of_ne (R.rate_nonneg y) (Ne.symm hy)
    exact tendsto_cumulativeMass
      (FinChain.tendsto_discreteGenerator_jumpChain_P hc hpos (hExit y) (hOff y))
  refine ⟨tendsto_clockArrival ?_ ?_, hmarks⟩
  · filter_upwards [hc] with m hm j
    exact scaledGeometricHold_nonneg hm.le _ _
  · intro j hj
    let y := R.jumpChain.categoricalPath u x j
    have hnonneg (m : ι) : 0 ≤ 1 - (C m).P y y := by
      apply sub_nonneg.mpr
      calc
        (C m).P y y ≤ ∑ z, (C m).P y z :=
          Finset.single_le_sum (fun z _ => (C m).nonneg y z) (Finset.mem_univ y)
        _ = 1 := (C m).row_sum y
    apply (tendsto_scaledGeometricHold hc hc0 (Eventually.of_forall hnonneg)
      (hExit y) (R.rate_nonneg y) (he j)).congr'
    filter_upwards [hmarks j hj] with m hm
    unfold FinChain.scaledJumpHold
    rw [hm j le_rfl]

section Law

open MeasureTheory MeasureTheory.Measure ProbabilityTheory

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
noncomputable def jumpClockMeasure : Measure ((ℕ → ℝ) × (ℕ → ℝ)) :=
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  (Measure.infinitePi fun _ : ℕ => uniformClock).prod
    (Measure.infinitePi fun _ : ℕ => expMeasure 1)

instance : IsProbabilityMeasure jumpClockMeasure := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  unfold jumpClockMeasure
  infer_instance

private theorem expMeasure_one_singleton (x : ℝ) : expMeasure 1 {x} = 0 := by
  unfold expMeasure gammaMeasure
  exact withDensity_absolutelyContinuous _ _ (measure_singleton x)

private theorem ae_expMeasure_one_pos : ∀ᵐ e ∂expMeasure 1, 0 < e := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h : (expMeasure 1).real (Set.Iic 0) = 0 := by
    rw [← cdf_eq_real, cdf_expMeasure_eq one_pos]
    simp
  rw [ae_iff]
  simp only [not_lt]
  change expMeasure 1 (Set.Iic 0) = 0
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h

private theorem ae_expClock_pos [IsProbabilityMeasure (expMeasure 1)] :
    ∀ᵐ e ∂(Measure.infinitePi (fun _ : ℕ => expMeasure 1)), ∀ k, 0 < e k := by
  refine ae_all_iff.mpr fun k => ?_
  have h := ae_expMeasure_one_pos
  rw [← Measure.infinitePi_map_eval (fun _ : ℕ => expMeasure 1) k] at h
  exact (ae_map_iff (measurable_pi_apply k).aemeasurable measurableSet_Ioi).mp h

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem measurable_exponentialHold (r : ℝ) : Measurable (fun e => exponentialHold r e) := by
  by_cases h : r = 0
  · simpa only [exponentialHold, ite_eq_left h] using measurable_const
  · simp only [exponentialHold, ite_eq_right h]
    exact WithTop.measurable_coe.comp (measurable_id.div_const r)

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem measurable_scaledGeometricHold (c p : ℝ) :
    Measurable (fun e => scaledGeometricHold c p e) := by
  by_cases h : p = 0
  · simpa only [scaledGeometricHold, ite_eq_left h] using measurable_const
  · simp only [scaledGeometricHold, ite_eq_right h]
    apply WithTop.measurable_coe.comp
    have hm : Measurable (fun e : ℝ => ⌊e / -Real.log (1 - p)⌋₊ + 1) :=
      (Nat.measurable_floor.comp (measurable_id.div_const _)).add_const _
    exact (measurable_of_countable (fun v : ℕ => (v : ℝ) * c)).comp hm

private theorem measurable_withTop_real_add {Ω : Type*} [MeasurableSpace Ω]
    {a b : Ω → WithTop ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun w => a w + b w) := by
  let A : Set Ω := {w | a w = ⊤ ∨ b w = ⊤}
  have hA : MeasurableSet A := (ha (measurableSet_singleton _)).union
    (hb (measurableSet_singleton _))
  have hmeq (w : Ω) : a w + b w =
      A.piecewise (fun _ => (⊤ : WithTop ℝ))
        (fun w => ((a w).untopD 0 + (b w).untopD 0 : ℝ)) w := by
    by_cases hw : w ∈ A
    · rw [Set.piecewise_eq_of_mem A _ _ hw]
      rcases hw with ha | hb
      · simp [ha]
      · simp [hb]
    · rw [Set.piecewise_eq_of_notMem A _ _ hw]
      have h : a w ≠ ⊤ ∧ b w ≠ ⊤ := not_or.mp hw
      obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp h.1
      obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.mp h.2
      simp only [← hx, ← hy, WithTop.untopD_coe, WithTop.coe_add]
  simp_rw [hmeq]
  exact measurable_const.piecewise hA
    (WithTop.measurable_coe.comp ((ha.untopD 0).add (hb.untopD 0)))

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem measurable_clockArrival {Ω : Type*} [MeasurableSpace Ω] (a : Ω → ℕ → WithTop ℝ)
    (h : ∀ j, Measurable (fun w => a w j)) (k : ℕ) :
    Measurable (fun w => clockArrival (a w) k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih => exact measurable_withTop_real_add ih (h k)

private theorem measurable_categoricalPath_at {n : ℕ} (C : FinChain (Fin (n + 1)))
    (x : Fin (n + 1)) (k : ℕ) : Measurable (fun u => C.categoricalPath u x k) :=
  (measurable_pi_apply _).comp (measurable_cdfSkeleton _ _)

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem FinChain.measurable_scaledJumpHold {n : ℕ} (C : FinChain (Fin (n + 1))) (c : ℝ)
    (x : Fin (n + 1)) (k : ℕ) :
    Measurable (fun w : (ℕ → ℝ) × (ℕ → ℝ) => C.scaledJumpHold c w.1 w.2 x k) := by
  have hf : Measurable (fun z : Fin (n + 1) × ℝ => scaledGeometricHold c (1 - C.P z.1 z.1) z.2) :=
    measurable_from_prod_countable_right fun y => measurable_scaledGeometricHold c (1 - C.P y y)
  exact hf.comp (((measurable_categoricalPath_at _ _ _).comp measurable_fst).prodMk
    ((measurable_pi_apply _).comp measurable_snd))

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem RateChain.measurable_jumpHold {n : ℕ} (R : RateChain (Fin (n + 1)))
    (x : Fin (n + 1)) (k : ℕ) :
    Measurable (fun w : (ℕ → ℝ) × (ℕ → ℝ) => R.jumpHold w.1 w.2 x k) := by
  have hf : Measurable (fun z : Fin (n + 1) × ℝ => exponentialHold (R.rate z.1) z.2) :=
    measurable_from_prod_countable_right fun y => measurable_exponentialHold (R.rate y)
  exact hf.comp (((measurable_categoricalPath_at _ _ _).comp measurable_fst).prodMk
    ((measurable_pi_apply _).comp measurable_snd))

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem ae_jumpClockMeasure_inputs {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∀ᵐ w ∂jumpClockMeasure, (∀ k y i, w.1 k ≠ c y i) ∧ (∀ k, 0 < w.2 k) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  unfold jumpClockMeasure
  filter_upwards [quasiMeasurePreserving_fst.ae (ae_uniformClock_avoid c),
    quasiMeasurePreserving_snd.ae ae_expClock_pos] with w hu he
  exact ⟨hu, he⟩

private theorem clockArrival_exponentialHold_eq_sum (r e : ℕ → ℝ) (k : ℕ)
    (h : ∀ j < k, r j ≠ 0) :
    clockArrival (fun j => exponentialHold (r j) (e j)) k =
      (↑(∑ j ∈ Finset.range k, e j / r j) : WithTop ℝ) := by
  induction k with
  | zero => simp [clockArrival]
  | succ k ih =>
    rw [clockArrival, ih (fun j hj => h j (hj.trans (Nat.lt_succ_self k))),
      exponentialHold, ite_eq_right (h k (Nat.lt_succ_self k)), Finset.sum_range_succ,
      WithTop.coe_add]

private theorem ae_expClock_sum_ne [IsProbabilityMeasure (expMeasure 1)]
    (r : ℕ → ℝ) (k : ℕ) (hr : r k ≠ 0) (t : ℝ) :
    ∀ᵐ e ∂(Measure.infinitePi (fun _ : ℕ => expMeasure 1)),
      (∑ j ∈ Finset.range k, e j / r j) + e k / r k ≠ t := by
  let E := Measure.infinitePi (fun _ : ℕ => expMeasure 1)
  let f (e : ℕ → ℝ) := ∑ j ∈ Finset.range k, e j / r j
  let g (e : ℕ → ℝ) := e k
  have hf : Measurable f := Finset.measurable_fun_sum _ fun _ _ =>
    (measurable_pi_apply _).div_const _
  have hg : Measurable g := measurable_pi_apply _
  have hi : IndepFun f g E := by
    have hi₀ : iIndepFun (fun i (e : ℕ → ℝ) => e i) E :=
      iIndepFun_infinitePi (X := fun _ e => e) fun _ => measurable_id
    let A : Finset ℕ := Finset.range k
    let B : Finset ℕ := {k}
    have hd : Disjoint A B := Finset.disjoint_singleton_right.mpr Finset.notMem_range_self
    let F (p : A → ℝ) := ∑ j : A, p j / r j
    let G (p : B → ℝ) := p ⟨k, Finset.mem_singleton_self k⟩
    have hF : Measurable F := Finset.measurable_fun_sum _ fun _ _ =>
      (measurable_pi_apply _).div_const _
    have hG : Measurable G := measurable_pi_apply _
    have heq : f = F ∘ fun e (j : A) => e j := by
      funext e
      symm
      exact Finset.sum_attach (Finset.range k) (fun j => e j / r j)
    rw [heq]
    exact (hi₀.indepFun_finset A B hd (fun _ => measurable_pi_apply _)).comp hF hG
  let P (z : ℝ × ℝ) := z.1 + z.2 / r k ≠ t
  have hm : MeasurableSet {z | P z} :=
    ((measurable_fst.add (measurable_snd.div_const _)) (measurableSet_singleton t)).compl
  have hprod : ∀ᵐ z ∂(E.map f).prod (expMeasure 1), P z := by
    apply (ae_prod_iff_ae_ae hm).2
    refine Eventually.of_forall fun a => ?_
    rw [ae_iff]
    have hset : {b : ℝ | ¬ P (a, b)} = {(t - a) * r k} := by
      ext b
      change (¬ a + b / r k ≠ t) ↔ b = (t - a) * r k
      rw [not_ne_iff, ← div_eq_iff hr]
      constructor <;> intro h <;> linarith
    rw [hset, expMeasure_one_singleton]
  rw [← Measure.infinitePi_map_eval (fun _ : ℕ => expMeasure 1) k,
    ← hi.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable] at hprod
  exact (ae_map_iff (hf.prodMk hg).aemeasurable hm).mp hprod

private theorem ae_expClock_arrival_ne [IsProbabilityMeasure (expMeasure 1)]
    (r : ℕ → ℝ) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ∀ᵐ e ∂(Measure.infinitePi (fun _ : ℕ => expMeasure 1)),
      clockArrival (fun j => exponentialHold (r j) (e j)) k ≠ (t : WithTop ℝ) := by
  cases k with
  | zero =>
    refine Eventually.of_forall fun _ => ?_
    exact (WithTop.coe_lt_coe.mpr ht).ne
  | succ k =>
    by_cases h : ∀ j < k + 1, r j ≠ 0
    · filter_upwards [ae_expClock_sum_ne r k (h k (Nat.lt_succ_self k)) t] with e he
      simpa only [clockArrival_exponentialHold_eq_sum r e (k + 1) h, Finset.sum_range_succ,
        ne_eq, WithTop.coe_eq_coe] using he
    · push Not at h
      obtain ⟨j, hj, hr⟩ := h
      refine Eventually.of_forall fun e => ?_
      rw [clockArrival_eq_top_of_hold_eq_top _ hj (show exponentialHold _ (e j) = ⊤ by
        simp only [exponentialHold, ite_eq_left hr])]
      exact WithTop.top_ne_coe

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem RateChain.ae_jumpClockMeasure_arrival_ne {n : ℕ} (R : RateChain (Fin (n + 1)))
    (x : Fin (n + 1)) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ w ∂jumpClockMeasure, ∀ k, clockArrival (R.jumpHold w.1 w.2 x) k ≠ (t : WithTop ℝ) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  unfold jumpClockMeasure
  refine ae_all_iff.mpr fun k => ?_
  have hm := measurable_clockArrival (fun w : (ℕ → ℝ) × (ℕ → ℝ) => R.jumpHold w.1 w.2 x)
    (R.measurable_jumpHold x) k
  apply (ae_prod_iff_ae_ae (hm (measurableSet_singleton _)).compl).2
  exact Eventually.of_forall fun u =>
    ae_expClock_arrival_ne (fun j => R.rate (R.jumpChain.categoricalPath u x j)) ht k

end Law

end Rhone.MarkovChain
