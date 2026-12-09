/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Statistics.Identifiability.NeutralEpochs.BoundedEpochIdentifiability
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Stability of the inverse on separated bounded positive epoch histories -/

@[expose] public section

namespace Rhone.Statistics.Identifiability

open Coalescent Finset Matrix MeasureTheory Set Topology
open scoped NNReal

abbrev NeutralEpochCoordinates (K : ℕ) := (Fin K → ℝ) × (Fin (K + 1) → ℝ)

structure IsCanonicalEpochCoordinates {K : ℕ} (p : NeutralEpochCoordinates K) : Prop where
  cutoff_pos : ∀ j, 0 < p.1 j
  cutoff_strictMono : StrictMono p.1
  size_pos : ∀ j, 0 < p.2 j
  jump_ne_zero : ∀ j : Fin K, p.2 j.succ - p.2 j.castSucc ≠ 0

def neutralEpochCoordinateBox (K : ℕ) (gap maxCut minSize maxSize minJump : ℝ) :
    Set (NeutralEpochCoordinates K) :=
  (Icc ((fun _ => gap), (fun _ => minSize)) ((fun _ => maxCut), (fun _ => maxSize)) ∩
    (⋂ i : Fin K, ⋂ j : Fin K, ⋂ (_ : i < j), {p | p.1 i + gap ≤ p.1 j})) ∩
    (⋂ j : Fin K, {p | minJump ≤ |p.2 j.succ - p.2 j.castSucc|})

theorem isCompact_neutralEpochCoordinateBox
    (K : ℕ) (gap maxCut minSize maxSize minJump : ℝ) :
    IsCompact (neutralEpochCoordinateBox K gap maxCut minSize maxSize minJump) := by
  unfold neutralEpochCoordinateBox
  have hsep : IsClosed (⋂ i : Fin K, ⋂ j : Fin K, ⋂ (_ : i < j),
      {p : NeutralEpochCoordinates K | p.1 i + gap ≤ p.1 j}) := by
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    exact isClosed_le (by fun_prop) (by fun_prop)
  have hjump : IsClosed (⋂ j : Fin K,
      {p : NeutralEpochCoordinates K | minJump ≤ |p.2 j.succ - p.2 j.castSucc|}) := by
    apply isClosed_iInter
    intro j
    exact isClosed_le continuous_const (by fun_prop)
  exact (isCompact_Icc.inter_right hsep).inter_right hjump

theorem isCanonicalEpochCoordinates_of_mem_box {K : ℕ} {gap maxCut minSize maxSize minJump : ℝ}
    (hgap : 0 < gap) (hsize : 0 < minSize) (hjump : 0 < minJump)
    {p : NeutralEpochCoordinates K} (hp : p ∈ neutralEpochCoordinateBox K gap maxCut
      minSize maxSize minJump) : IsCanonicalEpochCoordinates p := by
  refine ⟨fun j => hgap.trans_le (hp.1.1.1.1 j), ?_,
    fun j => hsize.trans_le (hp.1.1.1.2 j), ?_⟩
  · intro i j hij
    have h := mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hp.1.2 i) j) hij
    exact (lt_add_of_pos_right _ hgap).trans_le h
  · intro j h
    have hbound : minJump ≤ |p.2 j.succ - p.2 j.castSucc| := mem_iInter.mp hp.2 j
    rw [h, abs_zero] at hbound
    exact hjump.not_ge hbound

def canonicalEpochIntensity {K : ℕ} (p : NeutralEpochCoordinates K) : ℕ → ℝ
  | 0 => 0
  | j + 1 => if hj : j < K then p.1 ⟨j, hj⟩ else 0

def canonicalEpochSize {K : ℕ} (p : NeutralEpochCoordinates K) (j : ℕ) : ℝ :=
  if hj : j ≤ K then p.2 ⟨j, Nat.lt_succ_of_le hj⟩ else p.2 0

noncomputable def canonicalEpochHistory {K : ℕ} (p : NeutralEpochCoordinates K) : ℝ → ℝ :=
  piecewiseSize K (gridChangePoint (canonicalEpochIntensity p) (canonicalEpochSize p))
    (canonicalEpochSize p)

private theorem canonicalEpochIntensity_succ {K : ℕ} (p : NeutralEpochCoordinates K)
    (j : Fin K) : canonicalEpochIntensity p (j.val + 1) = p.1 j := by
  simp [canonicalEpochIntensity, j.isLt]

private theorem canonicalEpochSize_apply {K : ℕ} (p : NeutralEpochCoordinates K)
    (j : Fin (K + 1)) : canonicalEpochSize p j.val = p.2 j := by
  simp [canonicalEpochSize, Nat.le_of_lt_succ j.isLt]

private theorem canonical_epoch_hasSchedule {K : ℕ} {p : NeutralEpochCoordinates K}
    (hp : IsCanonicalEpochCoordinates p) :
    IsEpochSchedule K (gridChangePoint (canonicalEpochIntensity p) (canonicalEpochSize p))
      (canonicalEpochSize p) := by
  apply isEpochSchedule_gridChangePoint
  · intro e he
    cases e with
    | zero =>
        change 0 < canonicalEpochIntensity p ((⟨0, he⟩ : Fin K).val + 1)
        rw [canonicalEpochIntensity_succ]
        exact hp.cutoff_pos _
    | succ e =>
        let j : Fin K := ⟨e, by omega⟩
        let j' : Fin K := ⟨e + 1, he⟩
        change canonicalEpochIntensity p (j.val + 1) < canonicalEpochIntensity p (j'.val + 1)
        rw [canonicalEpochIntensity_succ, canonicalEpochIntensity_succ]
        exact hp.cutoff_strictMono (by change e < e + 1; omega)
  · intro e he
    let j : Fin (K + 1) := ⟨e, by omega⟩
    change 0 < canonicalEpochSize p j.val
    rw [canonicalEpochSize_apply]
    exact hp.size_pos _

noncomputable def canonicalEpochJumpFunctional {K : ℕ} (p : NeutralEpochCoordinates K)
    (f : ℝ → ℝ) : ℝ :=
  p.2 0 * f 0 + ∑ j : Fin K, (p.2 j.succ - p.2 j.castSucc) * f (-p.1 j)

private theorem canonical_jump_eq_schedule_jump {K : ℕ} {p : NeutralEpochCoordinates K}
    (hp : IsCanonicalEpochCoordinates p) :
    canonicalEpochJumpFunctional p =
      epochJumpFunctional K (gridChangePoint (canonicalEpochIntensity p) (canonicalEpochSize p))
        (canonicalEpochSize p) := by
  have hs := canonical_epoch_hasSchedule hp
  funext f
  unfold canonicalEpochJumpFunctional epochJumpFunctional
  rw [show canonicalEpochSize p 0 = p.2 0 from canonicalEpochSize_apply p 0,
    ← Fin.sum_univ_eq_sum_range]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [epochIntensity_gridChangePoint rfl hs.size_pos (Nat.succ_le_of_lt j.isLt),
    show canonicalEpochSize p (j.val + 1) = p.2 j.succ from canonicalEpochSize_apply p j.succ,
    show canonicalEpochSize p j.val = p.2 j.castSucc from canonicalEpochSize_apply p j.castSucc,
    canonicalEpochIntensity_succ]

private theorem canonical_jump_at_missing_cutoff {K : ℕ} {p : NeutralEpochCoordinates K}
    {x : ℝ} (hx : 0 < x) (hm : x ∉ Set.range p.1) :
    canonicalEpochJumpFunctional p (fun t => if t = -x then 1 else 0) = 0 := by
  unfold canonicalEpochJumpFunctional
  simp only [ite_eq_right (by linarith : (0 : ℝ) ≠ -x), mul_zero, zero_add]
  apply sum_eq_zero
  intro j _
  have hne : -p.1 j ≠ -x := fun he => hm ⟨j, neg_injective he⟩
  rw [ite_eq_right hne, mul_zero]

private theorem canonical_jump_at_cutoff {K : ℕ} {p : NeutralEpochCoordinates K}
    (hp : IsCanonicalEpochCoordinates p) (j : Fin K) :
    canonicalEpochJumpFunctional p (fun t => if t = -p.1 j then 1 else 0) =
      p.2 j.succ - p.2 j.castSucc := by
  have h0 : (0 : ℝ) ≠ -p.1 j := by linarith [hp.cutoff_pos j]
  unfold canonicalEpochJumpFunctional
  simp only [ite_eq_right h0, mul_zero, zero_add]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hne
    have hne' : -p.1 i ≠ -p.1 j := fun h =>
      hne (hp.cutoff_strictMono.injective (neg_injective h))
    rw [ite_eq_right hne', mul_zero]
  · simp

private theorem canonical_jump_at_zero {K : ℕ} {p : NeutralEpochCoordinates K}
    (hp : IsCanonicalEpochCoordinates p) :
    canonicalEpochJumpFunctional p (fun t => if t = 0 then 1 else 0) = p.2 0 := by
  have hs : ∑ j : Fin K, (p.2 j.succ - p.2 j.castSucc) *
      (if -p.1 j = 0 then (1 : ℝ) else 0) = 0 := by
    apply sum_eq_zero
    intro j _
    rw [ite_eq_right (neg_ne_zero.mpr (hp.cutoff_pos j).ne'), mul_zero]
  unfold canonicalEpochJumpFunctional
  rw [hs]
  simp

theorem canonicalEpochJumpFunctional_injOn (K : ℕ) :
    Set.InjOn (canonicalEpochJumpFunctional (K := K)) IsCanonicalEpochCoordinates := by
  intro p hp q hq he
  have incl {p q : NeutralEpochCoordinates K} (hp : IsCanonicalEpochCoordinates p)
      (he : canonicalEpochJumpFunctional p = canonicalEpochJumpFunctional q) :
      Set.range p.1 ⊆ Set.range q.1 := by
    rintro _ ⟨j, rfl⟩
    by_contra hn
    have htest := congrFun he (fun t => if t = -p.1 j then (1 : ℝ) else 0)
    rw [canonical_jump_at_cutoff hp,
      canonical_jump_at_missing_cutoff (hp.cutoff_pos j) hn] at htest
    exact hp.jump_ne_zero j htest
  have hcut : p.1 = q.1 := (hp.cutoff_strictMono.range_inj_of_wellFoundedLT
    hq.cutoff_strictMono).mp (Subset.antisymm (incl hp he) (incl hq he.symm))
  have hinit : p.2 0 = q.2 0 := by
    rw [← canonical_jump_at_zero hp, ← canonical_jump_at_zero hq, he]
  have hjump (j : Fin K) : p.2 j.succ - p.2 j.castSucc = q.2 j.succ - q.2 j.castSucc := by
    have ht := congrFun he (fun t => if t = -p.1 j then (1 : ℝ) else 0)
    rw [canonical_jump_at_cutoff hp] at ht
    rw [hcut, canonical_jump_at_cutoff hq] at ht
    exact ht
  apply Prod.ext hcut
  funext e
  have hs (j : ℕ) (hj : j < K + 1) : p.2 ⟨j, hj⟩ = q.2 ⟨j, hj⟩ := by
    induction j with
    | zero => exact hinit
    | succ j ih =>
        let a : Fin K := ⟨j, by omega⟩
        have h₁ : p.2 a.castSucc = q.2 a.castSucc := ih (by omega)
        have h₂ := hjump a
        change p.2 a.succ = q.2 a.succ
        linarith only [h₁, h₂]
  exact hs e.val e.isLt

theorem canonicalEpochHistory_injOn (K : ℕ) :
    Set.InjOn (canonicalEpochHistory (K := K)) IsCanonicalEpochCoordinates := by
  intro p hp q hq he
  have hs₁ := canonical_epoch_hasSchedule hp
  have hs₂ := canonical_epoch_hasSchedule hq
  let R : Finset ℝ := (range (2 * K + 1)).image (fun j : ℕ => (j : ℝ) + 1)
  have hR : K + K + 1 ≤ R.card := by
    have hj : Function.Injective (fun j : ℕ => (j : ℝ) + 1) := by
      intro i j h
      exact_mod_cast (add_right_cancel h : (i : ℝ) = (j : ℝ))
    unfold R
    rw [Finset.card_image_of_injective _ hj, card_range]
    omega
  have hpos (r : ℝ) (hr : r ∈ R) : 0 < r := by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hr
    positivity
  have hmatch (r : ℝ) (_hr : r ∈ R) :
      clockLaplace (canonicalEpochHistory p) r = clockLaplace (canonicalEpochHistory q) r := by
    rw [he]
  apply canonicalEpochJumpFunctional_injOn K hp hq
  rw [canonical_jump_eq_schedule_jump hp, canonical_jump_eq_schedule_jump hq]
  exact epochJumpFunctional_eq_of_clock_samples hs₁ hs₂ R hR hpos hmatch

noncomputable def canonicalEpochClockMoment {K : ℕ} (p : NeutralEpochCoordinates K)
    (r : ℝ) : ℝ := canonicalEpochJumpFunctional p (fun x => Real.exp (x * r)) / r

private theorem continuous_canonicalEpochClockMoment {K : ℕ} (r : ℝ) :
    Continuous (fun p : NeutralEpochCoordinates K => canonicalEpochClockMoment p r) := by
  unfold canonicalEpochClockMoment canonicalEpochJumpFunctional
  apply Continuous.div_const
  refine Continuous.add (by fun_prop) (continuous_finsetSum _ fun j _ => ?_)
  have hExp : Continuous (fun p : NeutralEpochCoordinates K => Real.exp (-p.1 j * r)) :=
    Real.continuous_exp.comp (by fun_prop)
  exact (by fun_prop : Continuous (fun p : NeutralEpochCoordinates K =>
    p.2 j.succ - p.2 j.castSucc)).mul hExp

theorem canonicalEpochClockMoment_eq_actual {K : ℕ} {p : NeutralEpochCoordinates K}
    (hp : IsCanonicalEpochCoordinates p) {r : ℝ} (hr : 0 < r) :
    canonicalEpochClockMoment p r = clockLaplace (canonicalEpochHistory p) r := by
  unfold canonicalEpochClockMoment canonicalEpochHistory
  rw [canonical_jump_eq_schedule_jump hp,
    ← mul_clockLaplace_eq_epoch_jump_functional (canonical_epoch_hasSchedule hp) hr,
    mul_div_cancel_left₀ _ hr.ne']

noncomputable def canonicalEpochMeanSfs {K : ℕ} (m : ℕ) (θ : ℝ≥0)
    (p : NeutralEpochCoordinates K) : Fin m → ℝ :=
  kingmanClockToSfsMatrix m θ *ᵥ
    (fun j => canonicalEpochClockMoment p (coalRate ((j : ℕ) + 2)))

theorem continuous_canonicalEpochMeanSfs {K : ℕ} (m : ℕ) (θ : ℝ≥0) :
    Continuous (canonicalEpochMeanSfs (K := K) m θ) := by
  apply continuous_pi
  intro i
  change Continuous (fun p : NeutralEpochCoordinates K =>
    ∑ j, kingmanClockToSfsMatrix m θ i j *
      canonicalEpochClockMoment p (coalRate ((j : ℕ) + 2)))
  exact continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_canonicalEpochClockMoment _)

theorem canonicalEpochMeanSfs_eq_actual {K : ℕ} {p : NeutralEpochCoordinates K}
    (hp : IsCanonicalEpochCoordinates p) (m : ℕ) (θ : ℝ≥0) :
    canonicalEpochMeanSfs m θ p = kingmanMeanSfs m (canonicalEpochHistory p) θ := by
  have hs := canonical_epoch_hasSchedule hp
  have hν : IsSizeFunction (canonicalEpochHistory p) := isSizeFunction_piecewiseSize hs
  have hI : IntegrableOn (fun t => Real.exp (-cumIntensity (canonicalEpochHistory p) t))
      (Ioi 0) := by
    unfold canonicalEpochHistory
    simpa only [one_mul] using
      (integral_exp_neg_cumIntensity_piecewiseSize hs (one_pos : (0 : ℝ) < 1)).1
  rw [← kingmanClockToSfsMatrix_mulVec_eq_mean hν hI]
  unfold canonicalEpochMeanSfs
  congr 1
  funext j
  have hr : (0 : ℝ) < (coalRate ((j : ℕ) + 2) : ℝ) := by
    exact_mod_cast (coalRate_pos (by omega : 2 ≤ (j : ℕ) + 2))
  exact canonicalEpochClockMoment_eq_actual hp hr

/-- Source: bhaskar_song2014. -/
theorem canonicalEpochMeanSfs_injOn {K : ℕ} (m : ℕ) (hm : 2 * K + 1 ≤ m)
    (θ : ℝ≥0) (hθ : (θ : ℝ) ≠ 0) :
    Set.InjOn (canonicalEpochMeanSfs (K := K) m θ) IsCanonicalEpochCoordinates := by
  intro p hp q hq he
  have hs₁ := canonical_epoch_hasSchedule hp
  have hs₂ := canonical_epoch_hasSchedule hq
  rw [canonicalEpochMeanSfs_eq_actual hp, canonicalEpochMeanSfs_eq_actual hq] at he
  apply canonicalEpochHistory_injOn K hp hq
  apply piecewiseSize_eq_of_epoch_mean_sfs hs₁ hs₂ (n := m + 1) (by omega) θ hθ
  intro i hi him
  let j : Fin m := ⟨m - i, by omega⟩
  have hij : m - (j : ℕ) = i := by
    change m - (m - i) = i
    omega
  have hj := congrFun he j
  simpa only [kingmanMeanSfs, canonicalEpochHistory, hij] using hj

theorem canonicalEpochMeanSfs_box_isClosedEmbedding (K m : ℕ) (hm : 2 * K + 1 ≤ m)
    (θ : ℝ≥0) (hθ : (θ : ℝ) ≠ 0) (gap maxCut minSize maxSize minJump : ℝ)
    (hgap : 0 < gap) (hsize : 0 < minSize) (hjump : 0 < minJump) :
    IsClosedEmbedding (fun p : neutralEpochCoordinateBox K gap maxCut minSize maxSize minJump =>
      canonicalEpochMeanSfs m θ p.val) := by
  let _ : CompactSpace (neutralEpochCoordinateBox K gap maxCut minSize maxSize minJump) :=
    isCompact_iff_compactSpace.mp (isCompact_neutralEpochCoordinateBox K ..)
  apply Continuous.isClosedEmbedding ((continuous_canonicalEpochMeanSfs m θ).comp
    continuous_subtype_val)
  intro p q h
  apply Subtype.ext
  exact canonicalEpochMeanSfs_injOn m hm θ hθ
    (isCanonicalEpochCoordinates_of_mem_box hgap hsize hjump p.property)
    (isCanonicalEpochCoordinates_of_mem_box hgap hsize hjump q.property) h

noncomputable def canonicalEpochMeanSfsHomeomorph (K m : ℕ) (hm : 2 * K + 1 ≤ m)
    (θ : ℝ≥0) (hθ : (θ : ℝ) ≠ 0) (gap maxCut minSize maxSize minJump : ℝ)
    (hgap : 0 < gap) (hsize : 0 < minSize) (hjump : 0 < minJump) :
    neutralEpochCoordinateBox K gap maxCut minSize maxSize minJump ≃ₜ
      Set.range (fun p : neutralEpochCoordinateBox K gap maxCut minSize maxSize minJump =>
        canonicalEpochMeanSfs m θ p.val) :=
  (canonicalEpochMeanSfs_box_isClosedEmbedding K m hm θ hθ gap maxCut minSize maxSize minJump
    hgap hsize hjump).isEmbedding.toHomeomorph

theorem uniformContinuous_canonicalEpochMeanSfs_inverse (K m : ℕ) (hm : 2 * K + 1 ≤ m)
    (θ : ℝ≥0) (hθ : (θ : ℝ) ≠ 0) (gap maxCut minSize maxSize minJump : ℝ)
    (hgap : 0 < gap) (hsize : 0 < minSize) (hjump : 0 < minJump) :
    UniformContinuous (canonicalEpochMeanSfsHomeomorph K m hm θ hθ gap maxCut
      minSize maxSize minJump hgap hsize hjump).symm := by
  let _ : CompactSpace (neutralEpochCoordinateBox K gap maxCut minSize maxSize minJump) :=
    isCompact_iff_compactSpace.mp (isCompact_neutralEpochCoordinateBox K ..)
  let _ : CompactSpace (Set.range (fun p : neutralEpochCoordinateBox K gap maxCut
      minSize maxSize minJump => canonicalEpochMeanSfs m θ p.val)) :=
    isCompact_iff_compactSpace.mp (isCompact_range
      ((continuous_canonicalEpochMeanSfs m θ).comp continuous_subtype_val))
  exact CompactSpace.uniformContinuous_of_continuous
    (canonicalEpochMeanSfsHomeomorph K m hm θ hθ gap maxCut
      minSize maxSize minJump hgap hsize hjump).symm.continuous

theorem canonicalEpochMeanSfs_inverse_stability (K m : ℕ) (hm : 2 * K + 1 ≤ m)
    (θ : ℝ≥0) (hθ : (θ : ℝ) ≠ 0) (gap maxCut minSize maxSize minJump : ℝ)
    (hgap : 0 < gap) (hsize : 0 < minSize) (hjump : 0 < minJump) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ p ∈ neutralEpochCoordinateBox K gap maxCut minSize maxSize minJump,
        ∀ q ∈ neutralEpochCoordinateBox K gap maxCut minSize maxSize minJump,
          dist (canonicalEpochMeanSfs m θ p) (canonicalEpochMeanSfs m θ q) < δ →
          dist p q < ε := by
  intro ε hε
  let E := canonicalEpochMeanSfsHomeomorph K m hm θ hθ gap maxCut
    minSize maxSize minJump hgap hsize hjump
  have h := uniformContinuous_canonicalEpochMeanSfs_inverse K m hm θ hθ gap maxCut
    minSize maxSize minJump hgap hsize hjump
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp h ε hε
  refine ⟨δ, hδ, fun p hp q hq hpq => ?_⟩
  let P : neutralEpochCoordinateBox K gap maxCut minSize maxSize minJump := ⟨p, hp⟩
  let Q : neutralEpochCoordinateBox K gap maxCut minSize maxSize minJump := ⟨q, hq⟩
  have hpq' : dist (E P) (E Q) < δ := hpq
  have hr := hclose hpq'
  change dist (E.symm (E P)) (E.symm (E Q)) < ε at hr
  rw [E.symm_apply_apply, E.symm_apply_apply] at hr
  exact hr

end Rhone.Statistics.Identifiability
