module

public import Rhone.Coalescent.Structured.IslandLinkedPair
public import Rhone.MarkovChain.JumpProcesses.TimeChangedReward
public import Rhone.MarkovChain.RateLumpingLaw
public import Rhone.MarkovChain.JumpHoldLaplace
public import Rhone.Statistics.Structured.IslandPairCalendarMarks

@[expose] public section
noncomputable section

namespace Rhone.Statistics.IslandLinkedPairMoments

open Finset Matrix MeasureTheory ProbabilityTheory Set
open Rhone.MarkovChain Rhone.MarkovChain.Identifiability Rhone.Statistics.Identifiability
open Rhone.Coalescent
open Rhone.Statistics.SpatialPairDesign
open scoped NNReal ENNReal Matrix

def categoryChain (d : ℕ) (m c : ℝ) (hm : 0 ≤ m) (hc : 0 ≤ c) :
    RateChain IslandPair.Category where
  Q := IslandPair.projectedGenerator d m c
  off_diag_nonneg x y h := by
    have hd : 0 ≤ IslandPair.destinationRate d m := div_nonneg hm (Nat.cast_nonneg _)
    fin_cases x <;> fin_cases y <;>
      first | exact False.elim (h rfl) | simp [IslandPair.projectedGenerator, hm, hc, hd]
  row_sum := IslandPair.projectedGenerator_row_sum d m c

theorem pair_category_lumps (d : ℕ) (hd : 2 ≤ d) (m c : ℝ) (hm : 0 ≤ m) (hc : 0 ≤ c) :
    (IslandPair.chain d m c hm hc).Lumps (IslandPair.observe d) (categoryChain d m c hm hc) := by
  intro s t
  have h := IslandPair.generator_observe d hd m c s (fun u => if u = t then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter] at h
  rw [show (univ.filter fun u => u = t) = {t} by ext u; simp, sum_singleton] at h
  exact h

def activeTag (i : Fin 2) : IslandPair.Category := some (decide (i = 0))

def activeColumns : Matrix IslandPair.Category (Fin 2) ℝ :=
  fun a i => if a = activeTag i then 1 else 0

def categoryMatrix (k : ℕ) (c q : ℝ) : Matrix IslandPair.Category IslandPair.Category ℝ :=
  Matrix.of (IslandPair.projectedGenerator (k+2) (((k : ℝ)+1)*q) c)

theorem category_active_intertwine (k : ℕ) (c q : ℝ) :
    categoryMatrix k c q * activeColumns =
    activeColumns * pairGenerator k c q := by
  ext s j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [categoryMatrix, Matrix.of_apply, activeColumns]
  have hleft : (∑ z : IslandPair.Category,
    IslandPair.projectedGenerator (k+2) (((k : ℝ)+1)*q) c s z *
      (if z = activeTag j then (1 : ℝ) else 0)) =
      IslandPair.projectedGenerator (k+2) (((k : ℝ)+1)*q) c s (activeTag j) := by simp
  rw [hleft]
  cases s with
  | none => simp [IslandPair.projectedGenerator, activeTag]
  | some b =>
    cases b <;> simp [Fin.sum_univ_two, activeTag, pairGenerator_eq_island_projection]

theorem category_active_semigroup (k : ℕ) (c q : ℝ) (hc : 0 ≤ c) (hq : 0 ≤ q)
    (t : ℝ) (i j : Fin 2) :
    (categoryChain (k+2) (((k : ℝ)+1)*q) c (by positivity) hc).semigroup t
      (activeTag i) (activeTag j) =
      NormedSpace.exp (t • pairGenerator k c q) i j := by
  let R := categoryChain (k+2) (((k : ℝ)+1)*q) c (by positivity) hc
  have h : (t • R.Q) * activeColumns = activeColumns * (t • pairGenerator k c q) := by
    rw [Matrix.smul_mul, Matrix.mul_smul]
    exact congrArg (fun X : Matrix IslandPair.Category (Fin 2) ℝ => t • X)
      (category_active_intertwine k c q)
  have he := congrArg (fun X : Matrix IslandPair.Category (Fin 2) ℝ => X (activeTag i) j)
    (RateChain.exp_mul_eq_mul_exp h)
  change (R.semigroup t * activeColumns) (activeTag i) j =
    (activeColumns * NormedSpace.exp (t • pairGenerator k c q)) (activeTag i) j at he
  rw [Matrix.mul_apply, Matrix.mul_apply] at he
  have ht : Function.Injective activeTag := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp [activeTag] at hxy ⊢
  simpa [activeColumns, ht.eq_iff] using he

section ObservationLaw

variable {k : ℕ}

local instance : MeasurableSpace (IslandLinkedPair.State (k+2)) := ⊤
local instance : DiscreteMeasurableSpace (IslandLinkedPair.State (k+2)) := ⟨fun _ => trivial⟩
local instance : TopologicalSpace (IslandLinkedPair.State (k+2)) := ⊥
local instance : DiscreteTopology (IslandLinkedPair.State (k+2)) := ⟨rfl⟩
local instance : MeasurableSpace (IslandPair.State (k+2)) := ⊤
local instance : DiscreteMeasurableSpace (IslandPair.State (k+2)) := ⟨fun _ => trivial⟩
local instance : MeasurableSpace IslandPair.Category := ⊤
local instance : DiscreteMeasurableSpace IslandPair.Category := ⟨fun _ => trivial⟩

theorem observed_category (k : ℕ) (c q ρ : ℝ) (hc : 0 ≤ c) (hq : 0 ≤ q) (hρ : 0 ≤ ρ)
    (l : IslandLinkedPair.Site) (s : IslandLinkedPair.State (k+2)) (t : ℝ≥0) :
    let m := ((k : ℝ)+1)*q
    let A := IslandLinkedPair.chain (k+2) m c ρ (by positivity) hc hρ
    let C := categoryChain (k+2) m c (by positivity) hc
    let f := IslandPair.observe (k+2) ∘ IslandLinkedPair.observe l
    (A.jumpHoldLaw s).map (f ∘ A.observedState (t : ℝ)) =
      (C.semigroupChain t t.property).kernel (f s) := by
  intro m A C f
  let μ := A.jumpHoldLaw s
  let z := A.observedState (t : ℝ)
  have hz : Measurable z := A.measurable_observedState.comp (measurable_const.prodMk measurable_id)
  have h : μ.map z = (A.semigroupChain t t.property).kernel s := by
    apply Measure.ext_of_singleton
    intro x
    rw [A.observed_time_mass s x t, FinChain.kernel_apply_singleton]
    rfl
  have h₁ : A.Lumps (IslandLinkedPair.observe l) (IslandPair.chain (k+2) m c (by positivity) hc) :=
    IslandLinkedPair.observation_lumps (k+2) m c ρ (by positivity) hc hρ l
  have h₂ := pair_category_lumps (k+2) (by omega) m c
    (by change 0 ≤ ((k : ℝ)+1)*q; positivity) hc
  rw [← Measure.map_map (Measurable.of_discrete : Measurable f) hz, h]
  change ((A.semigroupChain t t.property).kernel s).map
    (IslandPair.observe (k+2) ∘ IslandLinkedPair.observe l) = _
  rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    h₁.map_semigroupChain_kernel (t:ℝ) t.property s,
    h₂.map_semigroupChain_kernel (t:ℝ) t.property (IslandLinkedPair.observe l s)]
  rfl

theorem survival_eq_phase_type (k : ℕ) (c q ρ : ℝ) (hc : 0 < c) (hq : 0 < q) (hρ : 0 ≤ ρ)
    (l : IslandLinkedPair.Site) (a b : Fin (k+2)) (t : ℝ≥0) :
    let m := ((k : ℝ)+1)*q
    let A := IslandLinkedPair.chain (k+2) m c ρ (by positivity) hc.le hρ
    let s := IslandLinkedPair.initial a b
    let i : Fin 2 := if a = b then 0 else 1
    (A.jumpHoldLaw s).real {p | IslandLinkedPair.observe l (A.observedState (t : ℝ) p) ≠ none} =
      (pairLaw k c q i (Ioi (t : ℝ))).toReal := by
  intro m A s i
  let C := categoryChain (k+2) m c (by dsimp [m]; positivity) hc.le
  let f := IslandPair.observe (k+2) ∘ IslandLinkedPair.observe l
  let z := A.observedState (t : ℝ)
  have hz : Measurable z := A.measurable_observedState.comp (measurable_const.prodMk measurable_id)
  have hf : Measurable f := Measurable.of_discrete
  have h : (A.jumpHoldLaw s).map (f ∘ z) = (C.semigroupChain t t.property).kernel (f s) :=
    observed_category k c q ρ hc.le hq.le hρ l s t
  have hfs : f s = activeTag i := by
    dsimp [f,s,i]
    rw [IslandLinkedPair.initial_observe]
    by_cases hab : a = b <;> simp [IslandPair.observe, activeTag, hab]
  have hset : (f ∘ z) ⁻¹' (↑({activeTag 0, activeTag 1} : Finset IslandPair.Category) :
      Set IslandPair.Category) =
      {p | IslandLinkedPair.observe l (A.observedState (t : ℝ) p) ≠ none} := by
    ext p
    change f (z p) ∈ ({activeTag 0, activeTag 1} : Finset IslandPair.Category) ↔ _
    unfold f z Function.comp
    cases h : IslandLinkedPair.observe l (A.observedState (t : ℝ) p) with
    | none => simp [IslandPair.observe, activeTag, h]
    | some _ => simp [IslandPair.observe, activeTag, h, em]
  rw [← hset, ← map_measureReal_apply (hf.comp hz) MeasurableSet.of_discrete,
    h, hfs, measureReal_def, ← sum_measure_singleton]
  rw [Finset.sum_pair (by decide : activeTag 0 ≠ activeTag 1)]
  simp only [FinChain.kernel_apply_singleton]
  change (ENNReal.ofReal (C.semigroup t (activeTag i) (activeTag 0)) +
    ENNReal.ofReal (C.semigroup t (activeTag i) (activeTag 1))).toReal = _
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  have hzero : (ENNReal.ofReal (C.semigroup t (activeTag i) (activeTag 0))).toReal =
      C.semigroup t (activeTag i) (activeTag 0) :=
    ENNReal.toReal_ofReal (C.semigroup_nonneg t.property _ _)
  have hone : (ENNReal.ofReal (C.semigroup t (activeTag i) (activeTag 1))).toReal =
      C.semigroup t (activeTag i) (activeTag 1) :=
    ENNReal.toReal_ofReal (C.semigroup_nonneg t.property _ _)
  refine (congrArg₂ (· + ·) hzero hone).trans ?_
  change (categoryChain (k+2) (((k : ℝ)+1)*q) c (by positivity) hc.le).semigroup t
      (activeTag i) (activeTag 0) +
    (categoryChain (k+2) (((k : ℝ)+1)*q) c (by positivity) hc.le).semigroup t
      (activeTag i) (activeTag 1) = _
  refine Eq.trans ?_ (IslandPairCalendarMarks.pair_tail k hc hq i t.property).symm
  simp only [category_active_semigroup k c q hc.le hq.le]
  unfold flowOutput
  rw [pow_zero, Matrix.one_mul]
  change _ = ∑ j : Fin 2, NormedSpace.exp ((t : ℝ) • pairGenerator k c q) i j * 1
  rw [Fin.sum_univ_two, mul_one, mul_one]

def resolved (k : ℕ) (l : IslandLinkedPair.Site) : Finset (IslandLinkedPair.State (k+2)) :=
  univ.filter fun x => IslandLinkedPair.observe l x = none

set_option maxHeartbeats 800000 in
theorem resolved_isClosed (k : ℕ) (m c ρ : ℝ) (hm : 0 ≤ m) (hc : 0 ≤ c) (hρ : 0 ≤ ρ)
    (l : IslandLinkedPair.Site) :
    (IslandLinkedPair.chain (k+2) m c ρ hm hc hρ).jumpChain.IsClosedSet (resolved k l) := by
  let A := IslandLinkedPair.chain (k+2) m c ρ hm hc hρ
  apply A.isClosedSet_jumpChain
  intro x hx y hy
  have hOx : IslandLinkedPair.observe l x = none := (mem_filter.mp hx).2
  have hOy : IslandLinkedPair.observe l y ≠ none := fun h => hy (mem_filter.mpr ⟨mem_univ y,h⟩)
  have hf := IslandLinkedPair.observation_lumps (k+2) m c ρ hm hc hρ l x (IslandLinkedPair.observe l y)
  have hzero : (IslandPair.chain (k+2) m c hm hc).Q none (IslandLinkedPair.observe l y) = 0 := by
    simp [IslandPair.chain, IslandPair.generator, IslandPair.eventRate]
  change (∑ z with IslandLinkedPair.observe l z = IslandLinkedPair.observe l y, A.Q x z) =
    (IslandPair.chain (k+2) m c hm hc).Q (IslandLinkedPair.observe l x)
      (IslandLinkedPair.observe l y) at hf
  rw [hOx, hzero] at hf
  have hnon (z : IslandLinkedPair.State (k+2))
      (hz : z ∈ univ.filter (fun z => IslandLinkedPair.observe l z = IslandLinkedPair.observe l y)) :
      0 ≤ A.Q x z := by
    apply A.off_diag_nonneg
    intro hz'
    subst z
    have hzy : IslandLinkedPair.observe l x = IslandLinkedPair.observe l y :=
      (mem_filter.mp hz).2
    exact hOy (hzy.symm.trans hOx)
  have hs : A.Q x y ≤ ∑ z with IslandLinkedPair.observe l z = IslandLinkedPair.observe l y, A.Q x z :=
    Finset.single_le_sum (f := A.Q x) hnon (by simp)
  have hne : x ≠ y := fun h => hOy (h ▸ hOx)
  exact le_antisymm (hs.trans_eq hf) (A.off_diag_nonneg _ _ hne)

theorem resolved_persists_ae (k : ℕ) (m c ρ : ℝ) (hm : 0 ≤ m) (hc : 0 ≤ c) (hρ : 0 ≤ ρ)
    (l : IslandLinkedPair.Site) (x : IslandLinkedPair.State (k+2)) :
    let A := IslandLinkedPair.chain (k+2) m c ρ hm hc hρ
    ∀ᵐ p ∂A.jumpHoldLaw x, ∀ s t : ℝ≥0, s ≤ t →
      IslandLinkedPair.observe l (A.observedState s p) = none →
      IslandLinkedPair.observe l (A.observedState t p) = none := by
  intro A
  classical
  have hs : ∀ᵐ p ∂A.jumpHoldLaw x, ∀ j, p.1 j ∈ resolved k l → p.1 (j+1) ∈ resolved k l := by
    unfold RateChain.jumpHoldLaw
    exact Measure.quasiMeasurePreserving_fst.ae ((resolved_isClosed k m c ρ hm hc hρ l).ae_stays_mem x)
  filter_upwards [hs, A.ae_jumpHoldLaw_tendsto_holdArrival x] with p hp hArr s t hst h0
  have hte : ∃ j : ℕ, ((t : ℝ) : WithTop ℝ) < A.holdArrival p (j+1) := by
    obtain ⟨j,hj⟩ := Filter.eventually_atTop.1 ((WithTop.tendsto_nhds_top_iff _).1 hArr (t : ℝ))
    exact ⟨j, hj (j+1) (Nat.le_succ j)⟩
  have hPast := A.horizonJumpCap_past (t:ℝ) p hte
  have hc : A.horizonJumpCap (s:ℝ) p ≤ A.horizonJumpCap (t:ℝ) p := by
    unfold RateChain.horizonJumpCap
    exact Nat.find_min' (A.exists_horizonCap_guard (s:ℝ) p)
      (Or.inl ((WithTop.coe_le_coe.mpr (show (s:ℝ) ≤ (t:ℝ) from hst)).trans_lt hPast))
  have hstart : p.1 (A.horizonJumpCap (s:ℝ) p) ∈ resolved k l := by
    exact mem_filter.mpr ⟨mem_univ _,h0⟩
  have ht : ∀ j ≥ A.horizonJumpCap (s:ℝ) p, p.1 j ∈ resolved k l := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact hstart
    | succ j _ h => exact hp j h
  exact (mem_filter.mp (ht _ hc)).2

end ObservationLaw

theorem height_moments_same (k : ℕ) (c q : ℝ) (hc : 0 < c) (hq : 0 < q) :
    (∫ x, x ∂pairLaw k c q 0) = ((k : ℝ)+2) / c ∧
    variance (fun x : ℝ => x) (pairLaw k c q 0) =
      ((k : ℝ)+2)^2 / c^2 + ((k : ℝ)+1) / (c*q) := by
  exact ⟨by rw [pairLaw_integral k hc hq]; rfl, pairLaw_variance_same k hc hq⟩

theorem height_moments_different (k : ℕ) (c q : ℝ) (hc : 0 < c) (hq : 0 < q) :
    (∫ x, x ∂pairLaw k c q 1) = ((k : ℝ)+2) / c + 1/(2*q) ∧
    variance (fun x : ℝ => x) (pairLaw k c q 1) =
      ((k : ℝ)+2)^2 / c^2 + ((k : ℝ)+1) / (c*q) + 1/(4*q^2) := by
  exact ⟨by rw [pairLaw_integral k hc hq]; rfl, pairLaw_variance_different k hc hq⟩

theorem length_moments_same (k : ℕ) (c q : ℝ) (hc : 0 < c) (hq : 0 < q) :
    (∫ x, IslandPairCalendarMarks.lengthBeforeMRCA x ∂pairLaw k c q 0) =
      2 * (((k : ℝ)+2) / c) ∧
    variance IslandPairCalendarMarks.lengthBeforeMRCA (pairLaw k c q 0) =
      4 * (((k : ℝ)+2)^2 / c^2 + ((k : ℝ)+1) / (c*q)) :=
  ⟨IslandPairCalendarMarks.homogeneous_length_mean k hc hq 0,
    IslandPairCalendarMarks.homogeneous_length_variance_same k hc hq⟩

theorem length_moments_different (k : ℕ) (c q : ℝ) (hc : 0 < c) (hq : 0 < q) :
    (∫ x, IslandPairCalendarMarks.lengthBeforeMRCA x ∂pairLaw k c q 1) =
      2 * (((k : ℝ)+2) / c + 1/(2*q)) ∧
    variance IslandPairCalendarMarks.lengthBeforeMRCA (pairLaw k c q 1) =
      4 * (((k : ℝ)+2)^2 / c^2 + ((k : ℝ)+1) / (c*q) + 1/(4*q^2)) :=
  ⟨IslandPairCalendarMarks.homogeneous_length_mean k hc hq 1,
    IslandPairCalendarMarks.homogeneous_length_variance_different k hc hq⟩

end Rhone.Statistics.IslandLinkedPairMoments
