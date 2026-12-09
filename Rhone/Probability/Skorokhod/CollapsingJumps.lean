/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.Skorokhod.Evaluation
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # The J1 obstruction from two successive state changes in a shrinking window -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Topology
open External.RandomTrees.Skorokhod
open scoped ENNReal

variable {T : ℝ} {S : Type*} [MetricSpace S]

def HasTwoChanges (δ : ℝ) (f : D T S) : Prop :=
  ∃ a b c : Set.Icc (0 : ℝ) T, a ≤ b ∧ b ≤ c ∧ (c : ℝ) - (a : ℝ) ≤ δ ∧
    f a ≠ f b ∧ f b ≠ f c

theorem HasTwoChanges.mono {δ η : ℝ} {f : D T S} (h : HasTwoChanges δ f) (hle : δ ≤ η) :
    HasTwoChanges η f := by
  obtain ⟨a, b, c, hab, hbc, hw, hb, hc⟩ := h
  exact ⟨a, b, c, hab, hbc, hw.trans hle, hb, hc⟩

private theorem exists_left_const [DiscreteTopology S] (f : D T S)
    (t : Set.Icc (0 : ℝ) T) :
    ∃ (y : S) (ε : ℝ), 0 < ε ∧ ∀ u : Set.Icc (0 : ℝ) T,
      t > u → dist u t < ε → f u = y := by
  obtain ⟨y, hy⟩ := (isCadlag f).tendsto_nhdsLT t
  change Tendsto (fun u : Set.Icc (0 : ℝ) T => f u) (𝓝[<] t) (𝓝 y) at hy
  rw [nhds_discrete S, tendsto_pure] at hy
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhdsWithin_iff.mp hy
  exact ⟨y, ε, hε, fun u hu hd => he ⟨hd, hu⟩⟩

theorem exists_no_twoChanges_of_discrete [DiscreteTopology S] (f : D T S) :
    ∃ δ > 0, ¬ HasTwoChanges δ f := by
  classical
  by_contra! h
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  choose a b c hab hbc hw h₁ h₂ using fun n : ℕ => h (d n) (by dsimp [d]; positivity)
  obtain ⟨t, φ, hφ, ha⟩ := CompactSpace.tendsto_subseq a
  have hd : Tendsto (d ∘ φ) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  obtain ⟨y, εL, hεL, hleft⟩ := exists_left_const f t
  obtain ⟨εR, hεR, hright⟩ := exists_skorokhod_right_eq_on_interval f t
  let ε := min εL εR / 3
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hclose := (tendsto_iff_dist_tendsto_zero.1 ha).eventually_lt_const hε
  have hs := (hclose.and (hd.eventually_lt_const hε)).exists
  obtain ⟨n, ha', hd'⟩ := hs
  have hnear (u : Set.Icc (0 : ℝ) T) (hu₁ : a (φ n) ≤ u) (hu₂ : u ≤ c (φ n)) :
      dist u t < min εL εR := by
    have hdist : dist (a (φ n)) t < ε := ha'
    have hc' : (c (φ n) : ℝ) - (a (φ n) : ℝ) < ε :=
      (hw (φ n)).trans_lt hd'
    have hu₁' : (a (φ n) : ℝ) ≤ (u : ℝ) := hu₁
    have hu₂' : (u : ℝ) ≤ (c (φ n) : ℝ) := hu₂
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt] at hdist ⊢
    dsimp [ε] at hdist hc'
    constructor <;> linarith [min_le_left εL εR, min_le_right εL εR]
  have hlocalLeft (u : Set.Icc (0 : ℝ) T) (hu₁ : a (φ n) ≤ u) (hu₂ : u ≤ c (φ n))
      (hu : u < t) : f u = y :=
    hleft u hu ((hnear u hu₁ hu₂).trans_le (min_le_left _ _))
  have hlocalRight (u : Set.Icc (0 : ℝ) T) (hu₁ : a (φ n) ≤ u) (hu₂ : u ≤ c (φ n))
      (hu : t ≤ u) : f u = f t := by
    rcases hu.eq_or_lt with rfl | hu
    · rfl
    · have hh := (hnear u hu₁ hu₂).trans_le (min_le_right _ _)
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt] at hh
      exact hright u hu (by linarith [hh.2])
  by_cases ht : b (φ n) < t
  · exact h₁ (φ n) ((hlocalLeft _ le_rfl ((hab _).trans (hbc _)) ((hab _).trans_lt ht)).trans
      (hlocalLeft _ (hab _) (hbc _) ht).symm)
  · exact h₂ (φ n) ((hlocalRight _ (hab _) (hbc _) (le_of_not_gt ht)).trans
      (hlocalRight _ ((hab _).trans (hbc _)) le_rfl ((le_of_not_gt ht).trans (hbc _))).symm)

private theorem exists_eq_of_dist_lt [Finite S] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y : S, dist x y < ε → x = y := by
  classical
  cases isEmpty_or_nonempty S with
  | inl hs => exact ⟨1, zero_lt_one, fun x => isEmptyElim x⟩
  | inr hs =>
    let : Fintype S := Fintype.ofFinite S
    let cost (p : S × S) := if p.1 = p.2 then 1 else dist p.1 p.2
    have hp (p : S × S) : 0 < cost p := by
      unfold cost
      split_ifs with h
      · exact zero_lt_one
      · exact dist_pos.mpr h
    have hn : (Finset.univ : Finset (S × S)).Nonempty := Finset.univ_nonempty
    refine ⟨Finset.univ.inf' hn cost,
      (Finset.lt_inf'_iff hn).2 (fun p _ => hp p), ?_⟩
    intro x y hxy
    by_contra hne
    have hh := Finset.inf'_le cost (Finset.mem_univ (x, y))
    change Finset.univ.inf' hn cost ≤ cost (x, y) at hh
    rw [show cost (x, y) = dist x y by simp [cost, hne]] at hh
    exact (not_lt_of_ge hh) hxy

theorem IsCompact.exists_no_twoChanges [Finite S] {K : Set (D T S)} (hK : IsCompact K) :
    ∃ δ > 0, ∀ f ∈ K, ¬ HasTwoChanges δ f := by
  classical
  by_contra! h
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  choose f hf a b c hab hbc hw h₁ h₂ using fun n : ℕ => h (d n) (by dsimp [d]; positivity)
  obtain ⟨g, _, φ, hφ, hg⟩ := hK.tendsto_subseq hf
  obtain ⟨δ, hδ, hgood⟩ := exists_no_twoChanges_of_discrete g
  obtain ⟨ε, hε, heq⟩ := exists_eq_of_dist_lt (S := S)
  obtain ⟨σ, htime, hvalue⟩ := tendsto_iff_exists_timeChange.mp hg
  have hd : Tendsto (d ∘ φ) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have hε' : 0 < δ / 4 := by positivity
  have hs := ((htime.eventually_lt_const hε').and
      ((hvalue.eventually_lt_const hε).and (hd.eventually_lt_const hε'))).exists
  obtain ⟨n, htn, hvn, hdn⟩ := hs
  let a' := (σ n).symm (a (φ n))
  let b' := (σ n).symm (b (φ n))
  let c' := (σ n).symm (c (φ n))
  have hval (u : Set.Icc (0 : ℝ) T) : f (φ n) (σ n u) = g u := by
    apply heq
    have hbdd : BddAbove (Set.range fun t => dist ((f ∘ φ) n (σ n t)) (g t)) := by
      simpa only [dist_comm] using bddAbove_range_dist g ((f ∘ φ) n) (σ n)
    exact (le_ciSup hbdd u).trans_lt hvn
  have hdis (u : Set.Icc (0 : ℝ) T) : |((σ n u : ℝ)) - u| < δ / 4 := by
    have hT : 0 ≤ T := u.property.1.trans u.property.2
    have hbdd : BddAbove (Set.range fun t : Set.Icc (0 : ℝ) T => |((σ n t : ℝ)) - t|) :=
      ⟨T, by
        intro x hx
        obtain ⟨t, ht⟩ := hx
        rw [← ht]
        exact TimeChange.abs_sub_le (σ n) hT t⟩
    exact (le_ciSup hbdd u).trans_lt htn
  have hab' : a' ≤ b' := (σ n).symm.monotone (hab (φ n))
  have hbc' : b' ≤ c' := (σ n).symm.monotone (hbc (φ n))
  have hw' : (c' : ℝ) - (a' : ℝ) ≤ δ := by
    have hda := hdis a'
    have hdc := hdis c'
    have hdistA : σ n a' = a (φ n) := (σ n).apply_symm_apply _
    have hdistC : σ n c' = c (φ n) := (σ n).apply_symm_apply _
    rw [hdistA, abs_lt] at hda
    rw [hdistC, abs_lt] at hdc
    have hwidth : (c (φ n) : ℝ) - (a (φ n) : ℝ) < δ / 4 :=
      (hw (φ n)).trans_lt hdn
    linarith
  have ha' : f (φ n) (a (φ n)) = g a' := by simpa [a'] using hval a'
  have hb' : f (φ n) (b (φ n)) = g b' := by simpa [b'] using hval b'
  have hc' : f (φ n) (c (φ n)) = g c' := by simpa [c'] using hval c'
  exact hgood ⟨a', b', c', hab', hbc', hw',
    fun he => h₁ (φ n) (ha'.trans (he.trans hb'.symm)),
    fun he => h₂ (φ n) (hb'.trans (he.trans hc'.symm))⟩

theorem not_tendsto_j1_of_frequently_twoChanges [Finite S] {f : ℕ → D T S} {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) (hf : ∃ᶠ n in atTop, HasTwoChanges (d n) (f n))
    (g : D T S) : ¬ Tendsto f atTop (𝓝 g) := by
  intro h
  have hc := h.isCompact_insert_range
  obtain ⟨δ, hδ, hgood⟩ := IsCompact.exists_no_twoChanges hc
  have hf' := hf.and_eventually (hd.eventually_lt_const hδ)
  obtain ⟨n, hn, hdn⟩ := hf'.exists
  exact hgood (f n) (Set.mem_insert_of_mem _ ⟨n, rfl⟩) (hn.mono hdn.le)

open MeasureTheory in
theorem not_isTightMeasureSet_of_frequently_twoChanges [Finite S]
    [MeasurableSpace (D T S)] (μ : ℕ → Measure (D T S)) {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) {p : ℝ≥0∞} (hp : 0 < p)
    (hprob : ∃ᶠ n in atTop, p ≤ μ n {f | HasTwoChanges (d n) f}) :
    ¬ IsTightMeasureSet (Set.range μ) := by
  intro htight
  obtain ⟨q, hq, hqp⟩ := exists_between hp
  obtain ⟨K, hK, hKprob⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    htight q hq
  obtain ⟨δ, hδ, hgood⟩ := IsCompact.exists_no_twoChanges hK
  obtain ⟨n, hn, hdn⟩ := (hprob.and_eventually (hd.eventually_lt_const hδ)).exists
  have hsub : {f | HasTwoChanges (d n) f} ⊆ Kᶜ := by
    intro f hf hmem
    exact hgood f hmem (hf.mono hdn.le)
  exact (not_le_of_gt hqp) (hn.trans ((measure_mono hsub).trans (hKprob _ ⟨n, rfl⟩)))

theorem exists_not_mem_closure_twoChanges [Finite S] (g : D T S) :
    ∃ δ > 0, g ∉ closure {f | HasTwoChanges δ f} := by
  by_contra! h
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hpos (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose f hf hdist using fun n =>
    Metric.mem_closure_iff.1 (h (d n) (hpos n)) (d n) (hpos n)
  have ht : Tendsto f atTop (𝓝 g) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => by rw [dist_comm]; exact (hdist n).le) hd
  exact not_tendsto_j1_of_frequently_twoChanges hd (Frequently.of_forall hf) g ht

open MeasureTheory in
theorem not_tendsto_probabilityMeasure_j1_of_frequently_twoChanges [Finite S]
    [MeasurableSpace (D T S)] [BorelSpace (D T S)]
    (μ : ℕ → ProbabilityMeasure (D T S)) {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) {p : ℝ≥0∞} (hp : 0 < p)
    (hprob : ∃ᶠ n in atTop, p ≤ (μ n : Measure (D T S)) {f | HasTwoChanges (d n) f})
    (ν : ProbabilityMeasure (D T S)) : ¬ Tendsto μ atTop (𝓝 ν) := by
  intro h
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let K (n : ℕ) : Set (D T S) := closure {f | HasTwoChanges (ε n) f}
  have he_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hK (n : ℕ) : IsClosed (K n) := isClosed_closure
  have hanti : Antitone K := by
    intro n m hnm
    apply closure_mono
    intro f hf
    exact hf.mono (one_div_le_one_div_of_le (by positivity) (by
      have hnm' : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
      linarith))
  have hKempty : (⋂ n, K n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro f hf
    obtain ⟨δ, hδ, hloc⟩ := exists_not_mem_closure_twoChanges f
    obtain ⟨n, hn⟩ := (he_lim.eventually_lt_const hδ).exists
    apply hloc
    apply closure_mono (s := {f | HasTwoChanges (ε n) f})
    · exact fun f hf => hf.mono hn.le
    · exact Set.mem_iInter.1 hf n
  have hbound (m : ℕ) : p ≤ (ν : Measure (D T S)) (K m) := by
    apply le_trans _ (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h (hK m))
    refine le_limsup_of_frequently_le ?_ ⟨⊤, Eventually.of_forall fun _ => le_top⟩
    refine (hprob.and_eventually (hd.eventually_lt_const (hpos m))).mono ?_
    rintro n ⟨hn, hdn⟩
    refine hn.trans (measure_mono (Set.Subset.trans ?_ subset_closure))
    exact fun f hf => hf.mono hdn.le
  have hzero : Tendsto (fun n => (ν : Measure (D T S)) (K n)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (μ := (ν : Measure (D T S)))
      (fun n => (hK n).measurableSet.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rw [hKempty, measure_empty] at ht
    exact ht
  obtain ⟨n, hn⟩ := (hzero.eventually_lt_const hp).exists
  exact (not_lt_of_ge (hbound n)) hn

end Rhone.MarkovChain
