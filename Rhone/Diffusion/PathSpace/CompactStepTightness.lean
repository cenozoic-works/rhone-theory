/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.PathSpace.NeutralStoppingIncrements
public import Mathlib.Topology.MetricSpace.Thickening

/-! # Tightness transfer to finite-support step paths -/

@[expose] public section

namespace Rhone.Diffusion
open Filter Topology MeasureTheory Set MarkovChain
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped ENNReal

private theorem compact_union_finite_near {E : Type*} [MetricSpace E] {K : Set E}
    (hK : IsCompact K) (F : ℕ → Set E) (hF : ∀ N, (F N).Finite) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hnear : ∀ᶠ n in atTop, F n ⊆ Metric.thickening (r n) K) :
    IsCompact (K ∪ ⋃ n, F n) := by
  classical
  apply isCompact_iff_finite_subcover.2
  intro J U hOpen hAll
  obtain ⟨A,hA⟩ := hK.elim_finite_subcover U hOpen ((subset_union_left).trans hAll)
  obtain ⟨δ,hδ,hthick⟩ := hK.exists_thickening_subset_open
    (isOpen_iUnion fun j => isOpen_iUnion fun _ => hOpen j) hA
  obtain ⟨B,hB⟩ := eventually_atTop.1 (hnear.and (hr.eventually_lt_const hδ))
  let early : Set E := ⋃ n ∈ Finset.range B, F n
  have he : early.Finite := (Finset.range B).finite_toSet.biUnion (fun n _ => hF n)
  have hsub : early ⊆ K ∪ ⋃ n, F n := by
    intro z hz
    obtain ⟨n,_,hn⟩ := Set.mem_iUnion₂.mp hz
    exact Or.inr (Set.mem_iUnion.mpr ⟨n,hn⟩)
  obtain ⟨A',hA'⟩ := he.isCompact.elim_finite_subcover U hOpen (hsub.trans hAll)
  refine ⟨A ∪ A', ?_⟩
  intro z hz
  have hsmall : (⋃ j ∈ A, U j) ⊆ ⋃ j ∈ A ∪ A', U j := by
    intro a ha
    obtain ⟨j,hj,hja⟩ := Set.mem_iUnion₂.mp ha
    exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_union_left A' hj, hja⟩
  have hlarge : (⋃ j ∈ A', U j) ⊆ ⋃ j ∈ A ∪ A', U j := by
    intro a ha
    obtain ⟨j,hj,hja⟩ := Set.mem_iUnion₂.mp ha
    exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_union_right A hj, hja⟩
  rcases hz with hzk | hzf
  · exact hsmall (hA hzk)
  · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hzf
    by_cases hnB : B ≤ n
    · exact hsmall (hthick (Metric.thickening_mono (hB n hnB).2.le K ((hB n hnB).1 hn)))
    · exact hlarge (hA' (Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (lt_of_not_ge hnB), hn⟩))

private theorem exists_small_radii
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {E : Type*} [MetricSpace E]
    (μ : ∀ N, Measure (Ω N)) (X Y : ∀ N, Ω N → E) {η : ℝ≥0∞}
    (hclose : ∀ d : ℝ, 0 < d → ∀ᶠ N in atTop, μ N {ω | d < dist (X N ω) (Y N ω)} ≤ η) :
    ∃ B : ℕ, ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
      ∀ n ≥ B, 0 ≤ r n ∧ μ n {ω | r n < dist (X n ω) (Y n ω)} ≤ η := by
  let A (n : ℕ) : Set ℝ := {r | 0 ≤ r ∧ μ n {ω | r < dist (X n ω) (Y n ω)} ≤ η}
  obtain ⟨B,hB⟩ := eventually_atTop.1 (hclose 1 one_pos)
  have hbounded (n : ℕ) : BddBelow (A n) := ⟨0, fun _ h => h.1⟩
  have hChoose (n : ℕ) : ∃ r : ℝ, 0 ≤ r ∧
      (B ≤ n → r ∈ A n ∧ r < sInf (A n) + 1 / ((n : ℝ)+1)) := by
    by_cases hn : B ≤ n
    · have hs : (A n).Nonempty := ⟨1,zero_le_one,hB n hn⟩
      obtain ⟨r,hr,hlt⟩ := exists_lt_of_csInf_lt hs
        (lt_add_of_pos_right (sInf (A n)) (by positivity : 0 < 1 / ((n : ℝ)+1)))
      exact ⟨r,hr.1,fun _ => ⟨hr,hlt⟩⟩
    · exact ⟨0,le_rfl,fun hh => (hn hh).elim⟩
  choose r hpos hr using hChoose
  refine ⟨B,r,?_,fun n hn => ⟨hpos n, (hr n hn).1.2⟩⟩
  have herr : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Nat.cast_add] using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
      (tendsto_add_atTop_nat 1)
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (hpos n)
  · intro a ha
    filter_upwards [eventually_ge_atTop B, hclose (a/2) (by positivity),
      herr.eventually_lt_const (show 0 < a/2 by positivity)] with n hn hnear herr'
    have hm : a/2 ∈ A n := ⟨by positivity,hnear⟩
    have hInf := csInf_le (hbounded n) hm
    linarith [(hr n hn).2]

set_option maxHeartbeats 1000000 in
theorem isTightMeasureSet_finiteRange_of_coupling
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : ∀ N, Measure (Ω N)) (X Y : ∀ N, Ω N → E)
    (hX : ∀ N, Measurable (X N)) (hY : ∀ N, Measurable (Y N))
    (hFinite : ∀ N, (Set.range (X N)).Finite)
    (hTight : IsTightMeasureSet (Set.range fun n => (μ n).map (Y n)))
    (hclose : ∀ η : ℝ≥0∞, 0 < η → ∀ d : ℝ, 0 < d →
      ∀ᶠ N in atTop, μ N {ω | d < dist (X N ω) (Y N ω)} ≤ η) :
    IsTightMeasureSet (Set.range fun n => (μ n).map (X n)) := by
  classical
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hTight ⊢
  intro η hη
  let ε := η/2
  have hε : 0 < ε := ENNReal.half_pos hη.ne'
  obtain ⟨K,hK,hbound⟩ := hTight ε hε
  obtain ⟨B,r,hr,hnear⟩ := exists_small_radii μ X Y (hclose ε hε)
  let R (n : ℕ) := r n + 1 / ((n : ℝ) + 1)
  have hR : Tendsto R atTop (𝓝 0) := by
    have he : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Nat.cast_add] using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
        (tendsto_add_atTop_nat 1)
    simpa only [zero_add] using hr.add he
  let G (n : ℕ) : Set E :=
    if B ≤ n then Set.range (X n) ∩ Metric.thickening (R n) K else Set.range (X n)
  have hFin (n : ℕ) : (G n).Finite := by
    unfold G
    split
    · exact (hFinite n).subset Set.inter_subset_left
    · exact hFinite n
  let L := K ∪ ⋃ n, G n
  have hL : IsCompact L := compact_union_finite_near hK G hFin hR (by
    filter_upwards [eventually_ge_atTop B] with n hn
    simp only [G, ite_eq_left hn]
    exact Set.inter_subset_right)
  refine ⟨L,hL,?_⟩
  rintro v ⟨n,rfl⟩
  have hPreK : μ n ((Y n) ⁻¹' Kᶜ) ≤ ε := by
    rw [← Measure.map_apply (hY n) hK.isClosed.measurableSet.compl]
    exact hbound _ (Set.mem_range_self n)
  rw [Measure.map_apply (hX n) hL.isClosed.measurableSet.compl]
  have hG (ω : Ω n) (hg : X n ω ∈ G n) : X n ω ∈ L :=
    Or.inr (Set.mem_iUnion.mpr ⟨n,hg⟩)
  by_cases hn : B ≤ n
  · have hsub : (X n) ⁻¹' Lᶜ ⊆
        (Y n) ⁻¹' Kᶜ ∪ {ω | r n < dist (X n ω) (Y n ω)} := by
      intro ω hω
      by_cases hy : Y n ω ∈ K
      · right
        change r n < dist (X n ω) (Y n ω)
        apply lt_of_not_ge
        intro hle
        apply hω
        apply hG
        simp only [G, ite_eq_left hn, Set.mem_inter_iff]
        refine ⟨Set.mem_range_self ω, Metric.mem_thickening_iff.mpr ⟨Y n ω,hy,?_⟩⟩
        exact hle.trans_lt (lt_add_of_pos_right _ (by positivity))
      · exact Or.inl hy
    exact ((measure_mono hsub).trans (measure_union_le _ _)).trans
      ((add_le_add hPreK (hnear n hn).2).trans_eq (ENNReal.add_halves _))
  · have hempty : (X n) ⁻¹' Lᶜ = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun ω hω => hω (hG ω ?_)
      simpa only [G, ite_eq_right hn] using Set.mem_range_self ω
    simp [hempty]

private theorem finiteGridRange {S : Type*} [Finite S] (f : S → ℝ) {T : ℝ}
    (hT : 0 < T) (h : ℝ) :
    (Set.range (fun (ω : ℕ → S) => integerGridPath h hT (fun k => f (ω k)))).Finite := by
  let m := ⌊T / h⌋₊
  let F (p : Fin (m + 1) → S) := finiteArrivalPath hT
    (fun i : Fin m => (↑(((i.val + 1 : ℕ) : ℝ) * h) : WithTop ℝ))
    (fun i : Fin (m + 1) => f (p i))
  apply (Set.finite_range F).subset
  rintro z ⟨ω,rfl⟩
  exact ⟨fun k => ω k.val, rfl⟩

set_option maxHeartbeats 1200000 in
private theorem gridLaw_tight_of_smallJumps
    {S : ℕ → Type*} [∀ N, Fintype (S N)] [∀ N, MeasurableSpace (S N)]
    [∀ N, DiscreteMeasurableSpace (S N)] [∀ N, DecidableEq (S N)]
    {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T ℝ)] [BorelSpace (D T ℝ)]
    (C : ∀ N, FinChain (S N)) (y : ∀ N, S N → ℝ) (c : ℕ → ℝ) (i : ∀ N, S N)
    (hclock : ∀ᶠ N in atTop, 0 < c N)
    (hinterp : IsTightMeasureSet (Set.range fun N =>
      ((chainPathLaw (C N) (y N) (c N) (i N)).map (restrictContinuousJ1 T) : Measure (D T ℝ))))
    (hjump : ∀ ε η : ℝ, 0 < ε → 0 < η → ∀ᶠ N in atTop,
      (C N).pathLaw (i N)
        {ω | ∃ k ≤ ⌊c N * T⌋₊, ε ≤ |y N (ω (k+1)) - y N (ω k)|}
      ≤ ENNReal.ofReal η) :
    IsTightMeasureSet (Set.range fun N => ((C N).pathLaw (i N)).map
      (fun ω => integerGridPath (1/c N) hT (fun k => y N (ω k)))) := by
  let μ (N : ℕ) := (C N).pathLaw (i N)
  let X (N : ℕ) (ω : ℕ → S N) := integerGridPath (1/c N) hT (fun k => y N (ω k))
  let Y (N : ℕ) (ω : ℕ → S N) := restrictContinuousJ1 T (rescaledPath (c N) (fun k => y N (ω k)))
  have hY (N : ℕ) : Measurable (Y N) :=
    (continuous_restrictContinuousJ1 hT.le).measurable.comp (measurable_rescaledPath (y N) (c N))
  apply isTightMeasureSet_finiteRange_of_coupling μ X Y
    (fun N => (measurable_integerGridPath _ hT).comp
      (Measurable.of_eval fun k => (Measurable.of_discrete (f := y N)).comp
        (measurable_pi_apply k))) hY
    (fun N => finiteGridRange (y N) hT (1/c N))
  · have heq (N : ℕ) : (μ N).map (Y N) =
        ((chainPathLaw (C N) (y N) (c N) (i N)).map (restrictContinuousJ1 T) : Measure (D T ℝ)) := by
      change (μ N).map (Y N) = ((μ N).map
        (fun ω => rescaledPath (c N) (fun k => y N (ω k)))).map (restrictContinuousJ1 T)
      rw [Measure.map_map (continuous_restrictContinuousJ1 hT.le).measurable
        (measurable_rescaledPath (y N) (c N))]
      rfl
    simpa only [heq] using hinterp
  · intro η hη ε hε
    by_cases hηtop : η = ⊤
    · exact Eventually.of_forall fun _ => by simp [hηtop]
    have hηr : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηtop
    filter_upwards [hclock,hjump ε η.toReal hε hηr] with N hNc hb
    rw [← ENNReal.ofReal_toReal hηtop]
    refine (measure_mono ?_).trans hb
    intro ω hw
    change ∃ k ≤ ⌊c N * T⌋₊, ε ≤ |y N (ω (k+1)) - y N (ω k)|
    by_contra! hn
    have he := dist_grid_rescaledPath_le_on_horizon hT hNc (fun k => y N (ω k))
      (fun k hk => (hn k hk).le)
    exact (not_lt_of_ge he) hw

noncomputable def wfGrid {T : ℝ} (hT : 0 < T) (N : ℕ) (ω : ℕ → Fin (N + 1)) : D T ℝ :=
  integerGridPath (1 / (N : ℝ)) hT (fun m => ((ω m : ℕ) : ℝ) / N)

theorem wfChain_compactJ1_rawPathLaw_tight {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T ℝ)] [BorelSpace (D T ℝ)] (i : ∀ N : ℕ, Fin (N + 1)) :
    IsTightMeasureSet (Set.range fun N => ((wfChain N).pathLaw (i N)).map (wfGrid hT N)) := by
  refine gridLaw_tight_of_smallJumps hT wfChain (fun N (j : Fin (N+1)) => ((j : ℕ) : ℝ)/N)
    (fun N => (N : ℝ)) i ?_ (wfChain_compactJ1_interpolatedPathLaw_tight hT.le i)
    (fun ε η hε hη => wfChain_eventually_small_maxJump i hT.le hε hη)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact_mod_cast hN

theorem moranChain_compactJ1_rawPathLaw_tight {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T ℝ)] [BorelSpace (D T ℝ)] (i : ∀ N : ℕ, Fin (N + 1)) :
    IsTightMeasureSet (Set.range fun N =>
      (moranChain_compactJ1_pathLaw hT N (i N) : Measure (D T ℝ))) := by
  change IsTightMeasureSet (Set.range fun N => ((moranChain N 1 one_pos).pathLaw (i N)).map
    (moranGrid hT N))
  refine gridLaw_tight_of_smallJumps hT (fun N => moranChain N 1 one_pos)
    (fun N (j : Fin (N+1)) => ((j : ℕ) : ℝ)/N) (fun N => (N : ℝ)^2/2) i ?_
    (moranChain_compactJ1_interpolatedPathLaw_tight hT.le i) ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
    positivity
  · intro ε η hε hη
    have htail := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually_lt_const hε
    filter_upwards [eventually_ge_atTop 1,htail] with N hN hn
    let μ := (moranChain N 1 one_pos).pathLaw (i N)
    have hnull : ∀ᵐ ω ∂μ, ¬ (∃ k ≤ ⌊(N : ℝ)^2/2 * T⌋₊,
        ε ≤ |((ω (k+1) : ℕ) : ℝ)/N - ((ω k : ℕ) : ℝ)/N|) := by
      filter_upwards [(moranChain N 1 one_pos).ae_pathLaw_step_ne_zero (i N)] with ω hω
      rintro ⟨k,_,hk⟩
      exact (not_le.mpr ((moranChain_abs_freq_change_le_of_ne_zero hN (hω k)).trans_lt hn)) hk
    have hz : μ {ω | ∃ k ≤ ⌊(N : ℝ)^2/2 * T⌋₊,
        ε ≤ |((ω (k+1) : ℕ) : ℝ)/N - ((ω k : ℕ) : ℝ)/N|} = 0 := by
      simpa only [not_not] using (ae_iff.mp hnull)
    exact hz.le.trans zero_le

end Rhone.Diffusion
