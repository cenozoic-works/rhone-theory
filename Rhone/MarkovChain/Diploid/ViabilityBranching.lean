/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Dynamics.DiploidSelection
public import Rhone.MarkovChain.WrightFisher.SelectedWrightFisherBranching
public import Rhone.MarkovChain.PoissonBranchingExtinction
public import Rhone.MarkovChain.Hitting

/-! # Rare-founder branching limit for diploid viability selection -/

@[expose] public section

namespace Rhone.MarkovChain.ClassicalBranching

open Rhone.Dynamics Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology NNReal

private theorem selStep_mem {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Set.Icc 0 1) : selStep a b 1 x ∈ Set.Icc 0 1 := by
  have hq : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have h := meanFit_pos ha hb zero_lt_one hx.1 hx.2
  unfold selStep
  have hxq : 0 ≤ x * (1 - x) * b := mul_nonneg (mul_nonneg hx.1 hq) hb.le
  refine ⟨div_nonneg (add_nonneg (by positivity) hxq) h.le, (div_le_one h).2 ?_⟩
  have hrem : 0 ≤ x * (1 - x) * b + (1 - x) ^ 2 := add_nonneg hxq (sq_nonneg _)
  unfold meanFit
  linarith

noncomputable def diploidViabilityChain (N : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    FinChain (Fin (2 * N + 1)) where
  P i j := binomRow (2 * N) (selStep a b 1 ((i : ℝ) / (2 * N : ℕ))) j
  nonneg i j := by
    have hx : (i : ℝ) / (2 * N : ℕ) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      by_cases hN : N = 0
      · simp [hN]
      · exact (div_le_one (by positivity : (0 : ℝ) < (2 * N : ℕ))).2
          (by exact_mod_cast Fin.is_le i)
    exact binomRow_nonneg (selStep_mem ha hb hx).1 (selStep_mem ha hb hx).2 j
  row_sum i := by
    rw [Fin.sum_univ_eq_sum_range]
    exact sum_binomRow _ _

theorem tendsto_diploidViability_intensity (a b : ℝ) (i : ℕ) :
    Tendsto (fun N : ℕ => (2 * N : ℕ) * selStep a b 1 ((i : ℝ) / (2 * N : ℕ)))
      atTop (𝓝 (b * i)) := by
  have hcopies : Tendsto (fun N : ℕ => 2 * N) atTop atTop := tendsto_atTop_mono
    (fun N => by change N ≤ 2 * N; omega) tendsto_id
  let x : ℕ → ℝ := fun N => (i : ℝ) / (2 * N : ℕ)
  have hx : Tendsto x atTop (𝓝 0) := by
    simpa [x, div_eq_mul_inv, one_div] using
      (tendsto_one_div_atTop_nhds_zero_nat.comp hcopies).const_mul (i : ℝ)
  have hq := hx.const_sub (1 : ℝ)
  have hd : Tendsto (fun N => meanFit a b 1 (x N)) atTop (𝓝 1) := by
    simpa [meanFit] using
      ((((hx.pow 2).mul_const a).add (((hx.const_mul 2).mul hq).mul_const b)).add
        ((hq.pow 2).mul_const 1))
  have hu : Tendsto (fun N => (i : ℝ) * (x N * a + (1 - x N) * b)) atTop (𝓝 (b * i)) := by
    simpa [mul_comm] using ((hx.mul_const a).add (hq.mul_const b)).const_mul (i : ℝ)
  have ht := hu.div hd one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : ((2 * N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change (i : ℝ) * (x N * a + (1 - x N) * b) / meanFit a b 1 (x N) = _
  dsimp only [x, selStep]
  rw [← mul_div_assoc]
  congr 1
  field_simp

theorem tendsto_diploidViability_expect (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (i : ℕ) :
    Tendsto (fun N => (diploidViabilityChain N a b ha hb).expect (fun j => (j : ℝ))
      (clampCount (2 * N) i)) atTop (𝓝 (b * i)) := by
  apply (tendsto_diploidViability_intensity a b i).congr'
  filter_upwards [eventually_ge_atTop i] with N hi
  have hcount : i ≤ 2 * N := by omega
  rw [FinChain.expect_apply]
  let p := selStep a b 1 ((i : ℝ) / (2 * N : ℕ))
  change (2 * N : ℕ) * p = ∑ j : Fin (2 * N + 1),
    binomRow (2 * N) (selStep a b 1 ((clampCount (2 * N) i : ℝ) / (2 * N : ℕ))) j * (j : ℝ)
  simp only [clampCount, min_eq_left hcount]
  rw [Fin.sum_univ_eq_sum_range (f := fun j => binomRow (2 * N) p j * (j : ℝ)),
    sum_binomRow_mul]

private theorem tendsto_diploidViability_step (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (i j : ℕ) :
    Tendsto (fun N =>
      ((finiteCountProcess (diploidViabilityChain N a b ha hb)).step i).real {j})
      atTop (𝓝 (((poissonBranching (Real.log b)).step i).real {j})) := by
  have hpm : ((poissonBranching (Real.log b)).step i).real {j} =
      poissonCountWeight (b * i) j := by
    let rate : ℝ≥0 := ⟨Real.exp (Real.log b) * i, by positivity⟩
    change (poissonMeasure rate).real {j} = _
    rw [poissonMeasure_real_singleton]
    change poissonCountWeight (Real.exp (Real.log b) * i) j = _
    rw [Real.exp_log hb]
  rw [hpm]
  have hcopies : Tendsto (fun N : ℕ => 2 * N) atTop atTop := tendsto_atTop_mono
    (fun N => by change N ≤ 2 * N; omega) tendsto_id
  apply (tendsto_binomRow_of_intensity (fun N => 2 * N) _ j hcopies
    (tendsto_diploidViability_intensity a b i)).congr'
  filter_upwards [eventually_ge_atTop i, eventually_ge_atTop j] with N hi hj
  have hci : i ≤ 2 * N := by omega
  have hcj : j ≤ 2 * N := by omega
  rw [finiteCountProcess_step_real, dite_eq_left hcj]
  simp [diploidViabilityChain, clampCount, min_eq_left hci]

theorem diploid_viability_prefix_total_variation (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (x t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ A : Set (Fin (t + 1) → ℕ),
      |(prefixLaw (finiteCountProcess (diploidViabilityChain N a b ha hb)) x t).real A -
       (prefixLaw (poissonBranching (Real.log b)) x t).real A| < ε := by
  apply eventually_uniform_event_of_tendsto_singleton _ _
    (Eventually.of_forall fun _ => inferInstance) _ hε
  intro w
  have hprefix (P : DiscreteProcess ℕ) : (prefixLaw P x t).real {w} =
      (P.pathLaw x).real {ω | ∀ i ≤ t, ω i = w (clampCount t i)} := by
    have hm : Measurable (fun (ω : ℕ → ℕ) (j : Fin (t + 1)) => ω j.val) :=
      measurable_pi_iff.mpr fun j => measurable_pi_apply j.val
    rw [prefixLaw, map_measureReal_apply hm (measurableSet_singleton w)]
    congr 1
    ext ω
    change (fun (i : Fin (t + 1)) => ω i.val) = w ↔ _
    constructor
    · intro h i hi
      simpa [clampCount, min_eq_left hi] using congrFun h (clampCount t i)
    · intro h
      funext i
      exact (h i.val (Nat.lt_succ_iff.mp i.isLt)).trans (congrArg w (clampCount_finVal i))
  simp only [hprefix, DiscreteProcess.pathLaw_real_cylinder]
  apply Tendsto.const_mul
  exact tendsto_finsetProd (range t) fun i _ => tendsto_diploidViability_step a b ha hb _ _

noncomputable def diploidViabilityCountPrefix (N : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (x t : ℕ) : Measure (Fin (t + 1) → ℕ) :=
  ((diploidViabilityChain N a b ha hb).pathLaw (clampCount (2 * N) x)).map
    (fun ω (i : Fin (t + 1)) => (ω i.val).val)

theorem diploid_viability_branching_approximation (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (x t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ A : Set (Fin (t + 1) → ℕ),
      |(diploidViabilityCountPrefix N a b ha hb x t).real A -
       (prefixLaw (poissonBranching (Real.log b)) x t).real A| < ε := by
  filter_upwards [eventually_ge_atTop x,
    diploid_viability_prefix_total_variation a b ha hb x t hε] with N hx hN
  have he : (clampCount (2 * N) x).val = x := min_eq_left (by omega)
  have hm : Measurable (fun (ω : ℕ → Fin (2 * N + 1)) (i : ℕ) => (ω i).val) :=
    measurable_pi_iff.mpr fun i => Measurable.of_discrete.comp (measurable_pi_apply i)
  have hp : Measurable (fun (ω : ℕ → ℕ) (i : Fin (t + 1)) => ω i.val) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.val
  have hmap : diploidViabilityCountPrefix N a b ha hb x t =
      prefixLaw (finiteCountProcess (diploidViabilityChain N a b ha hb)) x t := by
    unfold prefixLaw
    nth_rw 2 [← he]
    rw [← map_pathLaw_finiteCountProcess, Measure.map_map hp hm]
    rfl
  rwa [hmap]

/-- Source: orr_betancourt2001, p. 875. -/
theorem diploid_dominance_branching_approximation {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h)
    (x t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ A : Set (Fin (t + 1) → ℕ),
      |(diploidViabilityCountPrefix N (1 + s) (1 + h * s) (by positivity)
          (by positivity) x t).real A -
        (prefixLaw (poissonBranching (Real.log (1 + h * s))) x t).real A| < ε :=
  diploid_viability_branching_approximation _ _ (by positivity) (by positivity) x t hε

private theorem critical_finiteExtinctionProb_tendsto :
    Tendsto (finiteExtinctionProb 0) atTop (𝓝 1) := by
  let f : ℝ → ℝ := fun r => Real.exp (r - 1)
  have hmono : Monotone f := fun _ _ h => Real.exp_le_exp.mpr (sub_le_sub_right h 1)
  have hseq : Monotone (fun t : ℕ => f^[t] 0) :=
    hmono.monotone_iterate_of_le_map (Real.exp_pos _).le
  have hf1 : f 1 = 1 := by simp [f]
  have hle (t : ℕ) : f^[t] 0 ≤ 1 := by
    induction t with
    | zero => simp
    | succ t ih => rw [Function.iterate_succ_apply', ← hf1]; exact hmono ih
  have hbdd : BddAbove (Set.range (fun t : ℕ => f^[t] 0)) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact hle n⟩
  have hlim := tendsto_atTop_ciSup hseq hbdd
  let L := ⨆ n : ℕ, f^[n] 0
  have hcont : Continuous f := by dsimp [f]; fun_prop
  have hfix : Real.exp (L - 1) = L := isFixedPt_of_tendsto_iterate hlim hcont.continuousAt
  have hL : L = 1 := by
    by_contra hn
    have hx := Real.add_one_lt_exp (sub_ne_zero.mpr hn)
    linarith
  have hlim' : Tendsto (fun t : ℕ => f^[t] 0) atTop (𝓝 L) := hlim
  rw [hL] at hlim'
  have hf : offspringPGF 0 = f := by
    funext r
    simp [offspringPGF, f]
  unfold finiteExtinctionProb
  rw [hf]
  exact hlim'

private theorem diploidViability_absorbing_zero (N : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (diploidViabilityChain N a b ha hb).IsAbsorbing 0 := by
  change binomRow (2 * N) (selStep a b 1 (((0 : Fin (2 * N + 1)) : ℝ) / (2 * N : ℕ)))
    ((0 : Fin (2 * N + 1)) : ℕ) = 1
  simp [binomRow, selStep, meanFit]

private theorem diploidViability_absorbing_last {N : ℕ} (hN : 0 < N)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (diploidViabilityChain N a b ha hb).IsAbsorbing (Fin.last (2 * N)) := by
  have hden : ((2 * N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change binomRow (2 * N) (selStep a b 1 ((2 * N : ℕ) / (2 * N : ℕ))) (2 * N) = 1
  rw [div_self hden]
  simp [binomRow, selStep, meanFit, ha.ne']

private theorem diploidViabilityCountPrefix_zero_eq (N : ℕ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (x t : ℕ) :
    (diploidViabilityCountPrefix N a b ha hb x t).real {w | w (Fin.last t) = 0} =
      (diploidViabilityChain N a b ha hb).stepN t (clampCount (2 * N) x) 0 := by
  have hm : Measurable (fun (ω : ℕ → Fin (2 * N + 1)) (i : Fin (t + 1)) => (ω i.val).val) :=
    measurable_pi_iff.mpr fun i => Measurable.of_discrete.comp (measurable_pi_apply i.val)
  rw [diploidViabilityCountPrefix, map_measureReal_apply hm MeasurableSet.of_discrete,
    ← FinChain.pathLaw_real_eval]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.val_last]
  exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩

private theorem diploid_critical_stepN_zero_tendsto (a : ℝ) (ha : 0 < a) (x t : ℕ) :
    Tendsto (fun N => (diploidViabilityChain N a 1 ha zero_lt_one).stepN t
      (clampCount (2 * N) x) 0) atTop (𝓝 (finiteExtinctionProb 0 t ^ x)) := by
  let A : Set (Fin (t + 1) → ℕ) := {w | w (Fin.last t) = 0}
  have hP : (prefixLaw (poissonBranching 0) x t).real A = finiteExtinctionProb 0 t ^ x := by
    have hm : Measurable (fun (ω : ℕ → ℕ) (i : Fin (t + 1)) => ω i.val) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply i.val
    rw [prefixLaw, map_measureReal_apply hm MeasurableSet.of_discrete]
    exact poissonBranching_path_zero 0 x t
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [diploid_viability_branching_approximation a 1 ha zero_lt_one x t hε]
    with N hN
  have ht := hN A
  rw [Real.log_one, diploidViabilityCountPrefix_zero_eq, hP] at ht
  rwa [Real.dist_eq]

theorem tendsto_recessive_diploidViability_fixation (a : ℝ) (ha : 0 < a) (x : ℕ) :
    Tendsto (fun N => ((diploidViabilityChain N a 1 ha zero_lt_one).pathLaw
      (clampCount (2 * N) x)).real {ω | ∃ n, ω n = Fin.last (2 * N)}) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun z hz => Eventually.of_forall fun N =>
    hz.trans_le measureReal_nonneg, fun ε hε => ?_⟩
  have hcritical : Tendsto (fun t => finiteExtinctionProb 0 t ^ x) atTop (𝓝 1) := by
    simpa only [one_pow] using critical_finiteExtinctionProb_tendsto.pow x
  obtain ⟨t, ht⟩ := (hcritical.eventually (lt_mem_nhds (show 1 - ε / 2 < 1 by linarith))).exists
  filter_upwards [eventually_ge_atTop 1, (diploid_critical_stepN_zero_tendsto a ha x t).eventually
    (lt_mem_nhds (show 1 - ε / 2 < finiteExtinctionProb 0 t ^ x from ht))] with N hN hstep
  let C := diploidViabilityChain N a 1 ha zero_lt_one
  let i := clampCount (2 * N) x
  let last := Fin.last (2 * N)
  have hN' : 0 < N := by omega
  have hlast : C.IsAbsorbing last := diploidViability_absorbing_last hN' a 1 ha zero_lt_one
  have hzero : C.IsAbsorbing 0 := diploidViability_absorbing_zero N a 1 ha zero_lt_one
  have hne : (0 : Fin (2 * N + 1)) ≠ last := by
    intro e
    have h := congrArg Fin.val e
    simp [last] at h
    omega
  have hsum (n : ℕ) : C.stepN n i 0 + C.stepN n i last ≤ 1 := by
    have h := C.survival_add_sum {0, last} n i
    simp only [Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton] at h
    linarith [C.survival_nonneg {0, last} n i]
  have hlim := (FinChain.tendsto_stepN_absorbProb hzero i).add
    (FinChain.tendsto_stepN_absorbProb hlast i)
  have hs : C.absorbProb 0 i + C.absorbProb last i ≤ 1 := le_of_tendsto' hlim hsum
  have hb : C.stepN t i 0 ≤ C.absorbProb 0 i := le_ciSup (C.bddAbove_stepN i 0) t
  change (C.pathLaw i).real {ω | ∃ n, ω n = last} < ε
  rw [FinChain.pathLaw_hit_eq_absorbProb hlast]
  change 1 - ε / 2 < C.stepN t i 0 at hstep
  linarith

end Rhone.MarkovChain.ClassicalBranching
