/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ARG.SampledPair
public import Rhone.Coalescent.TwoLocusArgSampler

/-! # The Laplace transform of a selected pair in the full interval ARG -/

@[expose] public section

namespace Rhone.Coalescent.IntervalProcess

open MeasureTheory ProbabilityTheory SmcSupport Rhone.MarkovChain Filter Topology
open scoped ENNReal

theorem eventKernel_lintegral_time_mul_marker (R : ℝ) (z : AugmentedState) (hm : 2 ≤ z.1.2.2.1)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) {g : Event → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w, f w.1.1 * g w.2.2 ∂eventKernel false R z =
      (∫⁻ u, f (z.1.1 - Real.log u / (totalRate false R z.1 : ℝ)) ∂unitUniform) *
        ∫⁻ w, g w.2.2 ∂eventKernel false R z := by
  classical
  set lam := (totalRate false R z.1 : ℝ) with hlam
  have hF : Measurable fun w : AugmentedState => f w.1.1 * g w.2.2 :=
    (hf.comp measurable_fst.fst).mul (hg.comp measurable_snd.snd)
  have hG : Measurable fun w : AugmentedState => g w.2.2 := hg.comp measurable_snd.snd
  have htime : ∀ (a : ActionIndex z.1) (v : ℝ × ℝ),
      (argActionStep R z a v).1.1 = z.1.1 - Real.log v.1 / lam := by
    intro a v
    cases a <;> rfl
  have hstate : ∀ (a : ActionIndex z.1) (v : ℝ × ℝ),
      g (argActionStep R z a v).2.2 = g (argActionStep R z a (1, v.2)).2.2 := by
    intro a v
    cases a <;> rfl
  have hGa : ∀ a : ActionIndex z.1, Measurable fun v2 : ℝ => g (argActionStep R z a (1, v2)).2.2 :=
    fun a => hg.comp (measurable_snd.snd.comp
      ((argActionStep_measurable R z a).comp (measurable_const.prodMk measurable_id)))
  have hft : Measurable fun u : ℝ => f (z.1.1 - Real.log u / lam) :=
    hf.comp (measurable_const.sub (Real.measurable_log.div_const _))
  have hone : ∀ a : ActionIndex z.1,
      ∫⁻ w, f w.1.1 * g w.2.2 ∂(unitUniform.prod unitUniform).map (argActionStep R z a) =
        (∫⁻ u, f (z.1.1 - Real.log u / lam) ∂unitUniform) *
          ∫⁻ v2, g (argActionStep R z a (1, v2)).2.2 ∂unitUniform := by
    intro a
    rw [lintegral_map hF (argActionStep_measurable R z a)]
    have e : ∀ v : ℝ × ℝ, f (argActionStep R z a v).1.1 * g (argActionStep R z a v).2.2 =
        f (z.1.1 - Real.log v.1 / lam) * g (argActionStep R z a (1, v.2)).2.2 := fun v => by
      rw [htime a v, hstate a v]
    rw [lintegral_congr e]
    exact lintegral_prod_mul (f := fun u => f (z.1.1 - Real.log u / lam))
      (g := fun v2 => g (argActionStep R z a (1, v2)).2.2) hft.aemeasurable (hGa a).aemeasurable
  have htwo : ∀ a : ActionIndex z.1,
      ∫⁻ w, g w.2.2 ∂(unitUniform.prod unitUniform).map (argActionStep R z a) =
        ∫⁻ v2, g (argActionStep R z a (1, v2)).2.2 ∂unitUniform := by
    intro a
    rw [lintegral_map hG (argActionStep_measurable R z a), lintegral_congr (hstate a)]
    have e2 := lintegral_prod_mul (μ := unitUniform) (ν := unitUniform)
      (f := fun _ : ℝ => (1 : ℝ≥0∞)) (g := fun v2 => g (argActionStep R z a (1, v2)).2.2)
      aemeasurable_const (hGa a).aemeasurable
    simp only [one_mul, lintegral_one, measure_univ] at e2
    exact e2
  rw [eventKernel_ARG_action_mixture R z (by omega), lintegral_finsetSum_measure,
    lintegral_finsetSum_measure, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [lintegral_smul_measure, lintegral_smul_measure, hone a, htwo a, smul_eq_mul, smul_eq_mul]
  ring

private noncomputable def pairPotential (d : ℝ) (a b : ℕ) : ℝ≥0∞ :=
  if a = b then 1 else ENNReal.ofReal (1 / (1 + d))

noncomputable def pairDiscount (d : ℝ) (t s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(d * (s - t))))

private theorem eventKernel_sampledPair_discount (R d : ℝ) (hd : 0 ≤ d)
    (q : GenomicProbe) (z : AugmentedState) (hv : Valid z.1) {a b : ℕ}
    (ha : ancestorCarried z.1 (q.val : ℝ) a) (hb : ancestorCarried z.1 (q.val : ℝ) b) :
    ∫⁻ w, pairDiscount (if a = b then 0 else d) z.1.1 w.1.1 *
      pairPotential d (ancestorStep z.1 w.2.2 q a) (ancestorStep z.1 w.2.2 q b)
      ∂eventKernel false R z = pairPotential d a b := by
  classical
  by_cases hab : a = b
  · subst b
    simp [pairDiscount, pairPotential]
  have hm : 2 ≤ z.1.2.2.1 := by
    obtain ⟨i, hi, -⟩ := ha
    obtain ⟨j, hj, -⟩ := hb
    have hne : i.val ≠ j.val := by
      intro he
      exact hab (hi.symm.trans ((congrArg (fun k => (z.1.2.2.2 k).1)
        (Fin.ext he)).trans hj))
    have := i.isLt
    have := j.isLt
    omega
  let lam : ℝ := totalRate false R z.1
  have hlam : 0 < lam := by
    exact_mod_cast unrestricted_totalRate_positive R z.1 hm
  have hf : Measurable (pairDiscount d z.1.1) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_id.sub_const _).const_mul d).neg)
  let g : Event → ℝ≥0∞ := fun e =>
    pairPotential d (ancestorStep z.1 e q a) (ancestorStep z.1 e q b)
  have hg : Measurable g := by
    have hs (k : ℕ) : Measurable fun e : Event => ancestorStep z.1 e q k :=
      (ancestorStep_measurable q).comp (measurable_const.prodMk
        (measurable_id.prodMk measurable_const))
    exact Measurable.ite (measurableSet_eq_fun (hs a) (hs b))
      measurable_const measurable_const
  rw [ite_eq_right hab]
  change (∫⁻ w, pairDiscount d z.1.1 w.1.1 * g w.2.2 ∂eventKernel false R z) = _
  rw [eventKernel_lintegral_time_mul_marker R z hm hf hg]
  have hc : (0 : ℝ) < 1 + d := by positivity
  have hadd : ENNReal.ofReal (1 / (1 + d)) + ENNReal.ofReal (d / (1 + d)) = 1 := by
    rw [← ENNReal.ofReal_add (div_nonneg zero_le_one hc.le) (div_nonneg hd hc.le),
      ← add_div, div_self hc.ne', ENNReal.ofReal_one]
  have hpoint (w : AugmentedState) :
      g w.2.2 = ENNReal.ofReal (1 / (1 + d)) +
        ENNReal.ofReal (d / (1 + d)) * sampledPairMerge q z w a b := by
    unfold g pairPotential sampledPairMerge
    split_ifs
    · rw [mul_one, hadd]
    · simp
  simp_rw [hpoint]
  rw [lintegral_add_left measurable_const, lintegral_const_mul
    _ (sampledPairMerge_measurable q z a b), lintegral_const, measure_univ, mul_one,
    eventKernel_sampledPairMerge R q z hv ha hb hab]
  change (∫⁻ u, pairDiscount d z.1.1 (z.1.1 - Real.log u / lam) ∂unitUniform) * _ = _
  simp only [pairDiscount]
  rw [IntervalCounts.lintegral_clockDiscount _ _ _ hlam hd,
    ← ENNReal.ofReal_mul (div_nonneg hd hc.le),
    ← ENNReal.ofReal_add (div_nonneg zero_le_one hc.le)
      (mul_nonneg (div_nonneg hd hc.le) (div_nonneg zero_le_one hlam.le)),
    ← ENNReal.ofReal_mul (div_nonneg hlam.le (by linarith)), pairPotential, ite_eq_right hab]
  congr 1
  have hld : lam + d ≠ 0 := by positivity
  field_simp [hlam.ne', hc.ne', hld]

noncomputable def sampledPairPrefix {N : ℕ} (d : ℝ) (q : GenomicProbe)
    (i j : Fin N) (ω : EventPath) (n : ℕ) : ℝ≥0∞ :=
  ∏ k ∈ Finset.range n,
    pairDiscount (if ancestorLabel N ω q i k = ancestorLabel N ω q j k then 0 else d)
      (ω k).1.1 (ω (k + 1)).1.1

theorem pairDiscount_measurable :
    Measurable (fun p : ℝ × ℝ × ℝ => pairDiscount p.1 p.2.1 p.2.2) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((measurable_fst.mul (measurable_snd.snd.sub measurable_snd.fst)).neg))

theorem sampledPairPrefix_measurable {N : ℕ} (d : ℝ) (q : GenomicProbe)
    (i j : Fin N) (n : ℕ) :
    Measurable[Filtration.piLE (X := fun _ : ℕ => AugmentedState) n]
      fun ω => sampledPairPrefix d q i j ω n := by
  have hev (k : ℕ) (hk : k ≤ n) :
      Measurable[Filtration.piLE (X := fun _ : ℕ => AugmentedState) n] (fun ω => ω k) :=
    (Rhone.MarkovChain.DiscreteProcess.measurable_eval_piLE k).mono
      ((Filtration.piLE (X := fun _ : ℕ => AugmentedState)).mono hk) le_rfl
  unfold sampledPairPrefix
  refine Finset.measurable_prod _ fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have ha := SmcPrime.ancestorLabel_measurable_piLE N q i k n (by omega)
  have hb := SmcPrime.ancestorLabel_measurable_piLE N q j k n (by omega)
  exact pairDiscount_measurable.comp
    ((Measurable.ite (measurableSet_eq_fun ha hb) measurable_const measurable_const).prodMk
      ((hev k (by omega)).fst.fst.prodMk (hev (k + 1) (by omega)).fst.fst))

private noncomputable def sampledPairValue {N : ℕ} (d : ℝ) (q : GenomicProbe)
    (i j : Fin N) (ω : EventPath) (n : ℕ) : ℝ≥0∞ :=
  sampledPairPrefix d q i j ω n *
    pairPotential d (ancestorLabel N ω q i n) (ancestorLabel N ω q j n)

private theorem sampledPairValue_measurable {N : ℕ} (d : ℝ) (q : GenomicProbe)
    (i j : Fin N) (n : ℕ) : Measurable fun ω => sampledPairValue d q i j ω n :=
  ((sampledPairPrefix_measurable d q i j n).mono
    ((Filtration.piLE (X := fun _ : ℕ => AugmentedState)).le n) le_rfl).mul
      (Measurable.ite (measurableSet_eq_fun (ancestorLabel_measurable N q i n)
        (ancestorLabel_measurable N q j n)) measurable_const measurable_const)

set_option maxHeartbeats 800000 in
private theorem sampledPairValue_lintegral_succ (R d : ℝ) (hd : 0 ≤ d)
    {N : ℕ} (q : GenomicProbe) (i j : Fin N) (n : ℕ) :
    ∫⁻ ω, sampledPairValue d q i j ω (n + 1)
        ∂(eventProcess false R).pathLaw (initialState N, (0, .inl ())) =
      ∫⁻ ω, sampledPairValue d q i j ω n
        ∂(eventProcess false R).pathLaw (initialState N, (0, .inl ())) := by
  let H : EventPath → AugmentedState × ℕ × ℕ × ℝ≥0∞ := fun ω =>
    (ω n, ancestorLabel N ω q i n, ancestorLabel N ω q j n, sampledPairPrefix d q i j ω n)
  have hH : Measurable[Filtration.piLE (X := fun _ : ℕ => AugmentedState) n] H :=
    (Rhone.MarkovChain.DiscreteProcess.measurable_eval_piLE n).prodMk
      ((SmcPrime.ancestorLabel_measurable_piLE N q i n n le_rfl).prodMk
        ((SmcPrime.ancestorLabel_measurable_piLE N q j n n le_rfl).prodMk
          (sampledPairPrefix_measurable d q i j n)))
  let F : (AugmentedState × ℕ × ℕ × ℝ≥0∞) × AugmentedState → ℝ≥0∞ := fun p =>
    p.1.2.2.2 * (pairDiscount (if p.1.2.1 = p.1.2.2.1 then 0 else d) p.1.1.1.1 p.2.1.1 *
      pairPotential d (ancestorStep p.1.1.1 p.2.2.2 q p.1.2.1)
        (ancestorStep p.1.1.1 p.2.2.2 q p.1.2.2.1))
  have hF : Measurable F := by
    have hs (g : ((AugmentedState × ℕ × ℕ × ℝ≥0∞) × AugmentedState) → ℕ)
        (hg : Measurable g) :
        Measurable fun p => ancestorStep p.1.1.1 p.2.2.2 q (g p) :=
      (ancestorStep_measurable q).comp (measurable_fst.fst.fst.prodMk
        (measurable_snd.snd.snd.prodMk hg))
    let P := (AugmentedState × ℕ × ℕ × ℝ≥0∞) × AugmentedState
    have ha : Measurable (fun p : P => p.1.2.1) := measurable_fst.snd.fst
    have hb : Measurable (fun p : P => p.1.2.2.1) := measurable_fst.snd.snd.fst
    have hmul : Measurable (fun p : P => p.1.2.2.2) := measurable_fst.snd.snd.snd
    have ht1 : Measurable (fun p : P => p.1.1.1.1) := measurable_fst.fst.fst.fst
    have ht2 : Measurable (fun p : P => p.2.1.1) := measurable_snd.fst.fst
    have hd' : Measurable (fun p : P => if p.1.2.1 = p.1.2.2.1 then (0 : ℝ) else d) :=
      Measurable.ite (measurableSet_eq_fun ha hb) measurable_const measurable_const
    have hv : Measurable (fun p : P => pairPotential d
        (ancestorStep p.1.1.1 p.2.2.2 q p.1.2.1)
        (ancestorStep p.1.1.1 p.2.2.2 q p.1.2.2.1)) :=
      Measurable.ite (measurableSet_eq_fun (hs _ ha) (hs _ hb)) measurable_const measurable_const
    exact hmul.mul ((pairDiscount_measurable.comp (hd'.prodMk (ht1.prodMk ht2))).mul hv)
  have hstep (ω : EventPath) : sampledPairValue d q i j ω (n + 1) = F (H ω, ω (n + 1)) := by
    simp only [sampledPairValue, sampledPairPrefix, Finset.prod_range_succ, F, H, mul_assoc]
    rfl
  simp_rw [hstep]
  rw [Rhone.MarkovChain.IntervalProcess.pathLaw_lintegral_adapted_step _ _ n hH measurable_fst
    (fun _ => rfl) hF]
  apply lintegral_congr_ae
  filter_upwards [eventProcess_chronologicalAncestryPath N false R] with ω hω
  change (∫⁻ y, sampledPairPrefix d q i j ω n * _ ∂eventKernel false R (ω n)) = _
  rw [lintegral_const_mul']
  · unfold sampledPairValue
    rw [eventKernel_sampledPair_discount R d hd q (ω n) (hω.valid n)
      (hω.ancestorCarried q i n) (hω.ancestorCarried q j n)]
  · unfold sampledPairPrefix
    exact ENNReal.prod_ne_top fun k _ => ENNReal.ofReal_ne_top

theorem sampledPairPrefix_eventually_constant {N : ℕ} (ω : EventPath)
    (hω : ChronologicalAncestryPath N ω) (q : GenomicProbe) (i j : Fin N)
    (d : ℝ) (hmerge : ∃ k, ancestorLabel N ω q i k = ancestorLabel N ω q j k) :
    ∀ᶠ n : ℕ in atTop,
      sampledPairPrefix d q i j ω n =
        ENNReal.ofReal (Real.exp (-(d * (genealogyObservation N ω q i j).toReal))) := by
  classical
  let K := Nat.find hmerge
  have hk : ancestorLabel N ω q i K = ancestorLabel N ω q j K := Nat.find_spec hmerge
  have hbefore (k : ℕ) (h : k < K) :
      ancestorLabel N ω q i k ≠ ancestorLabel N ω q j k := Nat.find_min hmerge h
  have hafter (k : ℕ) (h : K ≤ k) :
      ancestorLabel N ω q i k = ancestorLabel N ω q j k :=
    ancestorLabel_equal_later N ω q i j K k h hk
  have hobs : genealogyObservation N ω q i j = ENNReal.ofReal (ω K).1.1 := by
    unfold genealogyObservation
    apply le_antisymm
    · simpa only [ite_eq_left hk] using (iInf_le (fun k : ℕ =>
        if ancestorLabel N ω q i k = ancestorLabel N ω q j k then
          ENNReal.ofReal (ω k).1.1 else ⊤) K)
    · refine le_iInf fun k => ?_
      by_cases hb : k < K
      · simp [hbefore k hb]
      · simp only [ite_eq_left (hafter k (by omega))]
        exact ENNReal.ofReal_le_ofReal (hω.time_monotone (by omega))
  have ht0 : (ω 0).1.1 = 0 := by rw [hω.1]; rfl
  have ht : 0 ≤ (ω K).1.1 := ht0 ▸ hω.time_monotone (Nat.zero_le K)
  have hprod (k : ℕ) (h : k ≤ K) :
      sampledPairPrefix d q i j ω k = pairDiscount d (ω 0).1.1 (ω k).1.1 := by
    induction k with
    | zero => simp [sampledPairPrefix, pairDiscount]
    | succ k ih =>
      rw [sampledPairPrefix, Finset.prod_range_succ]
      change sampledPairPrefix d q i j ω k * _ = _
      rw [ih (by omega), ite_eq_right (hbefore k (by omega))]
      unfold pairDiscount
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
  have hstable (k : ℕ) (h : K ≤ k) :
      sampledPairPrefix d q i j ω k = sampledPairPrefix d q i j ω K := by
    induction k, h using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [sampledPairPrefix, Finset.prod_range_succ]
      change sampledPairPrefix d q i j ω k * _ = _
      simp [ih, pairDiscount, hafter k hk]
  filter_upwards [Filter.eventually_ge_atTop K] with k hk'
  rw [hstable k hk', hprod K le_rfl, hobs, ENNReal.toReal_ofReal ht, ht0]
  simp [pairDiscount]

set_option maxHeartbeats 800000 in
theorem fullARG_sampledPair_laplace (N : ℕ) (R : ℝ) (hR : 0 ≤ R)
    (q : GenomicProbe) {i j : Fin N} (hij : i ≠ j) (d : ℝ) (hd : 0 ≤ d) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (-(d * (g q i j).toReal))) ∂fullARGGenealogyLaw N R =
      ENNReal.ofReal (1 / (1 + d)) := by
  classical
  let μ := (eventProcess false R).pathLaw (initialState N, (0, .inl ()))
  let D (ω : EventPath) (n : ℕ) := sampledPairValue d q i j ω n
  have hval (n : ℕ) : ∫⁻ ω, D ω n ∂μ = ENNReal.ofReal (1 / (1 + d)) := by
    induction n with
    | zero =>
      have h0 : ∀ ω : EventPath, D ω 0 = ENNReal.ofReal (1 / (1 + d)) := by
        intro ω
        have he : i.val ≠ j.val := fun he => hij (Fin.ext he)
        simp [D, sampledPairValue, sampledPairPrefix, pairPotential, ancestorLabel, he]
      simp only [h0, lintegral_const, measure_univ, mul_one]
    | succ k ih =>
      exact (sampledPairValue_lintegral_succ R d hd q i j k).trans ih
  have hbd : ∀ n, ∀ᵐ ω ∂μ, D ω n ≤ (fun _ : EventPath => (1 : ℝ≥0∞)) ω := by
    intro n
    filter_upwards [eventProcess_chronologicalAncestryPath N false R] with ω hω
    have hP : sampledPairPrefix d q i j ω n ≤ 1 := by
      unfold sampledPairPrefix
      refine Finset.prod_le_one fun k _ => ?_
      have hc : 0 ≤ (if ancestorLabel N ω q i k = ancestorLabel N ω q j k then 0 else d) := by
        split_ifs
        · exact le_rfl
        · exact hd
      exact ENNReal.ofReal_le_one.mpr
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc
          (sub_nonneg.mpr (hω.time_monotone (by omega))))))
    have hV (a b : ℕ) : pairPotential d a b ≤ 1 := by
      unfold pairPotential
      split_ifs
      · rfl
      · exact ENNReal.ofReal_le_one.mpr (div_le_one (by positivity) |>.mpr (by linarith))
    exact mul_le_one' hP (hV _ _)
  let F (ω : EventPath) :=
    ENNReal.ofReal (Real.exp (-(d * (genealogyObservation N ω q i j).toReal)))
  have hlim : ∀ᵐ ω ∂μ, Filter.Tendsto (D ω) Filter.atTop (𝓝 (F ω)) := by
    filter_upwards [eventProcess_chronologicalAncestryPath N false R,
      eventProcess_liveCount_reaches_one N R hR] with ω hω hterm
    obtain ⟨K₀, hK₀⟩ := hterm
    have hK := (materialCount_le (fun a => materialContains a (q.val : ℝ)) (ω K₀).1).trans
      (hK₀ K₀ le_rfl)
    have hmerge : ∃ k, ancestorLabel N ω q i k = ancestorLabel N ω q j k :=
      ⟨K₀, ancestorLabel_eq_of_carrierCount_le_one hω q K₀ hK i j⟩
    obtain ⟨K, hK'⟩ := hmerge
    have hprefix := sampledPairPrefix_eventually_constant ω hω q i j d ⟨K, hK'⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop K, hprefix] with k hk' hk''
    have he := ancestorLabel_equal_later N ω q i j K k hk' hK'
    simp [D, sampledPairValue, pairPotential, he, hk'', F]
  have hT := tendsto_lintegral_of_dominated_convergence (fun _ => (1 : ℝ≥0∞))
    (fun n => sampledPairValue_measurable d q i j n) hbd
    (by simp) hlim
  have heq : ∫⁻ ω, F ω ∂μ = ENNReal.ofReal (1 / (1 + d)) := by
    apply tendsto_nhds_unique hT
    change Tendsto (fun n => ∫⁻ ω, D ω n ∂μ) atTop (𝓝 _)
    simp_rw [hval]
    exact tendsto_const_nhds
  have hm : Measurable (fun g : Genealogy N => g q i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_pi_apply q))
  have hΦ : Measurable (fun g : Genealogy N =>
      ENNReal.ofReal (Real.exp (-(d * (g q i j).toReal)))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((ENNReal.measurable_toReal.comp hm).const_mul d).neg)
  rw [fullARGGenealogyLaw, lintegral_map hΦ (genealogyObservation_measurable N)]
  exact heq

end Rhone.Coalescent.IntervalProcess
