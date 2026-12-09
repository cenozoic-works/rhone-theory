/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.FullARGPairTimeMoments
public import Rhone.Coalescent.FullARGMrcaPath
public import Rhone.Coalescent.KingmanSamplePartitionAdapted

/-!
# Sampled-pair event exposure in the full interval ARG

Source: hudson1983, p. 188, eq. (10), p. 189. -/

@[expose] public section

namespace Rhone.MarkovChain.IntervalProcess

open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem pathLaw_lintegral_adapted_step {S A : Type*} [MeasurableSpace S]
    [MeasurableSpace A] (P : DiscreteProcess S) (x : S) (n : ℕ)
    {H : (ℕ → S) → A} (hH : Measurable[Filtration.piLE (X := fun _ : ℕ => S) n] H)
    {G : A → S} (hG : Measurable G) (h_eval : ∀ ω, G (H ω) = ω n)
    {F : A × S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (H ω, ω (n + 1)) ∂P.pathLaw x =
      ∫⁻ ω, ∫⁻ y, F (H ω, y) ∂P.step (ω n) ∂P.pathLaw x := by
  let μ := P.pathLaw x
  have hfull : Measurable H :=
    hH.mono ((Filtration.piLE (X := fun _ : ℕ => S)).le n) le_rfl
  let J : (ℕ → S) → A × S := fun ω => (H ω, ω (n + 1))
  have hJ : Measurable J := hfull.prodMk (measurable_pi_apply _)
  let κ : Kernel Unit A := Kernel.const Unit (μ.map H)
  let η : Kernel (Unit × A) S := P.step.comap (G ∘ Prod.snd) (hG.comp measurable_snd)
  have hη (a : A) : η ((), a) = P.step (G a) := rfl
  have hm : μ.map J = (κ ⊗ₖ η) () := by
    refine Measure.ext_prod fun {B C} hB hC => ?_
    have hpre := hB.preimage hH
    have hIC : Measurable (C.indicator (fun _ : S => (1 : ℝ≥0∞))) :=
      measurable_const.indicator hC
    have hpre' := hB.preimage hfull
    have he : (J ⁻¹' (B ×ˢ C)) = H ⁻¹' B ∩ (fun ω : ℕ → S => ω (n + 1)) ⁻¹' C := rfl
    rw [Measure.map_apply hJ (hB.prod hC), he, Set.inter_comm, ← Measure.restrict_apply
      (hC.preimage (measurable_pi_apply (n + 1)))]
    rw [← lintegral_indicator_one (hC.preimage (measurable_pi_apply _)),
      Kernel.compProd_apply_prod hB hC]
    change (∫⁻ ω in H ⁻¹' B, C.indicator (fun _ => 1) (ω (n + 1)) ∂μ) =
      ∫⁻ a in B, η ((), a) C ∂μ.map H
    rw [pathLaw_setLIntegral_eval_succ P x n hIC hpre,
      Measure.restrict_map hfull hB]
    simp only [hη]
    have hMass : Measurable fun a => (P.step (G a)) C := (P.step.measurable_coe hC).comp hG
    rw [lintegral_map hMass hfull]
    apply lintegral_congr
    intro ω
    rw [h_eval]
    exact lintegral_indicator_one hC
  rw [← lintegral_map hF hJ, hm, Kernel.lintegral_compProd _ _ _ hF]
  change (∫⁻ a, ∫⁻ y, F (a, y) ∂η ((), a) ∂μ.map H) = _
  have hI : Measurable (fun a => ∫⁻ y, F (a, y) ∂P.step (G a)) :=
    hF.lintegral_kernel_prod_right' (κ := P.step.comap G hG)
  simp only [hη]
  rw [lintegral_map hI hfull]
  simp only [h_eval, μ]

end Rhone.MarkovChain.IntervalProcess

namespace Rhone.Coalescent.IntervalProcess
open SmcSupport MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem ancestorStep_coal_eq_iff (s : State) (q : GenomicProbe)
    (hv : Valid s) (i j : Fin s.2.2.1) (hij : i.val < j.val) {a b : ℕ}
    (ha : ancestorCarried s (q.val : ℝ) a)
    (hb : ancestorCarried s (q.val : ℝ) b) (hab : a ≠ b) :
    ancestorStep s (.inr (.inl (i.val, j.val))) q a =
      ancestorStep s (.inr (.inl (i.val, j.val))) q b ↔
    ((a = (s.2.2.2 i).1 ∧ b = (s.2.2.2 j).1) ∨
      (a = (s.2.2.2 j).1 ∧ b = (s.2.2.2 i).1)) := by
  rw [ancestorStep_coal _ _ _ _ hij, ancestorStep_coal _ _ _ _ hij]
  obtain ⟨ka, hka, -⟩ := ha
  obtain ⟨kb, hkb, -⟩ := hb
  have hla := hv.2.2.1 ka
  have hlb := hv.2.2.1 kb
  split_ifs with h1 h2 h2
  · constructor
    · intro _
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (hab (h1.trans h2.symm)).elim
      · exact Or.inl ⟨h1,h2⟩
      · exact Or.inr ⟨h1,h2⟩
      · exact (hab (h1.trans h2.symm)).elim
    · simp
  · simp only [iff_false_intro (show s.2.1 ≠ b by omega), false_iff]
    exact fun h => h2 (h.elim (fun h' => Or.inr h'.2) (fun h' => Or.inl h'.2))
  · simp only [iff_false_intro (show a ≠ s.2.1 by omega), false_iff]
    exact fun h => h1 (h.elim (fun h' => Or.inl h'.1) (fun h' => Or.inr h'.1))
  · simp only [iff_false_intro hab, false_iff]
    exact fun h => h1 (h.elim (fun h' => Or.inl h'.1) (fun h' => Or.inr h'.1))

theorem ancestorStep_split_ne (s : State) (q : GenomicProbe)
    (hv : Valid s) (i : Fin s.2.2.1) (c : ℝ) {a b : ℕ}
    (ha : ancestorCarried s (q.val : ℝ) a)
    (hb : ancestorCarried s (q.val : ℝ) b) (hab : a ≠ b) :
    ancestorStep s (.inr (.inr (i.val, c))) q a ≠
      ancestorStep s (.inr (.inr (i.val, c))) q b := by
  rw [ancestorStep_split, ancestorStep_split]
  obtain ⟨ka, hka, -⟩ := ha
  obtain ⟨kb, hkb, -⟩ := hb
  have hla := hv.2.2.1 ka
  have hlb := hv.2.2.1 kb
  by_cases hha : a = (s.2.2.2 i).1
  · by_cases hhb : b = (s.2.2.2 i).1
    · exact (hab (hha.trans hhb.symm)).elim
    · rw [ite_eq_left hha, ite_eq_right hhb]
      split_ifs <;> omega
  · by_cases hhb : b = (s.2.2.2 i).1
    · rw [ite_eq_right hha, ite_eq_left hhb]
      split_ifs <;> omega
    · rw [ite_eq_right hha, ite_eq_right hhb]
      exact hab

noncomputable def sampledPairMerge (q : GenomicProbe) (z w : AugmentedState) (a b : ℕ) :
    ℝ≥0∞ :=
  if ancestorStep z.1 w.2.2 q a = ancestorStep z.1 w.2.2 q b then 1 else 0

theorem sampledPairMerge_measurable (q : GenomicProbe) (z : AugmentedState) (a b : ℕ) :
    Measurable fun w => sampledPairMerge q z w a b := by
  unfold sampledPairMerge
  have hs (c : ℕ) : Measurable fun w : AugmentedState => ancestorStep z.1 w.2.2 q c :=
    (ancestorStep_measurable q).comp
      (measurable_const.prodMk (measurable_snd.snd.prodMk measurable_const))
  exact Measurable.ite (measurableSet_eq_fun (hs a) (hs b)) measurable_const measurable_const

theorem eventKernel_sampledPairMerge (R : ℝ) (q : GenomicProbe) (z : AugmentedState)
    (hv : Valid z.1) {a b : ℕ} (ha : ancestorCarried z.1 (q.val : ℝ) a)
    (hb : ancestorCarried z.1 (q.val : ℝ) b) (hab : a ≠ b) :
    ∫⁻ w, sampledPairMerge q z w a b ∂eventKernel false R z =
      ENNReal.ofReal (1 / (totalRate false R z.1 : ℝ)) := by
  classical
  wlog hord : ∃ i j : Fin z.1.2.2.1, i.val < j.val ∧
      a = (z.1.2.2.2 i).1 ∧ b = (z.1.2.2.2 j).1 generalizing a b
  · obtain ⟨i, hi, -⟩ := id ha
    obtain ⟨j, hj, -⟩ := id hb
    have hne : i.val ≠ j.val := by
      intro he
      exact hab (hi.symm.trans ((congrArg (fun k => (z.1.2.2.2 k).1)
        (Fin.ext he)).trans hj))
    have hlt : j.val < i.val := by
      by_contra! hn
      exact hord ⟨i, j, by omega, hi.symm, hj.symm⟩
    rw [← this hb ha hab.symm ⟨j, i, hlt, hj.symm, hi.symm⟩]
    exact lintegral_congr fun w => by simp [sampledPairMerge, eq_comm]
  obtain ⟨i, j, hij, hai, hbj⟩ := hord
  have hactive : 1 < z.1.2.2.1 := by have := j.isLt; omega
  let t : ActionIndex z.1 := .inl (i, j)
  let lam : ℝ := totalRate false R z.1
  suffices h : ∀ e : ActionIndex z.1,
      ∫⁻ w, sampledPairMerge q z w a b
        ∂(ENNReal.ofReal ((candidateRate false R z.1 e : ℝ) / lam) •
          (unitUniform.prod unitUniform).map (argActionStep R z e)) =
      if e = t then ENNReal.ofReal (1 / lam) else 0 by
    rw [eventKernel_ARG_action_mixture R z hactive, lintegral_finsetSum_measure,
      Finset.sum_congr rfl (fun e _ => h e)]
    simp [lam]
  intro e
  rw [lintegral_smul_measure, lintegral_map (sampledPairMerge_measurable q z a b)
    (argActionStep_measurable R z e), smul_eq_mul]
  cases e with
  | inr k =>
    have hs (v : ℝ × ℝ) : sampledPairMerge q z (argActionStep R z (.inr k) v) a b = 0 := by
      unfold sampledPairMerge
      apply ite_eq_right
      exact ancestorStep_split_ne z.1 q hv k _ ha hb hab
    simp [hs, t]
  | inl ij =>
    obtain ⟨k,l⟩ := ij
    by_cases hkl : k.val < l.val
    · have hh (v : ℝ × ℝ) :
          sampledPairMerge q z (argActionStep R z (.inl (k,l)) v) a b =
            if (Sum.inl (k,l) : ActionIndex z.1) = t then 1 else 0 := by
        unfold sampledPairMerge
        change (if ancestorStep z.1 (.inr (.inl (k.val,l.val))) q a =
          ancestorStep z.1 (.inr (.inl (k.val,l.val))) q b then 1 else 0) = _
        have hequiv : (a = (z.1.2.2.2 k).1 ∧ b = (z.1.2.2.2 l).1) ∨
            (a = (z.1.2.2.2 l).1 ∧ b = (z.1.2.2.2 k).1) ↔
            (Sum.inl (k,l) : ActionIndex z.1) = t := by
          have hinj := hv.2.2.2
          simp only [hai, hbj, hinj.eq_iff, t, Sum.inl.injEq, Prod.mk.injEq]
          constructor
          · rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
            · exact ⟨h1.symm,h2.symm⟩
            · subst k
              subst l
              omega
          · intro h
            exact Or.inl ⟨h.1.symm,h.2.symm⟩
        simp only [(ancestorStep_coal_eq_iff z.1 q hv k l hkl ha hb hab).trans hequiv]
      rw [lintegral_congr hh, candidateRate_unrestricted_pair, ite_eq_left hkl]
      split_ifs <;> simp
    · have hne : (Sum.inl (k,l) : ActionIndex z.1) ≠ t := by
        intro h
        have h' : (k,l) = (i,j) := Sum.inl.inj h
        cases h'
        exact hkl hij
      rw [candidateRate_unrestricted_pair, ite_eq_right hkl, zero_div, ENNReal.ofReal_zero,
        zero_mul, ite_eq_right hne]

theorem eventKernel_sampledPairHold (R : ℝ) (z : AugmentedState) (hm : 2 ≤ z.1.2.2.1) :
    ∫⁻ w : AugmentedState, ENNReal.ofReal (w.1.1 - z.1.1) ∂eventKernel false R z =
      ENNReal.ofReal (1 / (totalRate false R z.1 : ℝ)) := by
  let lam : ℝ := totalRate false R z.1
  have hl : 0 < lam := lt_of_lt_of_le zero_lt_one (one_le_unrestricted_totalRate R z.1 hm)
  have hF : Measurable fun w : AugmentedState => ENNReal.ofReal (w.1.1 - z.1.1) :=
    ENNReal.measurable_ofReal.comp (measurable_fst.fst.sub_const _)
  have hF' : Measurable fun u : ℝ => ENNReal.ofReal (0 - Real.log u / lam) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub (Real.measurable_log.div_const _))
  have hStep : Measurable fun u : Noise => sampleStep false R z.1 u :=
    (sampleStep_measurable false R).comp (measurable_const.prodMk measurable_id)
  rw [eventKernel_apply, lintegral_map hF hStep]
  have h : ∀ᵐ u ∂noiseLaw,
      ENNReal.ofReal ((sampleStep false R z.1 u).1.1 - z.1.1) =
        ENNReal.ofReal (0 - Real.log (u 1) / lam) := by
    filter_upwards [noiseLaw_interior] with u hu
    have hstop : ¬(z.1.2.2.1 ≤ 1 ∨ totalRate false R z.1 = 0) := by
      rintro (he | he)
      · omega
      · exact (unrestricted_totalRate_positive R z.1 hm).ne' he
    obtain ⟨a, ha, -⟩ := selectedAction_exists_positive false R z.1 u
      (hu 0).1.le (hu 0).2 (unrestricted_totalRate_positive R z.1 hm)
    unfold sampleStep
    rw [ite_eq_right hstop, ha]
    cases a <;> dsimp [atTime, lam] <;> congr 1 <;> ring
  rw [lintegral_congr_ae h, ← lintegral_map hF' (measurable_pi_apply 1), noiseLaw_eval 1,
    lintegral_clockTime_unitUniform 0 lam (by positivity) hl, zero_add]

noncomputable def sampledPairHoldAt {N : ℕ} (ω : EventPath) (q : GenomicProbe)
    (i j : Fin N) (k : ℕ) : ℝ≥0∞ :=
  if ancestorLabel N ω q i k = ancestorLabel N ω q j k then 0
  else ENNReal.ofReal ((ω (k + 1)).1.1 - (ω k).1.1)

noncomputable def sampledPairMergeAt {N : ℕ} (ω : EventPath) (q : GenomicProbe)
    (i j : Fin N) (k : ℕ) : ℝ≥0∞ :=
  if ancestorLabel N ω q i k = ancestorLabel N ω q j k then 0
  else if ancestorLabel N ω q i (k + 1) = ancestorLabel N ω q j (k + 1) then 1 else 0

theorem sampledPairEpochIntegrals (R : ℝ) {N : ℕ} (q : GenomicProbe)
    (i j : Fin N) (k : ℕ) :
    ∫⁻ ω, sampledPairHoldAt ω q i j k
        ∂(eventProcess false R).pathLaw (initialState N, (0, .inl ())) =
      ∫⁻ ω, sampledPairMergeAt ω q i j k
        ∂(eventProcess false R).pathLaw (initialState N, (0, .inl ())) := by
  classical
  let H : EventPath → AugmentedState × ℕ × ℕ := fun ω =>
    (ω k, ancestorLabel N ω q i k, ancestorLabel N ω q j k)
  have hH : Measurable[Filtration.piLE (X := fun _ : ℕ => AugmentedState) k] H :=
    (Rhone.MarkovChain.DiscreteProcess.measurable_eval_piLE k).prodMk
      ((SmcPrime.ancestorLabel_measurable_piLE N q i k k le_rfl).prodMk
        (SmcPrime.ancestorLabel_measurable_piLE N q j k k le_rfl))
  let F : (AugmentedState × ℕ × ℕ) × AugmentedState → ℝ≥0∞ := fun p =>
    if p.1.2.1 = p.1.2.2 then 0 else ENNReal.ofReal (p.2.1.1 - p.1.1.1.1)
  let B : (AugmentedState × ℕ × ℕ) × AugmentedState → ℝ≥0∞ := fun p =>
    if p.1.2.1 = p.1.2.2 then 0 else sampledPairMerge q p.1.1 p.2 p.1.2.1 p.1.2.2
  have hp : MeasurableSet {p : (AugmentedState × ℕ × ℕ) × AugmentedState |
      p.1.2.1 = p.1.2.2} :=
    measurableSet_eq_fun measurable_fst.snd.fst measurable_fst.snd.snd
  have hF : Measurable F := Measurable.ite hp measurable_const
    (ENNReal.measurable_ofReal.comp (measurable_snd.fst.fst.sub measurable_fst.fst.fst.fst))
  have hB : Measurable B := by
    have hst (g : ((AugmentedState × ℕ × ℕ) × AugmentedState) → ℕ) (hg : Measurable g) :
        Measurable fun p => ancestorStep p.1.1.1 p.2.2.2 q (g p) :=
      (ancestorStep_measurable q).comp (measurable_fst.fst.fst.prodMk
        (measurable_snd.snd.snd.prodMk hg))
    exact Measurable.ite hp measurable_const
      (Measurable.ite (measurableSet_eq_fun (hst _ measurable_fst.snd.fst)
        (hst _ measurable_fst.snd.snd)) measurable_const measurable_const)
  change (∫⁻ ω, F (H ω, ω (k + 1)) ∂_) = ∫⁻ ω, B (H ω, ω (k + 1)) ∂_
  rw [Rhone.MarkovChain.IntervalProcess.pathLaw_lintegral_adapted_step _ _ k hH measurable_fst
    (fun _ => rfl) hF,
    Rhone.MarkovChain.IntervalProcess.pathLaw_lintegral_adapted_step _ _ k hH measurable_fst
      (fun _ => rfl) hB]
  apply lintegral_congr_ae
  filter_upwards [eventProcess_chronologicalAncestryPath N false R] with ω hω
  by_cases he : ancestorLabel N ω q i k = ancestorLabel N ω q j k
  · simp [F, B, H, he]
  · have ha := hω.ancestorCarried q i k
    have hb := hω.ancestorCarried q j k
    have hm : 2 ≤ (ω k).1.2.2.1 := by
      obtain ⟨a, ha, -⟩ := ha
      obtain ⟨b, hb, -⟩ := hb
      have hne : a.val ≠ b.val := by
        intro h
        exact he (ha.symm.trans ((congrArg (fun l => ((ω k).1.2.2.2 l).1)
          (Fin.ext h)).trans hb))
      have := a.isLt
      have := b.isLt
      omega
    simpa only [F, B, H, ite_eq_right he, eventProcess] using
      (eventKernel_sampledPairHold R (ω k) hm).trans
        (eventKernel_sampledPairMerge R q (ω k) (hω.valid k) ha hb he).symm

theorem sampledPairEpochSum {N : ℕ} {ω : EventPath} (hω : ChronologicalAncestryPath N ω)
    (q : GenomicProbe) {i j : Fin N} (hij : i ≠ j)
    (he : ∃ k, ancestorLabel N ω q i k = ancestorLabel N ω q j k) :
    (∑' k, sampledPairHoldAt ω q i j k) = genealogyObservation N ω q i j ∧
      (∑' k, sampledPairMergeAt ω q i j k) = 1 := by
  classical
  let K := Nat.find he
  have hK : ancestorLabel N ω q i K = ancestorLabel N ω q j K := Nat.find_spec he
  have hbefore (k : ℕ) (hk : k < K) :
      ancestorLabel N ω q i k ≠ ancestorLabel N ω q j k := Nat.find_min he hk
  have hafter (k : ℕ) (hk : K ≤ k) :
      ancestorLabel N ω q i k = ancestorLabel N ω q j k :=
    ancestorLabel_equal_later N ω q i j K k hk hK
  have hpos : 0 < K := by
    by_contra! hn
    have hz : K = 0 := by omega
    exact hij (Fin.ext (by simpa [hz, ancestorLabel] using hK))
  constructor
  · have hg : genealogyObservation N ω q i j = ENNReal.ofReal (ω K).1.1 := by
      unfold genealogyObservation
      apply le_antisymm
      · simpa only [ite_eq_left hK] using (iInf_le (fun k : ℕ =>
          if ancestorLabel N ω q i k = ancestorLabel N ω q j k then
            ENNReal.ofReal (ω k).1.1 else ⊤) K)
      · refine le_iInf fun k => ?_
        by_cases hk : k < K
        · simp [hbefore k hk]
        · simp only [ite_eq_left (hafter k (by omega))]
          exact ENNReal.ofReal_le_ofReal (hω.time_monotone (by omega))
    rw [hg, tsum_eq_sum (s := Finset.range K)]
    · rw [Finset.sum_congr rfl (fun k hk =>
          show sampledPairHoldAt ω q i j k =
            ENNReal.ofReal ((ω (k + 1)).1.1 - (ω k).1.1) from
              ite_eq_right (hbefore k (Finset.mem_range.mp hk)))]
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun k _ => sub_nonneg.mpr (hω.time_monotone (by omega))),
        Finset.sum_range_sub (fun k : ℕ => (ω k).1.1), hω.1]
      simp [initialState]
    · intro k hk
      simp [sampledPairHoldAt, hafter k (by simpa using hk)]
  · rw [tsum_eq_single (K - 1)]
    · simp [sampledPairMergeAt, hbefore (K - 1) (by omega), show K - 1 + 1 = K by omega, hK]
    · intro k hk
      by_cases hlt : k < K
      · simp [sampledPairMergeAt, hbefore k hlt, hbefore (k + 1) (by omega)]
      · simp [sampledPairMergeAt, hafter k (by omega)]

theorem fullARG_sampledPair_time_lintegral (N : ℕ) (R : ℝ) (hR : 0 ≤ R)
    (q : GenomicProbe) {i j : Fin N} (hij : i ≠ j) :
    ∫⁻ g, g q i j ∂fullARGGenealogyLaw N R = 1 := by
  classical
  let μ := (eventProcess false R).pathLaw (initialState N, (0, .inl ()))
  have hsum : ∀ᵐ ω ∂μ,
      (∑' k, sampledPairHoldAt ω q i j k) = genealogyObservation N ω q i j ∧
        (∑' k, sampledPairMergeAt ω q i j k) = 1 := by
    filter_upwards [eventProcess_chronologicalAncestryPath N false R,
      eventProcess_liveCount_reaches_one N R hR] with ω hω hterm
    obtain ⟨K, hK⟩ := hterm
    have hk := (materialCount_le (fun a => materialContains a (q.val : ℝ)) (ω K).1).trans
      (hK K le_rfl)
    exact sampledPairEpochSum hω q hij ⟨K, ancestorLabel_eq_of_carrierCount_le_one hω q K hk i j⟩
  change ∫⁻ g, g q i j ∂μ.map (genealogyObservation N) = _
  rw [lintegral_map (measurable_pi_apply j |>.comp ((measurable_pi_apply i).comp
    (measurable_pi_apply q))) (genealogyObservation_measurable N)]
  rw [lintegral_congr_ae (hsum.mono fun ω h => h.1.symm), lintegral_tsum]
  · change (∑' k, ∫⁻ ω, sampledPairHoldAt ω q i j k
        ∂(eventProcess false R).pathLaw (initialState N, (0, .inl ()))) = 1
    simp_rw [sampledPairEpochIntegrals R q i j]
    rw [← lintegral_tsum,
      lintegral_congr_ae (hsum.mono fun ω h => h.2), lintegral_const, measure_univ, mul_one]
    intro k
    apply Measurable.aemeasurable
    unfold sampledPairMergeAt
    exact Measurable.ite (measurableSet_eq_fun (ancestorLabel_measurable N q i k)
      (ancestorLabel_measurable N q j k)) measurable_const
      (Measurable.ite (measurableSet_eq_fun (ancestorLabel_measurable N q i (k+1))
        (ancestorLabel_measurable N q j (k+1))) measurable_const measurable_const)
  · intro k
    apply Measurable.aemeasurable
    unfold sampledPairHoldAt
    exact Measurable.ite (measurableSet_eq_fun (ancestorLabel_measurable N q i k)
      (ancestorLabel_measurable N q j k)) measurable_const
      (ENNReal.measurable_ofReal.comp (((measurable_pi_apply (k+1)).fst.fst).sub
        ((measurable_pi_apply k).fst.fst)))

end Rhone.Coalescent.IntervalProcess
