/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.ReplicaVariance
public import Rhone.Coalescent.Pedigree.WrightFisher

/-! # Replica variance for bounded finite partition-prefix scores -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory ProbabilityTheory Rhone.MarkovChain

variable {I A : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [MeasurableSpace I]
  [DiscreteMeasurableSpace I]

def mendelPrefixScore {N : ℕ} (g : (Fin N → Setoid A) → ℝ)
    (w : ℕ → A → GeneSlot I) : ℝ := g (fun i => Setoid.ker (w i.val))

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem measurable_mendelPrefixScore [Finite I] [Finite A] {N : ℕ}
    (g : (Fin N → Setoid A) → ℝ) : Measurable (mendelPrefixScore (I := I) g) := by
  let F (w : Fin N → A → GeneSlot I) := g (fun i => Setoid.ker (w i))
  exact (Measurable.of_discrete (f := F)).comp
    (Measurable.of_eval fun i : Fin N => measurable_pi_apply i.val)

noncomputable def mendelQuenchedPrefixScore (x : A → GeneSlot I) {N : ℕ}
    (g : (Fin N → Setoid A) → ℝ) (G : ℕ → PedigreeLayer I) : ℝ :=
  ∫ M, mendelPrefixScore g (mendelSampleTrace G 0 x M) ∂mendelMaskLaw I

omit [Nonempty I] in
theorem mendelQuenchedPrefixScore_eq_integral [Finite A] (x : A → GeneSlot I) {N : ℕ}
    (g : (Fin N → Setoid A) → ℝ) (G : ℕ → PedigreeLayer I) :
    mendelQuenchedPrefixScore x g G = ∫ w, mendelPrefixScore g w ∂mendelSamplePathLaw G 0 x := by
  rw [mendelQuenchedPrefixScore, mendelSamplePathLaw,
    integral_map (measurable_mendelSampleTrace G 0 x).aemeasurable
      (measurable_mendelPrefixScore g).aestronglyMeasurable]

omit [Nonempty I] in
theorem measurable_mendelQuenchedPrefixScore [Finite A] (x : A → GeneSlot I) {N : ℕ}
    (g : (Fin N → Setoid A) → ℝ) : Measurable (mendelQuenchedPrefixScore x g) := by
  have h : StronglyMeasurable (fun p : MendelSampleInput I =>
      mendelPrefixScore g (mendelSampleTrace p.1 0 x p.2)) :=
    ((measurable_mendelPrefixScore g).comp
      (measurable_mendelSampleTrace_pedigree_mask 0 x)).stronglyMeasurable
  exact (h.integral_prod_right' (ν := mendelMaskLaw I)).measurable

omit [Nonempty I] in
theorem mendelQuenchedPrefixScore_mem_Icc [Finite A] (x : A → GeneSlot I) {N : ℕ}
    (g : (Fin N → Setoid A) → ℝ) (hg : ∀ z, g z ∈ Set.Icc 0 1) (G : ℕ → PedigreeLayer I) :
    mendelQuenchedPrefixScore x g G ∈ Set.Icc 0 1 := by
  let F (M : ℕ → SegregationMask I) := mendelPrefixScore g (mendelSampleTrace G 0 x M)
  have hBound (M : ℕ → SegregationMask I) : F M ∈ Set.Icc 0 1 := hg _
  have hF : Measurable F := (measurable_mendelPrefixScore g).comp
    (measurable_mendelSampleTrace G 0 x)
  have hInt : Integrable F (mendelMaskLaw I) :=
    Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ fun M => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hBound M).1]
      exact (hBound M).2)
  change (∫ M, F M ∂mendelMaskLaw I) ∈ Set.Icc 0 1
  exact ⟨integral_nonneg (fun M => (hBound M).1),
    (integral_mono hInt (integrable_const (1 : ℝ)) (fun M => (hBound M).2)).trans_eq
      (by simp)⟩

private theorem mul_mem_Icc_zero_one {u v : ℝ} (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    u * v ∈ Set.Icc 0 1 :=
  ⟨mul_nonneg hu.1 hv.1, by simpa using mul_le_mul hu.2 hv.2 hv.1 zero_le_one⟩

variable [Fintype A] [DecidableEq A]

theorem integral_mendelQuenchedPrefixScore_eq_annealed (x : A → GeneSlot I) {N : ℕ}
    (g : (Fin N → Setoid A) → ℝ) (hg : ∀ z, g z ∈ Set.Icc 0 1) :
    (∫ G, mendelQuenchedPrefixScore x g G ∂mendelPedigreeLaw I) =
      ∫ w, mendelPrefixScore g w ∂(mendelAnnealedSampleChain I A).pathLaw x := by
  classical
  let J (p : MendelSampleInput I) := mendelPrefixScore g (mendelSampleTrace p.1 0 x p.2)
  have hT := measurable_mendelSampleTrace_pedigree_mask 0 x
  have hJ : Measurable J := (measurable_mendelPrefixScore g).comp hT
  have hJInt : Integrable J ((mendelPedigreeLaw I).prod (mendelMaskLaw I)) :=
    Integrable.of_bound hJ.aestronglyMeasurable 1 (ae_of_all _ fun p => by
      have h : J p ∈ Set.Icc 0 1 := hg _
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2)
  change (∫ G, ∫ M, J (G, M) ∂mendelMaskLaw I ∂mendelPedigreeLaw I) = _
  rw [← integral_prod _ hJInt, ← map_mendelAnnealedSampleInput_eq_pathLaw x,
    integral_map hT.aemeasurable (measurable_mendelPrefixScore g).aestronglyMeasurable]

private theorem integral_mendelSharedReplicaScore_second_moment
    (x : A → GeneSlot I) {N : ℕ} (g : (Fin N → Setoid A) → ℝ)
    (hg : ∀ z, g z ∈ Set.Icc 0 1) :
    (∫ w, mendelPrefixScore g (fun t => (w t).1) * mendelPrefixScore g (fun t => (w t).2)
      ∂(mendelReplicaChain I A A).pathLaw (x, x)) =
      ∫ G, (mendelQuenchedPrefixScore x g G) ^ 2 ∂mendelPedigreeLaw I := by
  let F (w : ℕ → MendelReplicaState I A A) :=
    mendelPrefixScore g (fun t => (w t).1) * mendelPrefixScore g (fun t => (w t).2)
  have h₁ : Measurable (fun w : ℕ → MendelReplicaState I A A => fun t => (w t).1) :=
    Measurable.of_eval fun t => measurable_fst.comp (measurable_pi_apply t)
  have h₂ : Measurable (fun w : ℕ → MendelReplicaState I A A => fun t => (w t).2) :=
    Measurable.of_eval fun t => measurable_snd.comp (measurable_pi_apply t)
  have hF : Measurable F := ((measurable_mendelPrefixScore g).comp h₁).mul
    ((measurable_mendelPrefixScore g).comp h₂)
  have hBound (w : ℕ → MendelReplicaState I A A) : F w ∈ Set.Icc 0 1 := by
    apply mul_mem_Icc_zero_one (hg _) (hg _)
  let J (p : MendelSharedReplicaInput I) := F (mendelSharedReplicaPath (x, x) p)
  have hm := measurable_mendelSharedReplicaPath (x, x)
  have hJ : Measurable J := hF.comp hm
  have hJInt : Integrable J
      ((mendelPedigreeLaw I).prod ((mendelMaskLaw I).prod (mendelMaskLaw I))) :=
    Integrable.of_bound hJ.aestronglyMeasurable 1 (ae_of_all _ fun p => by
      have h : J p ∈ Set.Icc 0 1 := hBound _
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2)
  change (∫ w, F w ∂(mendelReplicaChain I A A).pathLaw (x, x)) = _
  rw [← map_mendelSharedReplicaPath_eq_pathLaw (x, x),
    integral_map hm.aemeasurable hF.aestronglyMeasurable, integral_prod _ hJInt]
  apply integral_congr_ae
  refine ae_of_all _ fun G => ?_
  let L (M : ℕ → SegregationMask I) := mendelPrefixScore g (mendelSampleTrace G 0 x M)
  change (∫ z, L z.1 * L z.2 ∂(mendelMaskLaw I).prod (mendelMaskLaw I)) =
    (∫ M, L M ∂mendelMaskLaw I) ^ 2
  rw [integral_prod_mul, pow_two]

private theorem integral_mendelIndependentReplicaScore_first_moment_sq
    (x : A → GeneSlot I) {N : ℕ} (g : (Fin N → Setoid A) → ℝ)
    (hg : ∀ z, g z ∈ Set.Icc 0 1) :
    (∫ w, mendelPrefixScore g (fun t => (w t).1) * mendelPrefixScore g (fun t => (w t).2)
      ∂(mendelIndependentReplicaChain I A A).pathLaw (x, x)) =
      (∫ G, mendelQuenchedPrefixScore x g G ∂mendelPedigreeLaw I) ^ 2 := by
  let F (w : ℕ → MendelReplicaState I A A) :=
    mendelPrefixScore g (fun t => (w t).1) * mendelPrefixScore g (fun t => (w t).2)
  have h₁ : Measurable (fun w : ℕ → MendelReplicaState I A A => fun t => (w t).1) :=
    Measurable.of_eval fun t => measurable_fst.comp (measurable_pi_apply t)
  have h₂ : Measurable (fun w : ℕ → MendelReplicaState I A A => fun t => (w t).2) :=
    Measurable.of_eval fun t => measurable_snd.comp (measurable_pi_apply t)
  have hF : Measurable F := ((measurable_mendelPrefixScore g).comp h₁).mul
    ((measurable_mendelPrefixScore g).comp h₂)
  let Tr (p : MendelSampleInput I) := mendelSampleTrace p.1 0 x p.2
  let J (p : MendelSampleInput I) := mendelPrefixScore g (Tr p)
  let P := (mendelPedigreeLaw I).prod (mendelMaskLaw I)
  have hTr : Measurable Tr := measurable_mendelSampleTrace_pedigree_mask 0 x
  have hm : Measurable (mendelIndependentReplicaPath (x, x)) :=
    Measurable.of_eval fun t => (((measurable_pi_apply t).comp hTr).comp measurable_fst).prodMk
      (((measurable_pi_apply t).comp hTr).comp measurable_snd)
  have hJ : Measurable J := (measurable_mendelPrefixScore g).comp hTr
  have hJInt : Integrable J P :=
    Integrable.of_bound hJ.aestronglyMeasurable 1 (ae_of_all _ fun p => by
      have h : J p ∈ Set.Icc 0 1 := hg _
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2)
  change (∫ w, F w ∂(mendelIndependentReplicaChain I A A).pathLaw (x, x)) = _
  rw [← map_mendelIndependentReplicaPath_eq_pathLaw (x, x),
    integral_map hm.aemeasurable hF.aestronglyMeasurable]
  change (∫ p, J p.1 * J p.2 ∂P.prod P) = _
  rw [integral_prod_mul, ← pow_two, integral_prod _ hJInt]
  rfl

omit [DecidableEq A] in
theorem variance_mendelQuenchedPrefixScore_le (x : A → GeneSlot I) {N : ℕ}
    (g : (Fin N → Setoid A) → ℝ) (hg : ∀ z, g z ∈ Set.Icc 0 1) :
    variance (mendelQuenchedPrefixScore x g) (mendelPedigreeLaw I) ≤
      (2 * (Fintype.card A : ℝ) ^ 2 / (Fintype.card I : ℝ)) *
        (2 * mendelCrossSlotCount (x, x) +
          (N : ℝ) * (Fintype.card A : ℝ) ^ 2 / (Fintype.card I : ℝ)) := by
  classical
  let f (z : Fin N → MendelReplicaState I A A) :=
    g (fun i => Setoid.ker (z i).1) * g (fun i => Setoid.ker (z i).2)
  have hf (u v : Fin N → MendelReplicaState I A A)
      (h : ∀ i, MendelReplicaSamePartition (u i) (v i)) : f u = f v := by
    unfold f
    rw [show (fun i => Setoid.ker (u i).1) = (fun i => Setoid.ker (v i).1) from
      funext fun i => (h i).1, show (fun i => Setoid.ker (u i).2) =
        (fun i => Setoid.ker (v i).2) from funext fun i => (h i).2]
  have hb (z : Fin N → MendelReplicaState I A A) : f z ∈ Set.Icc 0 1 :=
    mul_mem_Icc_zero_one (hg _) (hg _)
  have hp : MemLp (mendelQuenchedPrefixScore x g) 2 (mendelPedigreeLaw I) :=
    memLp_of_bounded (ae_of_all _ (mendelQuenchedPrefixScore_mem_Icc x g hg))
      (measurable_mendelQuenchedPrefixScore x g).aestronglyMeasurable 2
  have h := abs_integral_mendelReplica_partition_prefix_sub_independent_le (x, x) N f hf hb
  change |(∫ w, mendelPrefixScore g (fun t => (w t).1) * mendelPrefixScore g (fun t => (w t).2)
      ∂(mendelReplicaChain I A A).pathLaw (x, x)) -
    (∫ w, mendelPrefixScore g (fun t => (w t).1) * mendelPrefixScore g (fun t => (w t).2)
      ∂(mendelIndependentReplicaChain I A A).pathLaw (x, x))| ≤ _ at h
  rw [integral_mendelSharedReplicaScore_second_moment x g hg,
    integral_mendelIndependentReplicaScore_first_moment_sq x g hg] at h
  rw [variance_eq_sub hp]
  simpa only [← pow_two, ← two_mul, Pi.pow_apply] using (le_abs_self _).trans h

end Rhone.Coalescent.PedigreeConditioning
