/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ARG.FiniteLaminarParity
public import Rhone.Coalescent.SmcPrime.TreeMRCAClades
public import Rhone.Coalescent.SmcPrime.KingmanActiveUnique
public import Rhone.Coalescent.SmcPrime.KingmanChronology
public import Rhone.Coalescent.SmcPrime.KingmanNonnegative
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Independence.Basic

/-! # Parent-independent mutation on finite clade arrays -/

public section
namespace Rhone.Coalescent.SmcPrime

open MeasureTheory ProbabilityTheory Finset IntervalProcess
open scoped ENNReal NNReal unitInterval

private noncomputable def resetCandidates {m n : ℕ} (C : Fin m → Finset (Fin n))
    (z : Fin m → Bool) (i : Fin n) : Finset (Fin m) :=
  univ.filter fun b => z b = true ∧ i ∈ C b

private noncomputable def minimumCardBranch {m n : ℕ} (C : Fin m → Finset (Fin n))
    (S : Finset (Fin m)) : Option (Fin m) :=
  if h : S.Nonempty then some (Classical.choose (S.exists_min_image (fun b => (C b).card) h))
  else none

noncomputable def treePIMLastReset {m n : ℕ} (C : Fin m → Finset (Fin n))
    (z : Fin m → Bool) (i : Fin n) : Option (Fin m) :=
  minimumCardBranch C (resetCandidates C z i)

private theorem minimumCardBranch_eq_some {m n : ℕ} {C : Fin m → Finset (Fin n)}
    {S : Finset (Fin m)} {b : Fin m} (hb : minimumCardBranch C S = some b) :
    b ∈ S ∧ ∀ a ∈ S, (C b).card ≤ (C a).card := by
  unfold minimumCardBranch at hb
  split_ifs at hb with hS
  · obtain rfl := Option.some.inj hb
    exact Classical.choose_spec (S.exists_min_image (fun b => (C b).card) hS)

private theorem minimumCardBranch_ne_none {m n : ℕ} (C : Fin m → Finset (Fin n))
    {S : Finset (Fin m)} (hS : S.Nonempty) : minimumCardBranch C S ≠ none := by
  simp [minimumCardBranch, hS]

private theorem mem_resetCandidates {m n : ℕ} {C : Fin m → Finset (Fin n)}
    {z : Fin m → Bool} {i : Fin n} {b : Fin m} :
    b ∈ resetCandidates C z i ↔ z b = true ∧ i ∈ C b := by
  classical
  simp [resetCandidates]

theorem treePIMLastReset_eq_iff {m n : ℕ} (C : Fin m → Finset (Fin n))
    (hC : ∀ b c, (C b ∩ C c).Nonempty → C b ⊆ C c ∨ C c ⊆ C b)
    (z : Fin m → Bool) (i j : Fin n) :
    treePIMLastReset C z i = treePIMLastReset C z j ↔
      ∀ b, z b = true → (i ∈ C b ↔ j ∈ C b) := by
  classical
  constructor
  · intro he b hz
    have hf (i j : Fin n) (he : treePIMLastReset C z i = treePIMLastReset C z j)
        (hi : i ∈ C b) (hj : j ∉ C b) : False := by
      have hb : b ∈ resetCandidates C z i := mem_resetCandidates.mpr ⟨hz, hi⟩
      cases ht : treePIMLastReset C z i with
      | none => exact minimumCardBranch_ne_none C ⟨b,hb⟩ ht
      | some k =>
          have hk := minimumCardBranch_eq_some ht
          have hk' : treePIMLastReset C z j = some k := he.symm.trans ht
          have hjk := (mem_resetCandidates.mp (minimumCardBranch_eq_some hk').1).2
          have hik := (mem_resetCandidates.mp hk.1).2
          rcases hC b k ⟨i, mem_inter.mpr ⟨hi,hik⟩⟩ with hsub | hsub
          · have hstrict : C b ⊂ C k := ⟨hsub, fun h => hj (h hjk)⟩
            exact (not_lt_of_ge (hk.2 b hb)) (Finset.card_lt_card hstrict)
          · exact hj (hsub hjk)
    exact ⟨fun hi => by_contra fun hj => hf i j he hi hj,
      fun hj => by_contra fun hi => hf j i he.symm hj hi⟩
  · intro h
    have hh : resetCandidates C z i = resetCandidates C z j := by
      ext b
      simp only [mem_resetCandidates]
      exact and_congr_right (h b)
    unfold treePIMLastReset
    rw [hh]

private noncomputable def retention (θ : ℝ≥0) (L : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨Real.exp (-((θ : ℝ) / 2) * max 0 L), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (le_max_left _ _))⟩

private noncomputable def maskLaw {m : ℕ} (θ : ℝ≥0) (L : Fin m → ℝ) :
    Measure (Fin m → Bool) :=
  Measure.pi (fun b => bernoulliMeasure false true (retention θ (L b)))

private noncomputable def resetColors {m K : ℕ} (π : PMF (Fin K)) :
    Measure (Option (Fin m) → Fin K) :=
  Measure.pi (fun _ => π.toMeasure)

private noncomputable def typedGivenMask {m n K : ℕ} (π : PMF (Fin K))
    (C : Fin m → Finset (Fin n)) (z : Fin m → Bool) : Measure (Fin n → Fin K) :=
  (resetColors π).map (fun w i => w (treePIMLastReset C z i))

private theorem typedGivenMask_isProbability {m n K : ℕ} (π : PMF (Fin K))
    (C : Fin m → Finset (Fin n)) (z : Fin m → Bool) :
    IsProbabilityMeasure (typedGivenMask π C z) := by
  unfold typedGivenMask resetColors
  exact (Measure.isProbabilityMeasure_map_iff
    (Measurable.of_discrete.aemeasurable)).mpr inferInstance

private noncomputable def cladePIMLaw {m n K : ℕ} (π : PMF (Fin K)) (θ : ℝ≥0)
    (C : Fin m → Finset (Fin n)) (L : Fin m → ℝ) : Measure (Fin n → Fin K) :=
  ∑ z : Fin m → Bool, maskLaw θ L {z} • typedGivenMask π C z

private theorem maskLaw_isProbability {m : ℕ} (θ : ℝ≥0) (L : Fin m → ℝ) :
    IsProbabilityMeasure (maskLaw θ L) := by
  unfold maskLaw
  infer_instance

private theorem cladePIMLaw_isProbability {m n K : ℕ} (π : PMF (Fin K)) (θ : ℝ≥0)
    (C : Fin m → Finset (Fin n)) (L : Fin m → ℝ) :
    IsProbabilityMeasure (cladePIMLaw π θ C L) := by
  let : IsProbabilityMeasure (maskLaw θ L) := maskLaw_isProbability θ L
  have hμ (z : Fin m → Bool) : (typedGivenMask π C z) Set.univ = 1 :=
    (typedGivenMask_isProbability π C z).measure_univ
  constructor
  simp only [cladePIMLaw, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, hμ, mul_one]
  simp

private theorem coe_unitInterval (p : Set.Icc (0 : ℝ) 1) :
    (unitInterval.toNNReal p : ℝ≥0∞) = ENNReal.ofReal (p : ℝ) := by
  simpa only [unitInterval.coe_toNNReal] using
    (ENNReal.ofReal_coe_nnreal (p := unitInterval.toNNReal p)).symm

private theorem measurable_maskLaw_singleton {m : ℕ} (θ : ℝ≥0) (z : Fin m → Bool) :
    Measurable (fun L : Fin m → ℝ => maskLaw θ L {z}) := by
  unfold maskLaw
  simp only [Measure.pi_singleton]
  apply Finset.measurable_prod
  intro b _
  have h (L : Fin m → ℝ) :
      bernoulliMeasure false true (retention θ (L b)) {z b} =
        ENNReal.ofReal (if z b then 1 - (retention θ (L b) : ℝ) else retention θ (L b)) := by
    classical
    cases z b <;> simp [bernoulliMeasure_apply _ (measurableSet_singleton _), coe_unitInterval]
  simp_rw [h]
  apply Measurable.ennreal_ofReal
  unfold retention
  fun_prop

@[expose] noncomputable def positiveCarrier {N : ℕ} (B : Branch N) : Finset (Fin N) :=
  if 0 < branchLength B then B.1 else ∅

private theorem measurable_positiveCarrier (N : ℕ) :
    Measurable (positiveCarrier (N := N)) :=
  Measurable.ite (measurableSet_lt measurable_const (branchLength_measurable N))
    measurable_fst measurable_const

noncomputable def treePIMMutationKernel {N K : ℕ} (π : PMF (Fin K)) (θ : ℝ≥0) :
    Kernel (Tree N) (Fin N → Fin K) where
  toFun T := cladePIMLaw π θ (fun b => positiveCarrier (T.2 b)) (fun b => branchLength (T.2 b))
  measurable' := by
    apply measurable_sigma_of_fibers
    intro m
    apply Measure.measurable_of_measurable_coe
    intro s hs
    change Measurable (fun B : Fin m → Branch N =>
      cladePIMLaw π θ (fun b => positiveCarrier (B b)) (fun b => branchLength (B b)) s)
    simp only [cladePIMLaw, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.measurable_sum _ fun z _ => Measurable.mul ?_ ?_
    · exact (measurable_maskLaw_singleton θ z).comp
        (measurable_pi_iff.mpr fun b => (branchLength_measurable N).comp (measurable_pi_apply b))
    · exact (Measurable.of_discrete (f := fun C : Fin m → Finset (Fin N) =>
        typedGivenMask π C z s)).comp
          (measurable_pi_iff.mpr fun b =>
            (measurable_positiveCarrier N).comp (measurable_pi_apply b))

instance treePIMMutationKernel_isMarkov {N K : ℕ} (π : PMF (Fin K)) (θ : ℝ≥0) :
    IsMarkovKernel (treePIMMutationKernel (N := N) π θ) :=
  ⟨fun T => by
    unfold treePIMMutationKernel
    exact cladePIMLaw_isProbability π θ (fun b => positiveCarrier (T.2 b))
      (fun b => branchLength (T.2 b))⟩

private noncomputable def separatingBranches {m n : ℕ} (C : Fin m → Finset (Fin n))
    (i j : Fin n) : Finset (Fin m) := by
  classical
  exact univ.filter fun b => ¬ (i ∈ C b ↔ j ∈ C b)

private theorem maskLaw_lastReset_equal_on {m n : ℕ} (θ : ℝ≥0) (L : Fin m → ℝ)
    (C : Fin m → Finset (Fin n))
    (hC : ∀ b c, (C b ∩ C c).Nonempty → C b ⊆ C c ∨ C c ⊆ C b)
    (P : Finset (Fin n × Fin n)) :
    maskLaw θ L {z | ∀ p ∈ P, treePIMLastReset C z p.1 = treePIMLastReset C z p.2} =
      ENNReal.ofReal (Real.exp (-((θ : ℝ) / 2) *
        ∑ b ∈ P.biUnion (fun p => separatingBranches C p.1 p.2), max 0 (L b))) := by
  classical
  let S := P.biUnion (fun p => separatingBranches C p.1 p.2)
  have hset : {z | ∀ p ∈ P, treePIMLastReset C z p.1 = treePIMLastReset C z p.2} =
      (S : Set (Fin m)).pi (fun _ => {false}) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_singleton_iff, treePIMLastReset_eq_iff C hC,
      mem_coe, S, mem_biUnion, separatingBranches, mem_filter, mem_univ, true_and]
    constructor
    · rintro h b ⟨p,hp,hsep⟩
      cases hz : z b
      · rfl
      · exact absurd (h p hp b hz) hsep
    · intro h p hp b hb
      by_contra hf
      exact Bool.noConfusion (hb.symm.trans (h b ⟨p,hp,hf⟩))
  have hr (b : Fin m) :
      bernoulliMeasure false true (retention θ (L b)) {false} =
        ENNReal.ofReal (Real.exp (-((θ : ℝ) / 2) * max 0 (L b))) := by
    simp [bernoulliMeasure_apply _ (measurableSet_singleton _), coe_unitInterval, retention]
  rw [hset, maskLaw, Measure.pi_pi_finset]
  simp_rw [hr]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
    ← Real.exp_sum, ← mul_sum]

private theorem maskLaw_lastReset_eq {m n : ℕ} (θ : ℝ≥0) (L : Fin m → ℝ)
    (C : Fin m → Finset (Fin n))
    (hC : ∀ b c, (C b ∩ C c).Nonempty → C b ⊆ C c ∨ C c ⊆ C b)
    (i j : Fin n) :
    maskLaw θ L {z | treePIMLastReset C z i = treePIMLastReset C z j} =
      ENNReal.ofReal (Real.exp (-((θ : ℝ) / 2) *
        ∑ b ∈ separatingBranches C i j, max 0 (L b))) := by
  classical
  simpa using maskLaw_lastReset_equal_on θ L C hC {(i, j)}

private noncomputable def drawRepresentative {n : ℕ} (e : Fin n × Fin n → Bool)
    (i : Fin n) : Fin n := by
  classical
  let S := univ.filter (fun j => e (i,j) = true)
  exact if h : S.Nonempty then S.min' h else i

private noncomputable def labelTable {n : ℕ} {ι : Type*} (f : Fin n → ι) :
    Fin n × Fin n → Bool := by
  classical
  exact fun ij => decide (f ij.1 = f ij.2)

private theorem drawRepresentative_labelTable {n : ℕ} {ι : Type*} (f : Fin n → ι) (i : Fin n) :
    f (drawRepresentative (labelTable f) i) = f i := by
  classical
  have h : (univ.filter (fun j => labelTable f (i,j) = true)).Nonempty :=
    ⟨i, by simp [labelTable]⟩
  have hm := Finset.min'_mem _ h
  unfold drawRepresentative
  rw [dite_eq_left h]
  simpa [labelTable, eq_comm] using (mem_filter.mp hm).2

private theorem drawRepresentative_eq_of_label_eq {n : ℕ} {ι : Type*} (f : Fin n → ι)
    {i j : Fin n} (hh : f i = f j) :
    drawRepresentative (labelTable f) i = drawRepresentative (labelTable f) j := by
  classical
  have he : (fun k => labelTable f (i,k) = true) = fun k => labelTable f (j,k) = true := by
    funext k
    simp [labelTable, hh]
  unfold drawRepresentative
  simp only [he]
  by_cases h : (univ.filter (fun k => labelTable f (j,k) = true)).Nonempty
  · simp [h]
  · exact (h ⟨j, by simp [labelTable]⟩).elim

private noncomputable def drawColorLaw {n K : ℕ} (π : PMF (Fin K))
    (e : Fin n × Fin n → Bool) : Measure (Fin n → Fin K) :=
  (Measure.pi fun _ : Fin n => π.toMeasure).map (fun w i => w (drawRepresentative e i))

private theorem iidLabelColors_atom {n K : ℕ} {ι : Type*} [Fintype ι]
    (π : PMF (Fin K)) (f : Fin n → ι) (w : Fin n → Fin K) :
    ((Measure.pi fun _ : ι => π.toMeasure).map (fun x i => x (f i))) {w} =
      @ite ℝ≥0∞ (∀ i j, f i = f j → w i = w j) (Classical.propDecidable _)
        (∏ j ∈ univ.image (drawRepresentative (labelTable f)), π (w j)) 0 := by
  classical
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  let r := drawRepresentative (labelTable f)
  let S : Finset (Fin n) := univ.image r
  have hfr (i : Fin n) : f (r i) = f i := drawRepresentative_labelTable f i
  have hr (i : Fin n) : r (r i) = r i := drawRepresentative_eq_of_label_eq f (hfr i)
  have hf : Set.InjOn f (↑S : Set (Fin n)) := by
    intro i hi j hj h
    obtain ⟨i',_,rfl⟩ := mem_image.mp hi
    obtain ⟨j',_,rfl⟩ := mem_image.mp hj
    exact (hr i').symm.trans ((drawRepresentative_eq_of_label_eq f h).trans (hr j'))
  by_cases h : ∀ i j, f i = f j → w i = w j
  · rw [ite_eq_left h]
    let a (v : ι) : Set (Fin K) := {t | ∀ i, f i = v → t = w i}
    have he : (fun (x : ι → Fin K) i => x (f i)) ⁻¹' {w} = (↑(S.image f) : Set ι).pi a := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, mem_coe, a,
        Set.mem_ofPred_eq]
      constructor
      · rintro rfl v _ i rfl
        rfl
      · intro hx
        funext i
        have hm : f i ∈ S.image f := by
          rw [← hfr i]
          exact mem_image.mpr ⟨r i, mem_image.mpr ⟨i,mem_univ _,rfl⟩,rfl⟩
        exact hx (f i) hm i rfl
    rw [he, Measure.pi_pi_finset, Finset.prod_image hf]
    apply prod_congr rfl
    intro i _
    have hai : a (f i) = {w i} := by
      ext t
      simp only [a, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun hh => hh i rfl, fun hh j hj => hh.trans (h j i hj).symm⟩
    rw [hai, π.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  · rw [ite_eq_right h]
    have he : (fun (x : ι → Fin K) i => x (f i)) ⁻¹' {w} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      change (fun i => x (f i)) = w at hx
      exact h fun i j hh => by rw [← hx]; exact congrArg x hh
    rw [he, measure_empty]

private theorem typedGivenMask_eq_drawColorLaw {m n K : ℕ} (π : PMF (Fin K))
    (C : Fin m → Finset (Fin n)) (z : Fin m → Bool) :
    typedGivenMask π C z = drawColorLaw π (labelTable (treePIMLastReset C z)) := by
  let f := treePIMLastReset C z
  let r := drawRepresentative (labelTable f)
  have he (i j : Fin n) : r i = r j ↔ f i = f j :=
    ⟨fun h => (drawRepresentative_labelTable f i).symm.trans
      ((congrArg f h).trans (drawRepresentative_labelTable f j)),
      drawRepresentative_eq_of_label_eq f⟩
  have he' : labelTable r = labelTable f := by
    funext p
    simp [labelTable, he p.1 p.2]
  apply Measure.ext_of_singleton
  intro w
  unfold typedGivenMask resetColors drawColorLaw
  change ((Measure.pi fun _ : Option (Fin m) => π.toMeasure).map (fun x i => x (f i))) {w} =
    ((Measure.pi fun _ : Fin n => π.toMeasure).map (fun x i => x (r i))) {w}
  rw [iidLabelColors_atom, iidLabelColors_atom, he']
  by_cases h : ∀ i j, f i = f j → w i = w j
  · have h' : ∀ i j, r i = r j → w i = w j :=
      fun i j hij => h i j ((he i j).1 hij)
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬ ∀ i j, r i = r j → w i = w j :=
      fun hh => h fun i j hij => hh i j ((he i j).2 hij)
    rw [ite_eq_right h, ite_eq_right h']

private theorem typedGivenMask_pair {m n K : ℕ} (π : PMF (Fin K))
    (C : Fin m → Finset (Fin n)) (z : Fin m → Bool) (i j : Fin n) (a b : Fin K) :
    typedGivenMask π C z {w | w i = a ∧ w j = b} =
      if treePIMLastReset C z i = treePIMLastReset C z j
        then if a = b then π a else 0
        else π a * π b := by
  let r := treePIMLastReset C z i
  let s := treePIMLastReset C z j
  rw [typedGivenMask, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  change (resetColors π) {w | w r = a ∧ w s = b} = if r = s then _ else _
  have hcoord (k : Option (Fin m)) (c : Fin K) : (resetColors π) {w | w k = c} = π c := by
    unfold resetColors
    have he := congrArg (fun μ : Measure (Fin K) => μ {c})
      (measurePreserving_eval (μ := fun _ : Option (Fin m) => π.toMeasure) k).map_eq
    change ((Measure.pi fun _ : Option (Fin m) => π.toMeasure).map
      (fun w => w k)) {c} = π.toMeasure {c} at he
    rw [Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton c)] at he
    exact he.trans (π.toMeasure_apply_singleton c (measurableSet_singleton c))
  by_cases hrs : r = s
  · rw [ite_eq_left hrs, ← hrs]
    by_cases hab : a = b
    · subst b
      simpa using hcoord r a
    · have he : {w : Option (Fin m) → Fin K | w r = a ∧ w r = b} = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun hw => hab (hw.1.symm.trans hw.2)
      rw [ite_eq_right hab, he, measure_empty]
  · rw [ite_eq_right hrs]
    have hi : iIndepFun (fun (k : Option (Fin m)) (w : Option (Fin m) → Fin K) => w k)
        (resetColors π) := by
      unfold resetColors
      exact iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
    have he := (hi.indepFun hrs).measure_inter_preimage_eq_mul {a} {b}
      (measurableSet_singleton a) (measurableSet_singleton b)
    change (resetColors π) {w | w r = a ∧ w s = b} =
      (resetColors π) {w | w r = a} * (resetColors π) {w | w s = b} at he
    rw [he, hcoord, hcoord]

private theorem cladePIMLaw_pair {m n K : ℕ} (π : PMF (Fin K)) (θ : ℝ≥0)
    (L : Fin m → ℝ) (C : Fin m → Finset (Fin n))
    (hC : ∀ b c, (C b ∩ C c).Nonempty → C b ⊆ C c ∨ C c ⊆ C b)
    (i j : Fin n) (a b : Fin K) :
    cladePIMLaw π θ C L {w | w i = a ∧ w j = b} =
      let v := ENNReal.ofReal (Real.exp (-((θ : ℝ) / 2) *
        ∑ k ∈ separatingBranches C i j, max 0 (L k)))
      v * (if a = b then π a else 0) + (1 - v) * (π a * π b) := by
  classical
  let E : Set (Fin m → Bool) := {z | treePIMLastReset C z i = treePIMLastReset C z j}
  let μ := maskLaw θ L
  let : IsProbabilityMeasure μ := maskLaw_isProbability θ L
  let D := if a = b then π a else 0
  let Q := π a * π b
  have hsplit (z : Fin m → Bool) :
      μ {z} * (if z ∈ E then D else Q) =
        E.indicator (fun z => μ {z}) z * D + Eᶜ.indicator (fun z => μ {z}) z * Q := by
    by_cases hz : z ∈ E <;> simp [hz]
  have hsum (S : Set (Fin m → Bool)) :
      (∑ z, S.indicator (fun z => μ {z}) z) = μ S := by
    simpa only [tsum_fintype] using
      Measure.tsum_indicator_apply_singleton μ S MeasurableSet.of_discrete
  have hc : μ Eᶜ = 1 - μ E := by
    rw [measure_compl MeasurableSet.of_discrete (measure_ne_top _ _), measure_univ]
  simp only [cladePIMLaw, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
    typedGivenMask_pair]
  change (∑ z, μ {z} * (if z ∈ E then D else Q)) = _
  simp_rw [hsplit, sum_add_distrib, ← Finset.sum_mul, hsum]
  rw [hc, show μ E = _ from maskLaw_lastReset_eq θ L C hC i j]

private theorem positiveCarrier_laminar {N : ℕ} (T : Tree N)
    (hn : TreeNormalized T) (hpos : TreeNonnegative T) (hc : TreeChronology T) :
    ∀ b c : Fin T.1, (positiveCarrier (T.2 b) ∩ positiveCarrier (T.2 c)).Nonempty →
      positiveCarrier (T.2 b) ⊆ positiveCarrier (T.2 c) ∨
        positiveCarrier (T.2 c) ⊆ positiveCarrier (T.2 b) := by
  intro b c h
  have hb : 0 < branchLength (T.2 b) := by
    by_contra hbn
    simp [positiveCarrier, hbn] at h
  have hq : 0 < branchLength (T.2 c) := by
    by_contra hcn
    simp [positiveCarrier, hcn] at h
  simp only [positiveCarrier, ite_eq_left hb, ite_eq_left hq] at h ⊢
  have ha (i : Fin T.1) (hi : 0 < branchLength (T.2 i)) :
      (T.2 i).1 ∈ timeClades T (T.2 i).2.1 := by
    apply branch_active_time_clade
    apply branch_active_of_normalized_bounds T hn i (T.2 i).2.1 le_rfl
    by_contra hle
    have hh : (T.2 i).2.2 - (T.2 i).2.1 ≤ 0 := sub_nonpos.mpr (le_of_not_gt hle)
    simp [branchLength, max_eq_left hh] at hi
  rcases le_total (T.2 b).2.1 (T.2 c).2.1 with hbc | hcb
  · exact Or.inl (chronology_clade_subset_of_intersection T hc _ _ (hpos b) hbc _ _
      (ha b hb) (ha c hq) h)
  · exact Or.inr (chronology_clade_subset_of_intersection T hc _ _ (hpos c) hcb _ _
      (ha c hq) (ha b hb) (by simpa [inter_comm] using h))

noncomputable def treePIMSharedDrawLaw {N : ℕ} (θ : ℝ≥0) (T : Tree N) :
    Measure (Fin N × Fin N → Bool) :=
  (maskLaw θ (fun b => branchLength (T.2 b))).map
    (fun z => labelTable (treePIMLastReset (fun b => positiveCarrier (T.2 b)) z))

instance treePIMSharedDrawLaw_isProbability {N : ℕ} (θ : ℝ≥0) (T : Tree N) :
    IsProbabilityMeasure (treePIMSharedDrawLaw θ T) := by
  unfold treePIMSharedDrawLaw maskLaw
  exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

theorem treePIMSharedDrawLaw_all_true_of_laminar {N : ℕ} (θ : ℝ≥0) (T : Tree N)
    (hC : ∀ b c : Fin T.1, (positiveCarrier (T.2 b) ∩ positiveCarrier (T.2 c)).Nonempty →
      positiveCarrier (T.2 b) ⊆ positiveCarrier (T.2 c) ∨
        positiveCarrier (T.2 c) ⊆ positiveCarrier (T.2 b))
    (P : Finset (Fin N × Fin N)) :
    treePIMSharedDrawLaw θ T {x | ∀ p ∈ P, x p = true} =
      ENNReal.ofReal (Real.exp (-((θ : ℝ) / 2) *
        ∑ b ∈ univ.filter (fun b : Fin T.1 => ∃ p ∈ P, ¬ (p.1 ∈ (T.2 b).1 ↔ p.2 ∈ (T.2 b).1)),
          branchLength (T.2 b))) := by
  classical
  unfold treePIMSharedDrawLaw
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  simp only [Set.preimage_ofPred_eq, labelTable, decide_eq_true_eq]
  rw [maskLaw_lastReset_equal_on θ _ _ hC]
  congr 3
  have hS : P.biUnion (fun p => separatingBranches
      (fun b => positiveCarrier (T.2 b)) p.1 p.2) =
      univ.filter (fun b : Fin T.1 => ∃ p ∈ P,
        ¬ (p.1 ∈ positiveCarrier (T.2 b) ↔ p.2 ∈ positiveCarrier (T.2 b))) := by
    ext b
    simp [separatingBranches]
  rw [hS]
  simp only [sum_filter]
  apply sum_congr rfl
  intro b _
  have hb := branchLength_nonneg (T.2 b)
  by_cases h : 0 < branchLength (T.2 b)
  · simp [positiveCarrier, h, max_eq_right hb]
  · simp [le_antisymm (not_lt.mp h) hb]

theorem treePIMSharedDrawLaw_all_true {N : ℕ} (θ : ℝ≥0) (T : Tree N)
    (hn : TreeNormalized T) (hp : TreeNonnegative T) (hc : TreeChronology T)
    (P : Finset (Fin N × Fin N)) :
    treePIMSharedDrawLaw θ T {x | ∀ p ∈ P, x p = true} =
      ENNReal.ofReal (Real.exp (-((θ : ℝ) / 2) *
        ∑ b ∈ univ.filter (fun b : Fin T.1 => ∃ p ∈ P, ¬ (p.1 ∈ (T.2 b).1 ↔ p.2 ∈ (T.2 b).1)),
          branchLength (T.2 b))) :=
  treePIMSharedDrawLaw_all_true_of_laminar θ T (positiveCarrier_laminar T hn hp hc) P

private theorem typedGivenMask_integral_product {m n K : ℕ} (π : PMF (Fin K))
    (C : Fin m → Finset (Fin n)) (z : Fin m → Bool) (φ : Fin n → Fin K → ℝ) :
    (∫ w, ∏ i, φ i (w i) ∂typedGivenMask π C z) =
      ∏ j : Option (Fin m),
        ∫ a, ∏ i ∈ univ.filter (fun i => treePIMLastReset C z i = j), φ i a ∂π.toMeasure := by
  classical
  unfold typedGivenMask
  rw [integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  unfold resetColors
  let f := treePIMLastReset C z
  calc
    _ = ∫ x : Option (Fin m) → Fin K, ∏ j : Option (Fin m),
        ∏ i ∈ univ.filter (fun i => f i = j), φ i (x j)
        ∂(Measure.pi fun _ : Option (Fin m) => π.toMeasure) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [← Finset.prod_fiberwise univ f (fun i => φ i (x (f i)))]
      apply prod_congr rfl
      intro j _
      exact prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ = _ := integral_fintype_prod_eq_prod
      (𝕜 := ℝ) (μ := fun _ : Option (Fin m) => π.toMeasure)
      (fun j a => ∏ i ∈ univ.filter (fun i => f i = j), φ i a)

theorem treePIMMutationKernel_integral_even_fibers {N K : ℕ} (π : PMF (Fin K))
    (θ : ℝ≥0) (T : Tree N) (sign : Fin K → ℝ) (S : Finset (Fin N))
    (hsign : ∀ k : ℕ, (∫ a, sign a ^ k ∂π.toMeasure) = if Even k then 1 else 0) :
    (∫ w, ∏ i ∈ S, sign (w i) ∂treePIMMutationKernel π θ T) =
      (treePIMSharedDrawLaw θ T).real
        {e | ∀ i ∈ S, Even (S.filter (fun j => e (j,i) = true)).card} := by
  classical
  let C := fun b : Fin T.1 => positiveCarrier (T.2 b)
  let μ := maskLaw θ (fun b => branchLength (T.2 b))
  let f := fun z => treePIMLastReset C z
  let F (w : Fin N → Fin K) := ∏ i, if i ∈ S then sign (w i) else 1
  let E : Set (Fin T.1 → Bool) := {z | ∀ i ∈ S, Even (S.filter (fun j => f z j = f z i)).card}
  have hF (w : Fin N → Fin K) : F w = ∏ i ∈ S, sign (w i) := by
    change (∏ i, if i ∈ S then sign (w i) else 1) = _
    rw [← prod_filter]
    simp
  have hval (z : Fin T.1 → Bool) : (∫ w, F w ∂typedGivenMask π C z) =
      if z ∈ E then 1 else 0 := by
    rw [show F = fun w => ∏ i, (fun i a => if i ∈ S then sign a else 1) i (w i) from rfl]
    rw [typedGivenMask_integral_product π C z (fun i a => if i ∈ S then sign a else 1)]
    have hblock (b : Option (Fin T.1)) (a : Fin K) :
        (∏ i ∈ univ.filter (fun i => f z i = b), if i ∈ S then sign a else 1) =
          sign a ^ (S.filter (fun i => f z i = b)).card := by
      rw [← prod_filter, prod_const]
      congr 2
      ext i
      simp [and_comm]
    change (∏ b : Option (Fin T.1), ∫ a,
      ∏ i ∈ univ.filter (fun i => f z i = b), if i ∈ S then sign a else 1 ∂π.toMeasure) = _
    simp_rw [hblock, hsign]
    by_cases hz : z ∈ E
    · rw [ite_eq_left hz]
      apply prod_eq_one
      intro b _
      apply ite_eq_left
      by_cases hb : (S.filter (fun i => f z i = b)).Nonempty
      · obtain ⟨i, hi⟩ := hb
        rw [← (mem_filter.mp hi).2]
        exact hz i (mem_filter.mp hi).1
      · rw [not_nonempty_iff_eq_empty.mp hb]
        simp
    · rw [ite_eq_right hz]
      change ¬ ∀ i ∈ S, Even (S.filter (fun j => f z j = f z i)).card at hz
      push Not at hz
      obtain ⟨i, _, hi⟩ := hz
      exact prod_eq_zero (mem_univ (f z i)) (ite_eq_right hi)
  have he : (fun z => labelTable (f z)) ⁻¹'
      {e | ∀ i ∈ S, Even (S.filter (fun j => e (j,i) = true)).card} = E := by
    ext z
    simp [labelTable, E]
  simp_rw [← hF]
  change (∫ w, F w ∂(∑ z, μ {z} • typedGivenMask π C z)) =
    (μ.map (fun z => labelTable (f z))).real _
  rw [measureReal_def, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, he]
  have hi (z : Fin T.1 → Bool) (_ : z ∈ univ) :
      Integrable F (μ {z} • typedGivenMask π C z) := by
    let := maskLaw_isProbability θ (fun b => branchLength (T.2 b))
    let := typedGivenMask_isProbability π C z
    exact (Integrable.of_finite (μ := typedGivenMask π C z)).smul_measure (measure_ne_top μ _)
  rw [integral_finsetSum_measure hi]
  simp_rw [integral_smul_measure, hval, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  have hE : (↑(univ.filter (fun z : Fin T.1 → Bool => z ∈ E)) : Set (Fin T.1 → Bool)) = E := by
    ext z
    simp
  rw [← ENNReal.toReal_sum, sum_measure_singleton, hE]
  intro z _
  let := maskLaw_isProbability θ (fun b => branchLength (T.2 b))
  exact measure_ne_top μ _

open FiniteLaminarParity in
theorem lastReset_fibers_even_iff {m N : ℕ} (C : Fin m → Finset (Fin N))
    (hC : ∀ b c, (C b ∩ C c).Nonempty → C b ⊆ C c ∨ C c ⊆ C b)
    (S : Finset (Fin N)) (z : Fin m → Bool) :
    (∀ i ∈ S, Even (S.filter (fun j => treePIMLastReset C z j = treePIMLastReset C z i)).card) ↔
      Even S.card ∧ ∀ b, z b = true → Even (S ∩ C b).card := by
  classical
  constructor
  · intro h
    refine ⟨even_card_of_even_fibers S _ h, fun b hb =>
      even_inter_of_even_fibers S (C b) _ h fun {i j} he hi => ?_⟩
    exact ((treePIMLastReset_eq_iff C hC z j i).mp he b hb).mpr hi
  · rintro ⟨hS, hE⟩ i hi
    let D := (univ.filter (fun b => z b = true)).image C
    have hD (A : Finset (Fin N)) : A ∈ D ↔ ∃ b, z b = true ∧ C b = A := by simp [D]
    have hlam (A) (hA : A ∈ D) (B) (hB : B ∈ D) :
        (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A := by
      obtain ⟨b, _, rfl⟩ := (hD A).mp hA
      obtain ⟨c, _, rfl⟩ := (hD B).mp hB
      exact hC b c
    have hev (A) (hA : A ∈ D) : Even (S ∩ A).card := by
      obtain ⟨b, hb, rfl⟩ := (hD A).mp hA
      exact hE b hb
    have he (j : Fin N) : treePIMLastReset C z j = treePIMLastReset C z i ↔
        cladeSignature D j = cladeSignature D i := by
      rw [treePIMLastReset_eq_iff C hC, cladeSignature_eq_iff]
      constructor
      · intro h A hA
        obtain ⟨b, hb, rfl⟩ := (hD A).mp hA
        exact h b hb
      · intro h b hb
        exact h (C b) ((hD _).mpr ⟨b, hb, rfl⟩)
    simpa only [he] using laminar_signature_even S D hS hlam hev i hi

@[expose] noncomputable def treeParityLength {N : ℕ} (T : Tree N) (S : Finset (Fin N)) : ℝ :=
  ∑ b : Fin T.1, if Even (S ∩ (T.2 b).1).card then 0 else branchLength (T.2 b)

theorem treePIMMutationKernel_integral_parity_length {N K : ℕ} (π : PMF (Fin K))
    (θ : ℝ≥0) (T : Tree N) (sign : Fin K → ℝ) (S : Finset (Fin N))
    (hsign : ∀ k : ℕ, (∫ a, sign a ^ k ∂π.toMeasure) = if Even k then 1 else 0)
    (hC : ∀ b c : Fin T.1, (positiveCarrier (T.2 b) ∩ positiveCarrier (T.2 c)).Nonempty →
      positiveCarrier (T.2 b) ⊆ positiveCarrier (T.2 c) ∨
        positiveCarrier (T.2 c) ⊆ positiveCarrier (T.2 b)) :
    (∫ w, ∏ i ∈ S, sign (w i) ∂treePIMMutationKernel π θ T) =
      if Even S.card then Real.exp (-((θ : ℝ) / 2) * treeParityLength T S) else 0 := by
  classical
  let C := fun b : Fin T.1 => positiveCarrier (T.2 b)
  let L := fun b : Fin T.1 => branchLength (T.2 b)
  let D := univ.filter fun b => ¬ Even (S ∩ C b).card
  rw [treePIMMutationKernel_integral_even_fibers π θ T sign S hsign]
  unfold Measure.real treePIMSharedDrawLaw
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have hE :
      (fun z => labelTable (treePIMLastReset C z)) ⁻¹'
        {e | ∀ i ∈ S, Even (S.filter (fun j => e (j,i) = true)).card} =
      {z | Even S.card ∧ z ∈ (D : Set (Fin T.1)).pi (fun _ => {false})} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, labelTable, decide_eq_true_eq,
      lastReset_fibers_even_iff C hC S z, Set.mem_pi, Set.mem_singleton_iff,
      mem_coe, D, mem_filter, mem_univ, true_and]
    apply and_congr_right
    intro _
    constructor
    · intro h b hb
      cases hz : z b
      · rfl
      · exact (hb (h b hz)).elim
    · intro h b hb
      by_contra hnot
      exact Bool.noConfusion (hb.symm.trans (h b hnot))
  change (maskLaw θ L ((fun z => labelTable (treePIMLastReset C z)) ⁻¹' _)).toReal = _
  rw [hE]
  by_cases hS : Even S.card
  · simp only [hS, true_and, ite_true]
    have hset : {z | z ∈ (D : Set (Fin T.1)).pi (fun _ => {false})} =
        (D : Set (Fin T.1)).pi (fun _ => {false}) := rfl
    rw [hset, maskLaw, Measure.pi_pi_finset]
    have hr (b : Fin T.1) :
        bernoulliMeasure false true (retention θ (L b)) {false} =
          ENNReal.ofReal (Real.exp (-((θ : ℝ) / 2) * L b)) := by
      have hL : 0 ≤ L b := by unfold L branchLength; positivity
      simp [bernoulliMeasure_apply _ (measurableSet_singleton _), coe_unitInterval,
        retention, max_eq_right hL]
    simp_rw [hr]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
      ← Real.exp_sum, ← mul_sum, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    congr 2
    dsimp only [D]
    rw [sum_filter, treeParityLength]
    apply sum_congr rfl
    intro b _
    by_cases hb : 0 < L b
    · change 0 < branchLength (T.2 b) at hb
      simp only [C, positiveCarrier, hb, ite_true, L]
      by_cases he : Even (S ∩ (T.2 b).1).card <;> simp [he]
    · have hL : L b = 0 := le_antisymm (le_of_not_gt hb) (by unfold L branchLength; positivity)
      have he : branchLength (T.2 b) = 0 := hL
      simp [hL, he]
  · simp [hS]

set_option maxRecDepth 4096 in
private theorem quartet_indicator {ι : Type*} [DecidableEq ι] (f : Fin 4 → ι) :
    (if ∀ i, Even (univ.filter (fun j => f j = f i)).card then (1 : ℤ) else 0) =
      (if f 0 = f 1 ∧ f 2 = f 3 then 1 else 0) +
      (if f 0 = f 2 ∧ f 1 = f 3 then 1 else 0) +
      (if f 0 = f 3 ∧ f 1 = f 2 then 1 else 0) -
      2 * (if ∀ i j, f i = f j then 1 else 0) := by
  have hfinite : ∀ g : Fin 4 → Fin 4,
      (if ∀ i, Even (univ.filter (fun j => g j = g i)).card then (1 : ℤ) else 0) =
        (if g 0 = g 1 ∧ g 2 = g 3 then 1 else 0) +
        (if g 0 = g 2 ∧ g 1 = g 3 then 1 else 0) +
        (if g 0 = g 3 ∧ g 1 = g 2 then 1 else 0) -
        2 * (if ∀ i j, g i = g j then 1 else 0) := by decide +kernel
  let := Fintype.ofFinite (Set.range f)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (β := Fin 4) (Fintype.card_range_le f)
  let g (i : Fin 4) := e ⟨f i, Set.mem_range_self i⟩
  have he (i j : Fin 4) : g i = g j ↔ f i = f j := by simp [g]
  simpa only [he] using hfinite g

def quartetPairings : Fin 3 → Finset (Fin 4 × Fin 4)
  | 0 => {(0,1),(2,3)}
  | 1 => {(0,2),(1,3)}
  | 2 => {(0,3),(1,2)}

noncomputable def coveredPairLength {N : ℕ} (T : Tree N) (P : Finset (Fin N × Fin N)) : ℝ :=
  ∑ b ∈ univ.filter (fun b : Fin T.1 =>
    ∃ p ∈ P, ¬ (p.1 ∈ (T.2 b).1 ↔ p.2 ∈ (T.2 b).1)), branchLength (T.2 b)

theorem treePIMMutationKernel_integral_quartet {K : ℕ} (π : PMF (Fin K))
    (θ : ℝ≥0) (T : Tree 4) (sign : Fin K → ℝ)
    (hsign : ∀ k : ℕ, (∫ a, sign a ^ k ∂π.toMeasure) = if Even k then 1 else 0)
    (hC : ∀ b c : Fin T.1, (positiveCarrier (T.2 b) ∩ positiveCarrier (T.2 c)).Nonempty →
      positiveCarrier (T.2 b) ⊆ positiveCarrier (T.2 c) ∨
        positiveCarrier (T.2 c) ⊆ positiveCarrier (T.2 b)) :
    (∫ w, ∏ i, sign (w i) ∂treePIMMutationKernel π θ T) =
      (∑ p, Real.exp (-((θ : ℝ) / 2) * coveredPairLength T (quartetPairings p))) -
        2 * Real.exp (-((θ : ℝ) / 2) * coveredPairLength T univ) := by
  classical
  let C := fun b : Fin T.1 => positiveCarrier (T.2 b)
  let μ := maskLaw θ (fun b => branchLength (T.2 b))
  let f := fun z => treePIMLastReset C z
  let E : Set (Fin T.1 → Bool) := {z | ∀ i, Even (univ.filter (fun j => f z j = f z i)).card}
  let A (p : Fin 3) : Set (Fin T.1 → Bool) :=
    {z | ∀ q ∈ quartetPairings p, f z q.1 = f z q.2}
  let B : Set (Fin T.1 → Bool) := {z | ∀ i j, f z i = f z j}
  have hE : (treePIMSharedDrawLaw θ T).real
      {e | ∀ i ∈ (univ : Finset (Fin 4)), Even (univ.filter (fun j => e (j,i) = true)).card} =
      μ.real E := by
    unfold Measure.real treePIMSharedDrawLaw
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    congr 2
    ext z
    simp [labelTable, E, f, C]
  have hA (p : Fin 3) : μ.real (A p) =
      Real.exp (-((θ : ℝ) / 2) * coveredPairLength T (quartetPairings p)) := by
    rw [show μ.real (A p) =
        (treePIMSharedDrawLaw θ T).real {e | ∀ q ∈ quartetPairings p, e q = true} by
      unfold Measure.real treePIMSharedDrawLaw
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      congr 2
      ext z
      simp [labelTable, A, f, C]]
    rw [measureReal_def, treePIMSharedDrawLaw_all_true_of_laminar θ T hC,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
    rfl
  have hB : μ.real B =
      Real.exp (-((θ : ℝ) / 2) * coveredPairLength T univ) := by
    rw [show μ.real B =
        (treePIMSharedDrawLaw θ T).real {e | ∀ q ∈ (univ : Finset (Fin 4 × Fin 4)), e q = true} by
      unfold Measure.real treePIMSharedDrawLaw
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      congr 2
      ext z
      simp [labelTable, B, f, C, Prod.forall]]
    rw [measureReal_def, treePIMSharedDrawLaw_all_true_of_laminar θ T hC,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
    rfl
  have hcomb (z : Fin T.1 → Bool) : E.indicator (1 : (Fin T.1 → Bool) → ℝ) z =
      (A 0).indicator 1 z + (A 1).indicator 1 z + (A 2).indicator 1 z -
        2 * B.indicator 1 z := by
    have h := quartet_indicator (f z)
    simp only [Set.indicator, Pi.one_apply, E, A, B, Set.mem_ofPred_eq, quartetPairings,
      Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    exact_mod_cast h
  rw [treePIMMutationKernel_integral_even_fibers π θ T sign univ hsign, hE, ← hB]
  simp_rw [← hA]
  rw [Fin.sum_univ_three]
  simp_rw [← integral_indicator_one (μ := μ) MeasurableSet.of_discrete]
  rw [show E.indicator (1 : (Fin T.1 → Bool) → ℝ) =
    fun z => (A 0).indicator 1 z + (A 1).indicator 1 z + (A 2).indicator 1 z -
      2 * B.indicator 1 z from funext hcomb]
  let := maskLaw_isProbability θ (fun b => branchLength (T.2 b))
  rw [integral_sub Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul]

theorem treePIMMutationKernel_integral_centered_product {N K : ℕ} (π : PMF (Fin K))
    (θ : ℝ≥0) (T : Tree N) (φ : Fin N → Fin K → ℝ)
    (hφ : ∀ S : Finset (Fin N), (∫ a, ∏ i ∈ S, φ i a ∂π.toMeasure) =
      if S = ∅ ∨ S = univ then 1 else 0) :
    (∫ w, ∏ i, φ i (w i) ∂treePIMMutationKernel π θ T) =
      (treePIMSharedDrawLaw θ T).real {e | ∀ p, e p = true} := by
  classical
  let C := fun b : Fin T.1 => positiveCarrier (T.2 b)
  let μ := maskLaw θ (fun b => branchLength (T.2 b))
  let f := fun z => treePIMLastReset C z
  let E : Set (Fin T.1 → Bool) := {z | ∀ i j, f z i = f z j}
  let F : (Fin N → Fin K) → ℝ := fun w => ∏ i, φ i (w i)
  have hval (z : Fin T.1 → Bool) : (∫ w, F w ∂typedGivenMask π C z) =
      if z ∈ E then 1 else 0 := by
    rw [show F = fun w => ∏ i, φ i (w i) from rfl, typedGivenMask_integral_product]
    simp_rw [hφ]
    by_cases hz : z ∈ E
    · rw [ite_eq_left hz]
      apply prod_eq_one
      intro j _
      by_cases he : (univ.filter (fun i => f z i = j)).Nonempty
      · obtain ⟨i,hi⟩ := he
        have hfull : univ.filter (fun i => f z i = j) = univ := by
          apply filter_true_of_mem
          intro k _
          exact (hz k i).trans (mem_filter.mp hi).2
        simp [f, hfull]
      · have hempty := not_nonempty_iff_eq_empty.mp he
        simp [f, hempty]
    · rw [ite_eq_right hz]
      change ¬ ∀ i j, f z i = f z j at hz
      push Not at hz
      obtain ⟨i,j,hij⟩ := hz
      apply prod_eq_zero (mem_univ (f z i))
      apply ite_eq_right
      rintro (he | he)
      · have hmem : i ∈ univ.filter (fun k => f z k = f z i) := by simp
        rw [he] at hmem
        exact Finset.notMem_empty _ hmem
      · have hmem : j ∈ univ.filter (fun k => f z k = f z i) := he.symm ▸ mem_univ j
        exact hij (mem_filter.mp hmem).2.symm
  have he : (fun z => labelTable (f z)) ⁻¹' {e | ∀ p, e p = true} = E := by
    ext z
    simp [labelTable, E, Prod.forall]
  change (∫ w, F w ∂(∑ z, μ {z} • typedGivenMask π C z)) =
    (μ.map (fun z => labelTable (f z))).real {e | ∀ p, e p = true}
  rw [measureReal_def, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, he]
  have hi (z : Fin T.1 → Bool) (_ : z ∈ univ) :
      Integrable F (μ {z} • typedGivenMask π C z) := by
    let := maskLaw_isProbability θ (fun b => branchLength (T.2 b))
    let := typedGivenMask_isProbability π C z
    exact (Integrable.of_finite (μ := typedGivenMask π C z)).smul_measure (measure_ne_top μ _)
  rw [integral_finsetSum_measure hi]
  simp_rw [integral_smul_measure, hval, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  have hE : (↑(univ.filter (fun z : Fin T.1 → Bool => z ∈ E)) : Set (Fin T.1 → Bool)) = E := by
    ext z
    simp
  rw [← ENNReal.toReal_sum, sum_measure_singleton, hE]
  intro z _
  let := maskLaw_isProbability θ (fun b => branchLength (T.2 b))
  exact measure_ne_top μ _

theorem treePIMMutationKernel_integral_centered_product_eq_treeLength_of_laminar {N K : ℕ}
    (π : PMF (Fin K)) (θ : ℝ≥0) (T : Tree N) (φ : Fin N → Fin K → ℝ)
    (hφ : ∀ S : Finset (Fin N), (∫ a, ∏ i ∈ S, φ i a ∂π.toMeasure) =
      if S = ∅ ∨ S = univ then 1 else 0)
    (hC : ∀ b c : Fin T.1, (positiveCarrier (T.2 b) ∩ positiveCarrier (T.2 c)).Nonempty →
      positiveCarrier (T.2 b) ⊆ positiveCarrier (T.2 c) ∨
        positiveCarrier (T.2 c) ⊆ positiveCarrier (T.2 b)) :
    (∫ w, ∏ i, φ i (w i) ∂treePIMMutationKernel π θ T) =
      Real.exp (-((θ : ℝ) / 2) * treeLength T) := by
  classical
  rw [treePIMMutationKernel_integral_centered_product π θ T φ hφ, measureReal_def]
  have he : {e : Fin N × Fin N → Bool | ∀ p, e p = true} =
      {e | ∀ p ∈ (univ : Finset (Fin N × Fin N)), e p = true} := by
    ext e
    simp
  rw [he, treePIMSharedDrawLaw_all_true_of_laminar θ T hC,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]
  congr 2
  unfold treeLength
  rw [sum_filter]
  apply sum_congr rfl
  intro b _
  by_cases hz : (T.2 b).1 = ∅ ∨ (T.2 b).1 = univ
  · simp [branchLength, hz]
  · have hne := Finset.nonempty_iff_ne_empty.mpr (not_or.mp hz).1
    obtain ⟨i,hi⟩ := hne
    obtain ⟨j,_,hj⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
      ⟨subset_univ _,(not_or.mp hz).2⟩)
    exact ite_eq_left ⟨(i,j),mem_univ _,fun h => hj (h.mp hi)⟩

theorem treePIMMutationKernel_integral_centered_product_eq_treeLength {N K : ℕ}
    (π : PMF (Fin K)) (θ : ℝ≥0) (T : Tree N) (φ : Fin N → Fin K → ℝ)
    (hφ : ∀ S : Finset (Fin N), (∫ a, ∏ i ∈ S, φ i a ∂π.toMeasure) =
      if S = ∅ ∨ S = univ then 1 else 0)
    (hn : TreeNormalized T) (hp : TreeNonnegative T) (hc : TreeChronology T) :
    (∫ w, ∏ i, φ i (w i) ∂treePIMMutationKernel π θ T) =
      Real.exp (-((θ : ℝ) / 2) * treeLength T) :=
  treePIMMutationKernel_integral_centered_product_eq_treeLength_of_laminar π θ T φ hφ
    (positiveCarrier_laminar T hn hp hc)

theorem treePIMMutationKernel_eq_of_sharedDrawLaw_eq {N K : ℕ} (π : PMF (Fin K))
    (θ : ℝ≥0) (T U : Tree N) (h : treePIMSharedDrawLaw θ T = treePIMSharedDrawLaw θ U) :
    treePIMMutationKernel π θ T = treePIMMutationKernel π θ U := by
  classical
  have hl (V : Tree N) :
      treePIMMutationKernel π θ V =
        ∑ e : Fin N × Fin N → Bool, treePIMSharedDrawLaw θ V {e} • drawColorLaw π e := by
    let C := fun b : Fin V.1 => positiveCarrier (V.2 b)
    let μ := maskLaw θ (fun b => branchLength (V.2 b))
    let f := fun z => labelTable (treePIMLastReset C z)
    change (∑ z, μ {z} • typedGivenMask π C z) =
      ∑ e : Fin N × Fin N → Bool, (μ.map f) {e} • drawColorLaw π e
    simp_rw [typedGivenMask_eq_drawColorLaw]
    change (∑ z, μ {z} • drawColorLaw π (f z)) = _
    rw [← sum_fiberwise univ f (fun z => μ {z} • drawColorLaw π (f z))]
    apply sum_congr rfl
    intro e _
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    have he : f ⁻¹' {e} = ↑(univ.filter (fun z => f z = e)) := by
      ext z
      simp
    rw [he, ← sum_measure_singleton, sum_smul]
    apply sum_congr rfl
    intro z hz
    rw [(mem_filter.mp hz).2]
  rw [hl T, hl U, h]

theorem treePIMMutationKernel_pair_separating_length_of_laminar {N K : ℕ} (π : PMF (Fin K))
    (θ : ℝ≥0) (T : Tree N) (hC : ∀ b c : Fin T.1,
      (positiveCarrier (T.2 b) ∩ positiveCarrier (T.2 c)).Nonempty →
      positiveCarrier (T.2 b) ⊆ positiveCarrier (T.2 c) ∨
        positiveCarrier (T.2 c) ⊆ positiveCarrier (T.2 b)) (i j : Fin N) (a b : Fin K) :
    treePIMMutationKernel π θ T {w | w i = a ∧ w j = b} =
      let v := ENNReal.ofReal (Real.exp (-((θ : ℝ) / 2) *
        ∑ k ∈ (univ : Finset (Fin T.1)).filter
          (fun k => 0 < branchLength (T.2 k) ∧ ¬ (i ∈ (T.2 k).1 ↔ j ∈ (T.2 k).1)),
          branchLength (T.2 k)))
      v * (if a = b then π a else 0) + (1 - v) * (π a * π b) := by
  classical
  unfold treePIMMutationKernel
  change cladePIMLaw π θ (fun k => positiveCarrier (T.2 k))
    (fun k => branchLength (T.2 k)) _ = _
  rw [cladePIMLaw_pair π θ _ _ hC]
  have he : separatingBranches (fun k => positiveCarrier (T.2 k)) i j =
      (univ : Finset (Fin T.1)).filter
        (fun k => 0 < branchLength (T.2 k) ∧ ¬ (i ∈ (T.2 k).1 ↔ j ∈ (T.2 k).1)) := by
    ext k
    simp only [separatingBranches, mem_filter, mem_univ, true_and]
    by_cases h : 0 < branchLength (T.2 k) <;> simp [positiveCarrier, h]
  rw [he]
  simp_rw [max_eq_right (branchLength_nonneg (T.2 _))]

theorem treePIMMutationKernel_pair_separating_length {N K : ℕ} (π : PMF (Fin K))
    (θ : ℝ≥0) (T : Tree N) (hn : TreeNormalized T) (hpos : TreeNonnegative T)
    (hc : TreeChronology T) (i j : Fin N) (a b : Fin K) :
    treePIMMutationKernel π θ T {w | w i = a ∧ w j = b} =
      let v := ENNReal.ofReal (Real.exp (-((θ : ℝ) / 2) *
        ∑ k ∈ (univ : Finset (Fin T.1)).filter
          (fun k => 0 < branchLength (T.2 k) ∧ ¬ (i ∈ (T.2 k).1 ↔ j ∈ (T.2 k).1)),
          branchLength (T.2 k)))
      v * (if a = b then π a else 0) + (1 - v) * (π a * π b) :=
  treePIMMutationKernel_pair_separating_length_of_laminar π θ T
    (positiveCarrier_laminar T hn hpos hc) i j a b

private theorem active_branch_unique_for_leaf {N : ℕ} (T : Tree N)
    (hc : TreeChronology T) (hu : TreeActiveUnique T) {q : ℝ} (hq : 0 ≤ q)
    {b c : Fin T.1} (hb : BranchActive (T.2 b) q) (hcc : BranchActive (T.2 c) q)
    {i : Fin N} (hbi : i ∈ (T.2 b).1) (hci : i ∈ (T.2 c).1) : b = c := by
  have hclade : (T.2 b).1 = (T.2 c).1 := by
    by_contra h
    have hd := (hc.1 q hq).2.2 (T.2 b).1 (branch_active_time_clade T q b hb)
      (T.2 c).1 (branch_active_time_clade T q c hcc) h
    exact (Finset.disjoint_left.mp hd hbi hci)
  exact hu q hq b (by simpa [activeBranches, BranchActive] using hb)
    c (by simpa [activeBranches, BranchActive] using hcc) hclade

private theorem treePairMRCA_symm {N : ℕ} (T : Tree N) (i j : Fin N) :
    treePairMRCA T i j = treePairMRCA T j i := by
  unfold treePairMRCA
  by_cases h : i = j
  · subst j
    rfl
  · simp [h, Ne.symm h, and_left_comm]

private theorem separating_one_leaf_length {N : ℕ} (T : Tree N) (hn : TreeNormalized T)
    (hpos : TreeNonnegative T) (hc : TreeChronology T) (hu : TreeActiveUnique T)
    (i j : Fin N) :
    ∑ b ∈ (univ : Finset (Fin T.1)).filter
      (fun b => 0 < branchLength (T.2 b) ∧ i ∈ (T.2 b).1 ∧ j ∉ (T.2 b).1),
      branchLength (T.2 b) = (treePairMRCA T i j).toReal := by
  classical
  let S : Finset (Fin T.1) := univ.filter
    (fun b => 0 < branchLength (T.2 b) ∧ i ∈ (T.2 b).1 ∧ j ∉ (T.2 b).1)
  let edgeInterval : Fin T.1 → Set ℝ := fun b => Set.Ico (T.2 b).2.1 (T.2 b).2.2
  let t := (treePairMRCA T i j).toReal
  have ht : ENNReal.ofReal t = treePairMRCA T i j :=
    ENNReal.ofReal_toReal (treePairMRCA_ne_top T i j)
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have hs (b : Fin T.1) : b ∈ S ↔
      0 < branchLength (T.2 b) ∧ i ∈ (T.2 b).1 ∧ j ∉ (T.2 b).1 := by simp [S]
  have hI (b : Fin T.1) (hb : b ∈ S) (q : ℝ) (hq : q ∈ edgeInterval b) :
      BranchActive (T.2 b) q := ⟨(hs b).mp hb |>.1, hq.1,hq.2⟩
  have hroot : t ≤ rootHeight T := by
    have hle : treePairMRCA T i j ≤ ENNReal.ofReal (rootHeight T) := by
      by_cases hij : i = j
      · simp [treePairMRCA, hij]
      · simpa only [treePairMRCA, ite_eq_right hij] using
          (inf_le_left : _ ⊓ _ ≤ ENNReal.ofReal (rootHeight T))
    rw [← ht] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (root_height_nonneg T)).mp hle
  have hU : (⋃ b ∈ S, edgeInterval b) = Set.Ico 0 t := by
    ext q
    simp only [Set.mem_iUnion, Set.mem_Ico]
    constructor
    · rintro ⟨b,hb,hq⟩
      have hb' := (hs b).mp hb
      have ha := hI b hb q hq
      have hq0 := (hpos b).trans hq.1
      refine ⟨hq0, lt_of_not_ge fun hqt => ?_⟩
      have hle : treePairMRCA T i j ≤ ENNReal.ofReal q :=
        ht ▸ ENNReal.ofReal_le_ofReal hqt
      obtain ⟨c,hcM,hci,hcj⟩ := (treePairMRCA_le_iff_timeClades T hn hpos hc q hq0 i j).mp hle
      have he : (T.2 b).1 = c := by
        by_contra hne
        have hd := (hc.1 q hq0).2.2 (T.2 b).1 (branch_active_time_clade T q b ha) c hcM hne
        exact (Finset.disjoint_left.mp hd hb'.2.1 hci)
      exact hb'.2.2 (he ▸ hcj)
    · rintro ⟨hq0,hqt⟩
      have hr : q < rootHeight T := hqt.trans_le hroot
      obtain ⟨c,hcM,hci⟩ := (hc.1 q hq0).2.1 i
      have hcj : j ∉ c := by
        intro hj
        have hle := (treePairMRCA_le_iff_timeClades T hn hpos hc q hq0 i j).mpr ⟨c,hcM,hci,hj⟩
        rw [← ht] at hle
        exact (not_le_of_gt hqt) ((ENNReal.ofReal_le_ofReal_iff hq0).mp hle)
      simp only [timeClades, ite_eq_right (not_le.mpr hr), mem_image] at hcM
      obtain ⟨b,hba,rfl⟩ := hcM
      have hb : BranchActive (T.2 b) q := by
        simpa [activeBranches, BranchActive] using hba
      exact ⟨b,(hs b).mpr ⟨hb.1,hci,hcj⟩,hb.2.1,hb.2.2⟩
  have hd : Set.PairwiseDisjoint (↑S) edgeInterval := by
    intro b hb c hcm hne
    apply Set.disjoint_left.2
    intro q hqb hqc
    exact hne (active_branch_unique_for_leaf T hc hu ((hpos b).trans hqb.1)
      (hI b hb q hqb) (hI c hcm q hqc) ((hs b).mp hb).2.1 ((hs c).mp hcm).2.1)
  have hmass := measure_biUnion_finset (μ := volume) hd (fun b _ => measurableSet_Ico)
  rw [hU, Real.volume_Ico, sub_zero] at hmass
  have hvol (b : Fin T.1) : volume (edgeInterval b) = ENNReal.ofReal (branchLength (T.2 b)) := by
    change volume (Set.Ico (T.2 b).2.1 (T.2 b).2.2) = _
    rw [Real.volume_Ico, branchLength, max_eq_right (sub_nonneg.mpr (hn b).1)]
    split_ifs with hb
    · rw [(hn b).2 hb, sub_self]
    · rfl
  simp_rw [hvol, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => branchLength_nonneg _)] at hmass
  have hnS : 0 ≤ ∑ b ∈ S, branchLength (T.2 b) := sum_nonneg fun _ _ => branchLength_nonneg _
  exact (ENNReal.ofReal_eq_ofReal_iff ht0 hnS).1 hmass |>.symm

theorem tree_separating_length_pair {N : ℕ} (T : Tree N) (hn : TreeNormalized T)
    (hpos : TreeNonnegative T) (hc : TreeChronology T) (hu : TreeActiveUnique T) (i j : Fin N) :
    ∑ b ∈ (univ : Finset (Fin T.1)).filter
      (fun b => 0 < branchLength (T.2 b) ∧ ¬ (i ∈ (T.2 b).1 ↔ j ∈ (T.2 b).1)),
      branchLength (T.2 b) = 2 * (treePairMRCA T i j).toReal := by
  classical
  let S (i j : Fin N) := (univ : Finset (Fin T.1)).filter
    (fun b => 0 < branchLength (T.2 b) ∧ i ∈ (T.2 b).1 ∧ j ∉ (T.2 b).1)
  have he : (univ : Finset (Fin T.1)).filter
      (fun b => 0 < branchLength (T.2 b) ∧ ¬ (i ∈ (T.2 b).1 ↔ j ∈ (T.2 b).1)) =
        S i j ∪ S j i := by
    ext b
    by_cases hi : i ∈ (T.2 b).1 <;> by_cases hj : j ∈ (T.2 b).1 <;> simp [S, hi,hj]
  have hd : Disjoint (S i j) (S j i) := by
    refine Finset.disjoint_left.2 fun b hb hc => ?_
    have hb' : i ∈ (T.2 b).1 := (mem_filter.1 hb).2.2.1
    exact (mem_filter.1 hc).2.2.2 hb'
  rw [he, sum_union hd]
  rw [separating_one_leaf_length T hn hpos hc hu i j,
    separating_one_leaf_length T hn hpos hc hu j i, treePairMRCA_symm T j i, two_mul]

theorem treePIMMutationKernel_pair {N K : ℕ} (π : PMF (Fin K))
    (θ : ℝ≥0) (T : Tree N) (hn : TreeNormalized T) (hpos : TreeNonnegative T)
    (hc : TreeChronology T) (hu : TreeActiveUnique T) (i j : Fin N) (a b : Fin K) :
    treePIMMutationKernel π θ T {w | w i = a ∧ w j = b} =
      let v := ENNReal.ofReal (Real.exp (-((θ : ℝ) * (treePairMRCA T i j).toReal)))
      v * (if a = b then π a else 0) + (1 - v) * (π a * π b) := by
  rw [treePIMMutationKernel_pair_separating_length π θ T hn hpos hc,
    tree_separating_length_pair T hn hpos hc hu i j]
  rw [show -((θ : ℝ) / 2) * (2 * (treePairMRCA T i j).toReal) =
    -((θ : ℝ) * (treePairMRCA T i j).toReal) by ring]

theorem timeClade_eq_mrcaBall {N : ℕ} (T : Tree N) (hn : TreeNormalized T)
    (hpos : TreeNonnegative T) (hc : TreeChronology T) {q : ℝ} (hq : 0 ≤ q)
    {c : Finset (Fin N)} (hcm : c ∈ timeClades T q) {i : Fin N} (hi : i ∈ c) :
    c = univ.filter (fun j => treePairMRCA T i j ≤ ENNReal.ofReal q) := by
  classical
  ext j
  simp only [mem_filter, mem_univ, true_and]
  rw [treePairMRCA_le_iff_timeClades T hn hpos hc q hq i j]
  constructor
  · exact fun hj => ⟨c,hcm,hi,hj⟩
  · rintro ⟨d,hd,hi',hj⟩
    by_cases he : c = d
    · exact he ▸ hj
    · exact False.elim ((Finset.disjoint_left.mp ((hc.1 q hq).2.2 c hcm d hd he)) hi hi')

theorem timeClades_eq_of_treePairMRCA_eq {N : ℕ} (T U : Tree N)
    (hnT : TreeNormalized T) (hpT : TreeNonnegative T) (hcT : TreeChronology T)
    (hnU : TreeNormalized U) (hpU : TreeNonnegative U) (hcU : TreeChronology U)
    (he : ∀ i j, treePairMRCA T i j = treePairMRCA U i j) (q : ℝ) (hq : 0 ≤ q) :
    timeClades T q = timeClades U q := by
  have hin {A B : Tree N} (hnA : TreeNormalized A) (hpA : TreeNonnegative A)
      (hcA : TreeChronology A) (hnB : TreeNormalized B) (hpB : TreeNonnegative B)
      (hcB : TreeChronology B) (hm : ∀ i j, treePairMRCA A i j = treePairMRCA B i j) :
      timeClades A q ⊆ timeClades B q := by
    intro c hcm
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr ((hcA.1 q hq).1 c hcm)
    obtain ⟨d,hd,hdi⟩ := (hcB.1 q hq).2.1 i
    have hcd : c = d := by
      rw [timeClade_eq_mrcaBall A hnA hpA hcA hq hcm hi,
        timeClade_eq_mrcaBall B hnB hpB hcB hq hd hdi]
      simp_rw [hm]
    rwa [hcd]
  exact subset_antisymm (hin hnT hpT hcT hnU hpU hcU he)
    (hin hnU hpU hcU hnT hpT hcT fun i j => (he i j).symm)

theorem kingmanTreeLaw_ae_pim_pair {N K : ℕ} (π : PMF (Fin K))
    (θ : ℝ≥0) (i j : Fin N) (a b : Fin K) :
    ∀ᵐ T ∂kingmanTreeLaw N,
      treePIMMutationKernel π θ T {w | w i = a ∧ w j = b} =
        let v := ENNReal.ofReal (Real.exp (-((θ : ℝ) * (treePairMRCA T i j).toReal)))
        v * (if a = b then π a else 0) + (1 - v) * (π a * π b) := by
  have hN : 0 < N := Nat.zero_lt_of_lt i.isLt
  filter_upwards [kingmanTreeLaw_normalized N, kingmanTreeLaw_nonnegative N,
    kingmanTreeLaw_chronology N hN, kingmanTreeLaw_active_unique N hN] with T hn hp hc hu
  exact treePIMMutationKernel_pair π θ T hn hp hc hu i j a b

theorem treePIMMutationKernel_rename_singleton {N K : ℕ} (π : PMF (Fin K))
    (θ : ℝ≥0) (T : Tree N) (e : Fin K ≃ Fin K) (he : ∀ a, π (e a) = π a)
    (w : Fin N → Fin K) :
    treePIMMutationKernel π θ T {e ∘ w} = treePIMMutationKernel π θ T {w} := by
  classical
  let C := fun i : Fin T.1 => positiveCarrier (T.2 i)
  let L := fun i : Fin T.1 => branchLength (T.2 i)
  change cladePIMLaw π θ C L {e ∘ w} = cladePIMLaw π θ C L {w}
  simp only [cladePIMLaw, Measure.finsetSum_apply, Measure.smul_apply]
  apply sum_congr rfl
  intro z _
  congr 1
  let f := treePIMLastReset C z
  change ((Measure.pi fun _ : Option (Fin T.1) => π.toMeasure).map (fun x i => x (f i))) {e ∘ w} =
    ((Measure.pi fun _ : Option (Fin T.1) => π.toMeasure).map (fun x i => x (f i))) {w}
  rw [iidLabelColors_atom, iidLabelColors_atom]
  have hv : (∀ i j, f i = f j → (e ∘ w) i = (e ∘ w) j) ↔
      (∀ i j, f i = f j → w i = w j) := by simp [Function.comp_apply, e.injective.eq_iff]
  by_cases h : ∀ i j, f i = f j → w i = w j
  · rw [ite_eq_left h, ite_eq_left (hv.mpr h)]
    simp [Function.comp_apply, he]
  · rw [ite_eq_right h, ite_eq_right (fun hh => h (hv.mp hh))]

end Rhone.Coalescent.SmcPrime
