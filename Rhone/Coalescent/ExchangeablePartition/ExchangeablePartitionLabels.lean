/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ExchangeablePartition.PartitionStandardBorel
public import Rhone.Coalescent.ExchangeablePartition.PaintboxMeasure
public import Mathlib.Logic.Equiv.Fintype
public import Rhone.External.Exchangeability.Contractability

/-! # Independent real labels for exchangeable partition blocks -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory Set Function Filter
open ProbabilityTheory
open scoped ENNReal

open Classical in
noncomputable def blockRepresentative (R : EInf) (i : ℕ) : ℕ :=
  Nat.find (show ∃ j, R i j from ⟨i, R.refl i⟩)

theorem blockRepresentative_eq_iff (R : EInf) (i j : ℕ) :
    blockRepresentative R i = j ↔ R i j ∧ ∀ k < j, ¬ R i k := by
  classical
  exact Nat.find_eq_iff _

theorem measurable_blockRepresentative (i : ℕ) : Measurable (fun R => blockRepresentative R i) := by
  apply measurable_to_countable'
  intro j
  change MeasurableSet {R | blockRepresentative R i = j}
  simp_rw [blockRepresentative_eq_iff]
  change MeasurableSet ({R : EInf | R i j} ∩ {R | ∀ k < j, ¬ R i k})
  apply MeasurableSet.inter (measurable_rel i j)
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => measurable_not_rel i k

theorem blockRepresentative_rel (R : EInf) (i : ℕ) : R i (blockRepresentative R i) := by
  classical
  exact Nat.find_spec _

theorem blockRepresentative_eq_iff_rel (R : EInf) (i j : ℕ) :
    blockRepresentative R i = blockRepresentative R j ↔ R i j := by
  classical
  constructor
  · intro h
    exact R.trans (h ▸ blockRepresentative_rel R i) (R.symm (blockRepresentative_rel R j))
  · intro hij
    apply le_antisymm
    · exact Nat.find_min' _ (R.trans hij (blockRepresentative_rel R j))
    · exact Nat.find_min' _ (R.trans (R.symm hij) (blockRepresentative_rel R i))

noncomputable def labelledBlock (i : ℕ) (ω : EInf × (ℕ → ℝ)) : ℝ :=
  ω.2 (blockRepresentative ω.1 i)

theorem measurable_labelledBlock (i : ℕ) : Measurable (labelledBlock i) := by
  intro A hA
  have heq : labelledBlock i ⁻¹' A =
      ⋃ n : ℕ, {ω : EInf × (ℕ → ℝ) | blockRepresentative ω.1 i = n} ∩
        {ω | ω.2 n ∈ A} := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨blockRepresentative ω.1 i, rfl, h⟩
    · rintro ⟨n, hn, h⟩
      change ω.2 (blockRepresentative ω.1 i) ∈ A
      rw [hn]
      exact h
  rw [heq]
  apply MeasurableSet.iUnion
  intro n
  exact (measurableSet_eq_fun ((measurable_blockRepresentative i).comp measurable_fst)
    measurable_const).inter (((measurable_pi_apply n).comp measurable_snd) hA)

theorem labelledBlock_eq_iff (R : EInf) (u : ℕ → ℝ) (hu : Function.Injective u) (i j : ℕ) :
    labelledBlock i (R, u) = labelledBlock j (R, u) ↔ R i j :=
  (hu.eq_iff).trans (blockRepresentative_eq_iff_rel R i j)

open ProbabilityTheory Filter

theorem iid_atomless_colours_ne (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (i j : ℕ) (hij : i ≠ j) :
    ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ => μ), u i ≠ u j := by
  let η := Measure.infinitePi (fun _ : ℕ => μ)
  have hind : iIndepFun (fun n : ℕ => fun u : ℕ → ℝ => u n) η :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) => x) (fun _ => measurable_id)
  have hmap : η.map (fun u => (u i, u j)) = μ.prod μ := by
    rw [(hind.indepFun hij).map_prod_eq_prod_map_map
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable]
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hd : MeasurableSet {x : ℝ × ℝ | x.1 = x.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hzero : (μ.prod μ) {x : ℝ × ℝ | x.1 = x.2} = 0 := by
    rw [Measure.prod_apply hd]
    simp
  rw [ae_iff]
  change η {u | ¬ u i ≠ u j} = 0
  simp only [ne_eq, not_not]
  change η ((fun u => (u i, u j)) ⁻¹' {x : ℝ × ℝ | x.1 = x.2}) = 0
  have he := Measure.map_apply (μ := η) (f := fun u : ℕ → ℝ => (u i, u j))
    ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hd
  rw [hmap] at he
  exact he.symm.trans hzero

theorem iid_atomless_colours_injective (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ => μ), Function.Injective u := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  by_cases hij : i = j
  · exact ae_of_all _ (fun _ _ => hij)
  · filter_upwards [iid_atomless_colours_ne μ i j hij] with u hu
    intro heq
    exact False.elim (hu heq)

theorem labelledBlock_recovers_relation (P : Measure EInf) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ ω ∂P.prod (Measure.infinitePi (fun _ : ℕ => μ)),
      ∀ i j, labelledBlock i ω = labelledBlock j ω ↔ ω.1 i j := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (iid_atomless_colours_injective μ)]
    with ω hω
  exact fun i j => labelledBlock_eq_iff ω.1 ω.2 hω i j

@[instance_reducible]
def realEqualityPartition (x : ℕ → ℝ) : EInf := Setoid.ker x

theorem measurable_realEqualityPartition : Measurable realEqualityPartition := by
  classical
  apply measurable_comap_iff.mpr
  apply Measurable.of_eval
  intro p
  apply measurable_to_bool
  change MeasurableSet {x : ℕ → ℝ | encode (realEqualityPartition x) p = true}
  have heq : {x : ℕ → ℝ | encode (realEqualityPartition x) p = true} =
      {x | x p.1 = x p.2} := by
    ext x
    simp only [mem_ofPred_eq, encode, decide_eq_true_eq]
    rfl
  rw [heq]
  exact measurableSet_eq_fun (measurable_pi_apply p.1) (measurable_pi_apply p.2)

theorem labelledBlock_recovers_partition (P : Measure EInf) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ ω ∂P.prod (Measure.infinitePi (fun _ : ℕ => μ)),
      realEqualityPartition (fun i => labelledBlock i ω) = ω.1 := by
  filter_upwards [labelledBlock_recovers_relation P μ] with ω hω
  exact Setoid.ext (fun i j => hω i j)

theorem labelledBlock_recovers_law (P : Measure EInf) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ((P.prod (Measure.infinitePi (fun _ : ℕ => μ))).map (fun ω i => labelledBlock i ω)).map
      realEqualityPartition = P := by
  have hm : Measurable (fun ω i => labelledBlock i ω) := Measurable.of_eval measurable_labelledBlock
  rw [Measure.map_map measurable_realEqualityPartition hm]
  calc
    (P.prod (Measure.infinitePi (fun _ : ℕ => μ))).map
        (realEqualityPartition ∘ (fun ω i => labelledBlock i ω)) =
      (P.prod (Measure.infinitePi (fun _ : ℕ => μ))).map Prod.fst :=
        Measure.map_congr (labelledBlock_recovers_partition P μ)
    _ = P := by simp

theorem exists_perm_of_same_kernel {α β : Type*} [Finite α] (f g : α → β)
    (hfg : ∀ a b, f a = f b ↔ g a = g b) :
    ∃ σ : Equiv.Perm β, ∀ a, σ (f a) = g a := by
  classical
  have : Finite (range f) :=
    Finite.of_surjective (Set.rangeFactorization f) (Set.rangeFactorization_surjective (f := f))
  let r : range f → α := fun x => x.2.choose
  have hr (x : range f) : f (r x) = x.1 := x.2.choose_spec
  have hg : Function.Injective (fun x : range f => g (r x)) := by
    intro x y h
    apply Subtype.ext
    rw [← hr x, ← hr y]
    exact (hfg (r x) (r y)).mpr h
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun x : range f => x.1)
    (fun x => g (r x)) Subtype.coe_injective hg
  refine ⟨σ, ?_⟩
  intro a
  calc
    σ (f a) = g (r ⟨f a, mem_range_self a⟩) := hσ ⟨f a, mem_range_self a⟩
    _ = g a := (hfg _ _).mp (hr ⟨f a, mem_range_self a⟩)

theorem iid_finite_observations_same_kernel (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {n : ℕ} (f g : Fin n → ℕ) (hfg : ∀ a b, f a = f b ↔ g a = g b) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (fun u a => u (f a)) =
      (Measure.infinitePi (fun _ : ℕ => μ)).map (fun u a => u (g a)) := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_same_kernel f g hfg
  have hmap : (Measure.infinitePi (fun _ : ℕ => μ)).map
      (fun u : ℕ → ℝ => u ∘ σ) = Measure.infinitePi (fun _ : ℕ => μ) := by
    have heq : ⇑(MeasurableEquiv.piCongrLeft (fun _ : ℕ => ℝ) σ.symm) =
        (fun u : ℕ → ℝ => u ∘ σ) := by
      funext u i
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    simpa only [heq] using
      (Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => μ) σ.symm)
  have heq : (fun (u : ℕ → ℝ) a => u (g a)) =
      (fun (u : ℕ → ℝ) a => u (f a)) ∘ (fun u => u ∘ σ) := by
    funext u a
    dsimp
    rw [hσ]
  rw [heq]
  symm
  have hcomp := Measure.map_map (μ := Measure.infinitePi (fun _ : ℕ => μ))
    (g := fun (u : ℕ → ℝ) a => u (f a)) (f := fun u : ℕ → ℝ => u ∘ σ)
    (Measurable.of_eval (fun a => measurable_pi_apply (f a)))
    (Measurable.of_eval (fun i => measurable_pi_apply (σ i)))
  exact hcomp.symm.trans (congrArg (fun η : Measure (ℕ → ℝ) =>
    η.map (fun u a => u (f a))) hmap)

theorem labelledBlock_finite_law_same_pattern (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {n : ℕ} (R S : EInf) (e f : Fin n → ℕ)
    (h : ∀ a b, R (e a) (e b) ↔ S (f a) (f b)) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (fun u a => labelledBlock (e a) (R, u)) =
      (Measure.infinitePi (fun _ : ℕ => μ)).map (fun u a => labelledBlock (f a) (S, u)) := by
  change (Measure.infinitePi (fun _ : ℕ => μ)).map
      (fun u a => u (blockRepresentative R (e a))) =
    (Measure.infinitePi (fun _ : ℕ => μ)).map (fun u a => u (blockRepresentative S (f a)))
  apply iid_finite_observations_same_kernel
  intro a b
  exact (blockRepresentative_eq_iff_rel R (e a) (e b)).trans
    ((h a b).trans (blockRepresentative_eq_iff_rel S (f a) (f b)).symm)

theorem map_prod_eq_of_fiber_maps {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (P : Measure α) (μ : Measure β) [SFinite μ]
    (f g : α × β → γ) (hf : Measurable f) (hg : Measurable g)
    (h : ∀ a, μ.map (fun b => f (a, b)) = μ.map (fun b => g (a, b))) :
    (P.prod μ).map f = (P.prod μ).map g := by
  ext A hA
  rw [Measure.map_apply hf hA, Measure.map_apply hg hA,
    Measure.prod_apply (hf hA), Measure.prod_apply (hg hA)]
  apply lintegral_congr
  intro a
  have ha := congrArg (fun ν : Measure γ => ν A) (h a)
  rw [Measure.map_apply (f := fun b => f (a, b))
      (hf.comp measurable_prodMk_left) hA,
    Measure.map_apply (f := fun b => g (a, b)) (hg.comp measurable_prodMk_left) hA] at ha
  exact ha

theorem labelledBlock_finite_law_perm (P : Measure EInf) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (σ : Equiv.Perm ℕ)
    (hP : P.map (permAction σ) = P) {n : ℕ} (e : Fin n → ℕ) :
    (P.prod (Measure.infinitePi (fun _ : ℕ => μ))).map
      (fun ω a => labelledBlock (σ.symm (e a)) ω) =
    (P.prod (Measure.infinitePi (fun _ : ℕ => μ))).map
      (fun ω a => labelledBlock (e a) ω) := by
  let η := Measure.infinitePi (fun _ : ℕ => μ)
  let T : EInf × (ℕ → ℝ) → EInf × (ℕ → ℝ) := fun ω => (permAction σ ω.1, ω.2)
  have hT : Measurable T := ((measurable_permAction σ).comp measurable_fst).prodMk measurable_snd
  have hpres : (P.prod η).map T = P.prod η := by
    have ht := Measure.map_prod_map P η (measurable_permAction σ) measurable_id
    rw [hP, Measure.map_id] at ht
    change P.prod η = (P.prod η).map T at ht
    exact ht.symm
  have hleft : Measurable (fun ω a => labelledBlock (σ.symm (e a)) ω) :=
    Measurable.of_eval fun a => measurable_labelledBlock (σ.symm (e a))
  have hright : Measurable (fun ω a => labelledBlock (e a) (T ω)) :=
    Measurable.of_eval fun a => (measurable_labelledBlock (e a)).comp hT
  have hobs : Measurable (fun ω a => labelledBlock (e a) ω) :=
    Measurable.of_eval fun a => measurable_labelledBlock (e a)
  calc
    (P.prod η).map (fun ω a => labelledBlock (σ.symm (e a)) ω) =
        (P.prod η).map (fun ω a => labelledBlock (e a) (T ω)) := by
      apply map_prod_eq_of_fiber_maps P η _ _ hleft hright
      intro R
      exact labelledBlock_finite_law_same_pattern μ R (permAction σ R)
        (fun a => σ.symm (e a)) e (fun _ _ => Iff.rfl)
    _ = ((P.prod η).map T).map (fun ω a => labelledBlock (e a) ω) :=
      (Measure.map_map hobs hT).symm
    _ = (P.prod η).map (fun ω a => labelledBlock (e a) ω) := by rw [hpres]

theorem labelledBlock_exchangeable (P : Measure EInf) [IsProbabilityMeasure P]
    (hP : ∀ σ : Equiv.Perm ℕ, P.map (permAction σ) = P)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ n (σ : Equiv.Perm (Fin n)),
      (P.prod (Measure.infinitePi (fun _ : ℕ => μ))).map
        (fun ω => fun i : Fin n => labelledBlock (σ i).val ω) =
      (P.prod (Measure.infinitePi (fun _ : ℕ => μ))).map
        (fun ω => fun i : Fin n => labelledBlock i.val ω) := by
  intro n σ
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair (fun i : Fin n => i.val)
    (fun i => (σ i).val) Fin.val_injective (Fin.val_injective.comp σ.injective)
  have ht := labelledBlock_finite_law_perm P μ τ.symm (hP τ.symm) (fun i : Fin n => i.val)
  simpa only [Equiv.symm_symm, hτ] using ht

theorem labelledBlock_exchangeable_of_finite (P : Measure EInf) [IsProbabilityMeasure P]
    (hP : ∀ σ : Equiv.Perm ℕ, {i | σ i ≠ i}.Finite → P.map (permAction σ) = P)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ n (σ : Equiv.Perm (Fin n)),
      (P.prod (Measure.infinitePi (fun _ : ℕ => μ))).map
        (fun ω => fun i : Fin n => labelledBlock (σ i).val ω) =
      (P.prod (Measure.infinitePi (fun _ : ℕ => μ))).map
        (fun ω => fun i : Fin n => labelledBlock i.val ω) := by
  intro n σ
  let τ := Rhone.Coalescent.External.Exchangeability.extendFinPerm σ
  have hfinite : {i | τ.symm i ≠ i}.Finite := by
    apply (Set.finite_Iio n).subset
    intro i hi
    by_contra hnot
    apply hi
    change (if h : i < n then (σ.symm ⟨i, h⟩).val else i) = i
    have hnot' : ¬ i < n := hnot
    rw [dite_eq_right hnot']
  have hτ (i : Fin n) : τ i.val = (σ i).val := by
    change (if h : i.val < n then (σ ⟨i.val, h⟩).val else i.val) = (σ i).val
    simp only [i.isLt, dite_true]
  have hlaw := labelledBlock_finite_law_perm P μ τ.symm (hP τ.symm hfinite)
    (fun i : Fin n => i.val)
  simpa only [Equiv.symm_symm, hτ] using hlaw

end Rhone.Coalescent.ExchangeablePartition
