/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.TwoTypeAncestry.CaptureObstructions
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic

/-! # Independent parent-choice tables for a fixed two-type count excursion -/

@[expose] public section

namespace Rhone.MarkovChain.TwoTypeCapture

open Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable def uniformParent (k : ℕ) (hk : 0 < k) : Measure (Fin k) :=
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  (PMF.uniformOfFintype (Fin k)).toMeasure

instance (k : ℕ) (hk : 0 < k) : IsProbabilityMeasure (uniformParent k hk) := by
  unfold uniformParent
  infer_instance

theorem uniformParent_singleton (k : ℕ) (hk : 0 < k) (a : Fin k) :
    uniformParent k hk {a} = (k : ℝ≥0∞)⁻¹ := by
  unfold uniformParent
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [PMF.uniformOfFintype_apply]

abbrev Draw (lowCount highCount : ℕ) := Bool × (Fin lowCount × Fin highCount)

noncomputable def drawLaw {l h : ℕ} (hl : 0 < l) (hh : 0 < h) (θ : unitInterval) :
    Measure (Draw l h) :=
  (bernoulliMeasure true false θ).prod ((uniformParent l hl).prod (uniformParent h hh))

instance {l h : ℕ} (hl : 0 < l) (hh : 0 < h) (θ : unitInterval) :
    IsProbabilityMeasure (drawLaw hl hh θ) := by
  unfold drawLaw
  infer_instance

def parentOfDraw {l h : ℕ} (d : Draw l h) : Parent :=
  if d.1 then Sum.inr d.2.2.val else Sum.inl d.2.1.val

theorem high_parentOfDraw {l h : ℕ} (d : Draw l h) : high (parentOfDraw d) = d.1 := by
  rcases d with ⟨q, a, b⟩
  cases q <;> rfl

theorem parentOfDraw_eq_low {l h : ℕ} (d : Draw l h) (hd : high (parentOfDraw d) = false) :
    parentOfDraw d = Sum.inl d.2.1.val := by
  rw [high_parentOfDraw] at hd
  simp [parentOfDraw, hd]

theorem parentOfDraw_eq_founder {l h : ℕ} (d : Draw l h) (hh : h = 1)
    (hd : high (parentOfDraw d) = true) : parentOfDraw d = Sum.inr 0 := by
  rw [high_parentOfDraw] at hd
  have hidx := d.2.2.isLt
  have he : d.2.2.val = 0 := by omega
  simp [parentOfDraw, hd, he]

theorem drawLaw_real_parent_low {l h : ℕ} (hl : 0 < l) (hh : 0 < h)
    (p : unitInterval) (i : Fin l) :
    (drawLaw hl hh p).real {d | parentOfDraw d = Sum.inl i.val} =
      (1 - (p : ℝ)) / (l : ℝ) := by
  have he : {d : Draw l h | parentOfDraw d = Sum.inl i.val} =
      ({false} : Set Bool) ×ˢ (({i} : Set (Fin l)) ×ˢ Set.univ) := by
    ext ⟨q, a, c⟩
    cases q <;> simp [parentOfDraw, Fin.ext_iff]
  rw [he, drawLaw, measureReal_prod_prod, measureReal_prod_prod]
  have hf : (bernoulliMeasure true false p).real {false} = 1 - (p : ℝ) := by simp
  rw [hf, probReal_univ, mul_one, measureReal_def, uniformParent_singleton,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]

theorem drawLaw_real_parent_high {l h : ℕ} (hl : 0 < l) (hh : 0 < h)
    (p : unitInterval) (i : Fin h) :
    (drawLaw hl hh p).real {d | parentOfDraw d = Sum.inr i.val} = (p : ℝ) / (h : ℝ) := by
  have he : {d : Draw l h | parentOfDraw d = Sum.inr i.val} =
      ({true} : Set Bool) ×ˢ (Set.univ ×ˢ ({i} : Set (Fin h))) := by
    ext ⟨q, a, c⟩
    cases q <;> simp [parentOfDraw, Fin.ext_iff]
  rw [he, drawLaw, measureReal_prod_prod, measureReal_prod_prod]
  have ht : (bernoulliMeasure true false p).real {true} = (p : ℝ) := by simp
  rw [ht, probReal_univ, one_mul, measureReal_def, uniformParent_singleton,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]

section Product

variable {I : Type*} [Fintype I] {X : I → Type*}
  [∀ i, MeasurableSpace (X i)] (κ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (κ i)]

private theorem map_pi_eval (i : I) : (Measure.pi κ).map (fun x => x i) = κ i := by
  classical
  rw [show (fun x : ∀ i, X i => x i) = Function.eval i from rfl, Measure.pi_map_eval]
  simp

private theorem map_pi_eval_comp {Y : Type*} [MeasurableSpace Y]
    (i : I) (f : X i → Y) (hf : Measurable f) :
    (Measure.pi κ).map (fun x => f (x i)) = (κ i).map f := by
  rw [← map_pi_eval κ i, Measure.map_map hf (measurable_pi_apply i)]
  rfl

end Product

section IndependentColumns

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (κ : Measure X)
  [IsProbabilityMeasure κ] (f : X → Y) {b : ℕ}

private theorem map_iid_pair (hf : Measurable f) {i j : Fin b} (hij : i ≠ j) :
    (Measure.pi (fun _ : Fin b => κ)).map (fun x => (f (x i), f (x j))) =
      (κ.map f).prod (κ.map f) := by
  have hind : iIndepFun (fun (i : Fin b) (x : Fin b → X) => f (x i))
      (Measure.pi (fun _ : Fin b => κ)) :=
    iIndepFun_pi (X := fun _ : Fin b => f) (fun _ => hf.aemeasurable)
  have hi : Measurable (fun x : Fin b → X => f (x i)) := hf.comp (measurable_pi_apply i)
  have hj : Measurable (fun x : Fin b → X => f (x j)) := hf.comp (measurable_pi_apply j)
  calc
    _ = ((Measure.pi (fun _ : Fin b => κ)).map (fun x => f (x i))).prod
        ((Measure.pi (fun _ : Fin b => κ)).map (fun x => f (x j))) :=
      (hind.indepFun hij).map_prod_eq_prod_map_map hi.aemeasurable hj.aemeasurable
    _ = _ := congrArg₂ Measure.prod (map_pi_eval_comp (fun _ : Fin b => κ) i f hf)
      (map_pi_eval_comp (fun _ : Fin b => κ) j f hf)

private theorem uniformParent_pair_collision (k : ℕ) (hk : 0 < k) :
    ((uniformParent k hk).prod (uniformParent k hk)).real
      {x : Fin k × Fin k | x.1 = x.2} = (k : ℝ)⁻¹ := by
  have hD : MeasurableSet {x : Fin k × Fin k | x.1 = x.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [measureReal_def, Measure.prod_apply hD]
  have hP (a : Fin k) : Prod.mk a ⁻¹' {x : Fin k × Fin k | x.1 = x.2} = {a} := by
    ext t
    simp [eq_comm]
  simp_rw [hP, uniformParent_singleton]
  rw [lintegral_const, measure_univ, mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private theorem iid_uniform_collision {k : ℕ} (hk : 0 < k)
    (f : X → Fin k) (hf : Measurable f) (hmap : κ.map f = uniformParent k hk)
    {i j : Fin b} (hij : i ≠ j) :
    (Measure.pi (fun _ : Fin b => κ)).real {x | f (x i) = f (x j)} = (k : ℝ)⁻¹ := by
  let g (x : Fin b → X) := (f (x i), f (x j))
  have hg : Measurable g :=
    (hf.comp (measurable_pi_apply i)).prodMk (hf.comp (measurable_pi_apply j))
  let D : Set (Fin k × Fin k) := {x | x.1 = x.2}
  have hD : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
  change (Measure.pi (fun _ : Fin b => κ)).real (g ⁻¹' D) = _
  rw [← map_measureReal_apply hg hD, map_iid_pair κ f hf hij, hmap]
  exact uniformParent_pair_collision k hk

end IndependentColumns

section ProductCoordinates

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] in
private theorem map_prod_fst_comp (f : X → Z) (hf : Measurable f) :
    (μ.prod ν).map (fun x => f x.1) = μ.map f := by
  calc
    _ = ((μ.prod ν).map Prod.fst).map f := (Measure.map_map hf measurable_fst).symm
    _ = _ := by rw [(measurePreserving_fst (μ := μ) (ν := ν)).map_eq]

private theorem map_prod_snd_comp (f : Y → Z) (hf : Measurable f) :
    (μ.prod ν).map (fun x => f x.2) = ν.map f := by
  calc
    _ = ((μ.prod ν).map Prod.snd).map f := (Measure.map_map hf measurable_snd).symm
    _ = _ := by rw [(measurePreserving_snd (μ := μ) (ν := ν)).map_eq]

end ProductCoordinates

abbrev ExcursionColumn {n : ℕ} (l h : Fin (n + 1) → ℕ) (N : ℕ) :=
  ((t : Fin (n + 1)) → Draw (l t) (h t) × Draw (l t) (h t)) × Fin N

section Excursion

variable {n b N : ℕ} {l h : Fin (n + 1) → ℕ} (hN : 0 < N)
  (hl : ∀ t, 0 < l t) (hh : ∀ t, 0 < h t) (pL pH : Fin (n + 1) → unitInterval)

noncomputable def rowLaw (t : Fin (n + 1)) :
    Measure (Draw (l t) (h t) × Draw (l t) (h t)) :=
  (drawLaw (hl t) (hh t) (pL t)).prod (drawLaw (hl t) (hh t) (pH t))

instance (t : Fin (n + 1)) : IsProbabilityMeasure (rowLaw hl hh pL pH t) := by
  unfold rowLaw
  infer_instance

noncomputable def columnLaw : Measure (ExcursionColumn l h N) :=
  (Measure.pi (rowLaw hl hh pL pH)).prod (uniformParent N hN)

instance : IsProbabilityMeasure (columnLaw hN hl hh pL pH) := by
  unfold columnLaw
  infer_instance

noncomputable def choiceLaw : Measure (Fin b → ExcursionColumn l h N) :=
  Measure.pi (fun _ : Fin b => columnLaw hN hl hh pL pH)

instance : IsProbabilityMeasure (choiceLaw (b := b) hN hl hh pL pH) := by
  unfold choiceLaw
  infer_instance

def lowTable (ω : Fin b → ExcursionColumn l h N) (t : ℕ) (i : Fin b) : Parent :=
  if ht : t < n + 1 then parentOfDraw ((ω i).1 ⟨t, ht⟩).1 else Sum.inl 0

def highTable (ω : Fin b → ExcursionColumn l h N) (t : ℕ) (i : Fin b) : Parent :=
  if ht : t < n + 1 then parentOfDraw ((ω i).1 ⟨t, ht⟩).2 else Sum.inl 0

def quietTable (ω : Fin b → ExcursionColumn l h N) (i : Fin b) : ℕ := (ω i).2.val

private theorem map_column_lowIndex (t : Fin (n + 1)) :
    (columnLaw hN hl hh pL pH).map (fun c => ((c.1 t).1).2.1) = uniformParent (l t) (hl t) := by
  let K := rowLaw hl hh pL pH
  let f (r : Draw (l t) (h t) × Draw (l t) (h t)) := r.1.2.1
  let g (d : Draw (l t) (h t)) := d.2.1
  calc
    _ = (Measure.pi K).map (fun c => f (c t)) :=
      map_prod_fst_comp (Measure.pi K) (uniformParent N hN) (fun c => f (c t)) (by fun_prop)
    _ = (K t).map f := map_pi_eval_comp K t f (by fun_prop)
    _ = (drawLaw (hl t) (hh t) (pL t)).map g :=
      map_prod_fst_comp _ _ g (by fun_prop)
    _ = ((uniformParent (l t) (hl t)).prod (uniformParent (h t) (hh t))).map Prod.fst :=
      map_prod_snd_comp _ _ Prod.fst measurable_fst
    _ = _ := measurePreserving_fst.map_eq

private theorem map_column_highBit (t : Fin (n + 1)) :
    (columnLaw hN hl hh pL pH).map (fun c => ((c.1 t).2).1) =
      bernoulliMeasure true false (pH t) := by
  let K := rowLaw hl hh pL pH
  let f (r : Draw (l t) (h t) × Draw (l t) (h t)) := r.2.1
  calc
    _ = (Measure.pi K).map (fun c => f (c t)) :=
      map_prod_fst_comp (Measure.pi K) (uniformParent N hN) (fun c => f (c t)) (by fun_prop)
    _ = (K t).map f := map_pi_eval_comp K t f (by fun_prop)
    _ = (drawLaw (hl t) (hh t) (pH t)).map Prod.fst :=
      map_prod_snd_comp _ _ Prod.fst measurable_fst
    _ = _ := (measurePreserving_fst (μ := bernoulliMeasure true false (pH t))
      (ν := (uniformParent (l t) (hl t)).prod (uniformParent (h t) (hh t)))).map_eq

private theorem map_row_lowBit (t : Fin (n + 1)) :
    (rowLaw hl hh pL pH t).map (fun c => (c.1).1) =
      bernoulliMeasure true false (pL t) := by
  unfold rowLaw
  rw [map_prod_fst_comp _ _ _ measurable_fst]
  unfold drawLaw
  exact (measurePreserving_fst (μ := bernoulliMeasure true false (pL t))
    (ν := (uniformParent (l t) (hl t)).prod (uniformParent (h t) (hh t)))).map_eq

private theorem bernoulli_false_real (p : unitInterval) :
    (bernoulliMeasure true false p).real {false} = 1 - (p : ℝ) := by
  simp

private theorem choiceLaw_low_collision_le (t : Fin (n + 1)) {i j : Fin b} (hij : i ≠ j) :
    (choiceLaw hN hl hh pL pH).real
      {ω | high (lowTable ω t i) = false ∧ lowTable ω t i = lowTable ω t j} ≤ (l t : ℝ)⁻¹ := by
  let f (c : ExcursionColumn l h N) := ((c.1 t).1).2.1
  have hf : Measurable f := by fun_prop
  have hmass := iid_uniform_collision (columnLaw hN hl hh pL pH) (hl t) f hf
    (map_column_lowIndex hN hl hh pL pH t) hij
  rw [← hmass]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  change high (lowTable ω t i) = false ∧ lowTable ω t i = lowTable ω t j at hω
  simp only [lowTable, dite_eq_left t.isLt] at hω
  have hji : high (parentOfDraw ((ω j).1 t).1) = false :=
    (congrArg high hω.2).symm.trans hω.1
  have he := (parentOfDraw_eq_low _ hω.1).symm.trans (hω.2.trans (parentOfDraw_eq_low _ hji))
  exact Fin.ext (Sum.inl.inj he)

private theorem choiceLaw_high_loss (t : Fin (n + 1)) (i : Fin b) :
    (choiceLaw hN hl hh pL pH).real {ω | high (highTable ω t i) ≠ true} =
      1 - (pH t : ℝ) := by
  let f (c : ExcursionColumn l h N) := ((c.1 t).2).1
  have hf : Measurable f := by fun_prop
  have he : {ω : Fin b → ExcursionColumn l h N | high (highTable ω t i) ≠ true} =
      (fun ω => f (ω i)) ⁻¹' {false} := by
    ext ω
    simp only [Set.mem_ofPred_eq, highTable, dite_eq_left t.isLt, high_parentOfDraw,
      Bool.not_eq_true, Set.mem_preimage, Set.mem_singleton_iff, f]
  have hfi : Measurable (fun ω : Fin b → ExcursionColumn l h N => f (ω i)) :=
    hf.comp (measurable_pi_apply i)
  rw [he, ← map_measureReal_apply hfi (measurableSet_singleton false)]
  unfold choiceLaw
  rw [map_pi_eval_comp (fun _ : Fin b => columnLaw hN hl hh pL pH) i f hf]
  exact congrArg (fun μ : Measure Bool => μ.real {false})
    (map_column_highBit hN hl hh pL pH t) |>.trans (bernoulli_false_real _)

private theorem choiceLaw_quiet_collision {i j : Fin b} (hij : i ≠ j) :
    (choiceLaw hN hl hh pL pH).real {ω | quietTable ω i = quietTable ω j} = (N : ℝ)⁻¹ := by
  have hmap : (columnLaw hN hl hh pL pH).map Prod.snd = uniformParent N hN :=
    (measurePreserving_snd (μ := Measure.pi (rowLaw hl hh pL pH))
      (ν := uniformParent N hN)).map_eq
  have hmass := iid_uniform_collision (columnLaw hN hl hh pL pH) hN Prod.snd measurable_snd hmap hij
  have he : {ω : Fin b → ExcursionColumn l h N | quietTable ω i = quietTable ω j} =
      {ω | (ω i).2 = (ω j).2} := by
    ext ω
    exact Fin.ext_iff.symm
  rw [he]
  exact hmass

def noMark : Set (ExcursionColumn l h N) := {c | ∀ t, (c.1 t).1.1 = false}

theorem not_marked_iff_noMark (ω : Fin b → ExcursionColumn l h N) (i : Fin b) :
    ¬ Marked (lowTable ω) (n + 1) i ↔ ω i ∈ noMark := by
  constructor
  · intro hm t
    cases he : ((ω i).1 t).1.1
    · rfl
    · exfalso
      apply hm
      refine ⟨t.val, t.isLt, ?_⟩
      simpa only [lowTable, dite_eq_left t.isLt, high_parentOfDraw] using he
  · rintro hn ⟨t, ht, hm⟩
    have hbit := hn (⟨t, ht⟩ : Fin (n + 1))
    rw [lowTable, dite_eq_left ht, high_parentOfDraw, hbit] at hm
    contradiction

private theorem measurableSet_noMark : MeasurableSet (noMark (l := l) (h := h) (N := N)) := by
  have he : noMark (l := l) (h := h) (N := N) =
      ⋂ t, (fun c : ExcursionColumn l h N => (c.1 t).1.1) ⁻¹' {false} := by
    ext c
    simp [noMark]
  rw [he]
  exact MeasurableSet.iInter fun t => (measurableSet_singleton false).preimage (by fun_prop)

theorem columnLaw_noMark_real :
    (columnLaw hN hl hh pL pH).real (noMark (l := l) (h := h) (N := N)) =
      ∏ t, (1 - (pL t : ℝ)) := by
  let A (t : Fin (n + 1)) : Set (Draw (l t) (h t) × Draw (l t) (h t)) :=
    (fun d => d.1.1) ⁻¹' {false}
  have hA (t : Fin (n + 1)) : MeasurableSet (A t) :=
    (measurableSet_singleton false).preimage (by fun_prop)
  have hr (t : Fin (n + 1)) : (rowLaw hl hh pL pH t).real (A t) = 1 - (pL t : ℝ) := by
    change (rowLaw hl hh pL pH t).real ((fun d => d.1.1) ⁻¹' {false}) = _
    rw [← map_measureReal_apply (by fun_prop) (measurableSet_singleton false),
      map_row_lowBit hl hh pL pH t, bernoulli_false_real]
  have hpre : noMark (l := l) (h := h) (N := N) = Prod.fst ⁻¹' (Set.univ.pi A) := by
    ext c
    simp [noMark, A]
  rw [hpre, ← map_measureReal_apply measurable_fst
    (MeasurableSet.pi Set.countable_univ (fun t _ => hA t))]
  unfold columnLaw
  have hfst : ((Measure.pi (rowLaw hl hh pL pH)).prod (uniformParent N hN)).map Prod.fst =
      Measure.pi (rowLaw hl hh pL pH) := measurePreserving_fst.map_eq
  rw [hfst, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  exact prod_congr rfl fun t _ => hr t

theorem choiceLaw_markPattern_real (S : Finset (Fin b)) :
    (choiceLaw hN hl hh pL pH).real
      {ω | ∀ i, Marked (lowTable ω) (n + 1) i ↔ i ∈ S} =
      ∏ i : Fin b, if i ∈ S then 1 - ∏ t, (1 - (pL t : ℝ))
        else ∏ t, (1 - (pL t : ℝ)) := by
  classical
  let U := noMark (l := l) (h := h) (N := N)
  let A (i : Fin b) : Set (ExcursionColumn l h N) := if i ∈ S then Uᶜ else U
  have hU : MeasurableSet U := measurableSet_noMark
  have he : {ω : Fin b → ExcursionColumn l h N | ∀ i, Marked (lowTable ω) (n + 1) i ↔ i ∈ S} =
      Set.univ.pi A := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    apply forall_congr'
    intro i
    have hn : ¬ Marked (lowTable ω) (n + 1) i ↔ ω i ∈ U := not_marked_iff_noMark ω i
    by_cases hi : i ∈ S
    · simp only [A, hi, ite_true, iff_true, Set.mem_compl_iff, ← hn, not_not]
    · simpa only [A, hi, ite_false, iff_false] using hn
  rw [he, measureReal_def, choiceLaw, Measure.pi_pi, ENNReal.toReal_prod]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · rw [show A i = Uᶜ by simp [A, hi], ite_eq_left hi]
    change (columnLaw hN hl hh pL pH).real Uᶜ = _
    rw [probReal_compl_eq_one_sub hU, columnLaw_noMark_real]
  · rw [show A i = U by simp [A, hi], ite_eq_right hi]
    exact columnLaw_noMark_real hN hl hh pL pH

theorem choiceLaw_wrongMerger_le (hFounder : h (Fin.last n) = 1) :
    (choiceLaw (b := b) hN hl hh pL pH).real
        {ω | WrongMerger (lowTable ω) (highTable ω) (quietTable ω) n} ≤
      (∑ t : Fin (n + 1), (b : ℝ) ^ 2 * (l t : ℝ)⁻¹) +
        (∑ t : Fin (n + 1), if t.val = 0 then 0 else (b : ℝ) * (1 - (pH t : ℝ))) +
        (b : ℝ) ^ 2 * (N : ℝ)⁻¹ := by
  apply wrongMerger_prob_le
  · intro t
    positivity
  · positivity
  · intro ω i hi
    have he : lowTable ω n i = parentOfDraw ((ω i).1 (Fin.last n)).1 := by
      simp [lowTable, Fin.last]
    rw [he] at hi ⊢
    exact parentOfDraw_eq_founder _ hFounder hi
  · intro ω i hi
    have he : highTable ω n i = parentOfDraw ((ω i).1 (Fin.last n)).2 := by
      simp [highTable, Fin.last]
    rw [he] at hi ⊢
    exact parentOfDraw_eq_founder _ hFounder hi
  · intro t i j hij
    exact choiceLaw_low_collision_le hN hl hh pL pH t hij
  · intro t i _
    exact (choiceLaw_high_loss hN hl hh pL pH t i).le
  · intro i j hij
    exact (choiceLaw_quiet_collision hN hl hh pL pH hij).le

theorem iIndepFun_choiceLaw_ancestors (p : Fin b → Parent) (t : Fin (n + 1)) :
    iIndepFun (fun y : Set.range p => fun ω : Fin b → ExcursionColumn l h N =>
      let i := y.property.choose
      if high y.val then parentOfDraw ((ω i).1 t).2 else parentOfDraw ((ω i).1 t).1)
      (choiceLaw (b := b) hN hl hh pL pH) := by
  let r (y : Set.range p) := y.property.choose
  have hr : Injective r := by
    intro y z he
    apply Subtype.ext
    exact y.property.choose_spec.symm.trans ((congrArg p he).trans z.property.choose_spec)
  have hind : iIndepFun (fun i : Fin b => fun ω : Fin b → ExcursionColumn l h N => ω i)
      (choiceLaw (b := b) hN hl hh pL pH) := by
    exact iIndepFun_pi (X := fun _ : Fin b => id) (fun _ => measurable_id.aemeasurable)
  let f (y : Set.range p) (x : ExcursionColumn l h N) :=
    if high y.val then parentOfDraw (x.1 t).2 else parentOfDraw (x.1 t).1
  exact (hind.precomp hr).comp f (fun y => measurable_of_countable (f y))

theorem exact_marks_iff_marked_relation {M : Fin b → Prop} (S : Finset (Fin b))
    {a d : Fin b} (ha : a ∈ S) (hd : d ∈ S) (had : a ≠ d) :
    (∀ i j, (i = j ∨ (M i ∧ M j)) ↔ (i = j ∨ (i ∈ S ∧ j ∈ S))) ↔
      ∀ i, M i ↔ i ∈ S := by
  constructor
  · intro h i
    have hMa : M a := by
      rcases (h a d).2 (Or.inr ⟨ha, hd⟩) with he | hboth
      · exact False.elim (had he)
      · exact hboth.1
    by_cases hi : i = a
    · subst i
      exact ⟨fun _ => ha, fun _ => hMa⟩
    · simpa only [hi, false_or, hMa, ha, and_true] using h i a
  · intro h i j
    rw [h i, h j]

theorem choiceLaw_exactMerger_diff_le (hFounder : h (Fin.last n) = 1)
    (S : Finset (Fin b)) {a d : Fin b} (ha : a ∈ S) (hd : d ∈ S) (had : a ≠ d) :
    |(choiceLaw (b := b) hN hl hh pL pH).real
      {ω | ∀ i j, (finalAssignment (assignment (lowTable ω) (highTable ω) (n + 1))
          (quietTable ω) i = finalAssignment (assignment (lowTable ω) (highTable ω) (n + 1))
          (quietTable ω) j) ↔ i = j ∨ (i ∈ S ∧ j ∈ S)} -
      (∏ i : Fin b, if i ∈ S then 1 - ∏ t, (1 - (pL t : ℝ))
        else ∏ t, (1 - (pL t : ℝ)))| ≤
      (∑ t : Fin (n + 1), (b : ℝ) ^ 2 * (l t : ℝ)⁻¹) +
        (∑ t : Fin (n + 1), if t.val = 0 then 0 else (b : ℝ) * (1 - (pH t : ℝ))) +
        (b : ℝ) ^ 2 * (N : ℝ)⁻¹ := by
  let A : Set (Fin b → Fin b → Prop) := {R | ∀ i j, R i j ↔ i = j ∨ (i ∈ S ∧ j ∈ S)}
  have hdiff := jointMerger_event_diff_le (choiceLaw (b := b) hN hl hh pL pH)
    (n := n) lowTable highTable quietTable A
  have heq : {ω : Fin b → ExcursionColumn l h N |
      (fun i j => i = j ∨ (Marked (lowTable ω) (n + 1) i ∧ Marked (lowTable ω) (n + 1) j)) ∈ A} =
        {ω | ∀ i, Marked (lowTable ω) (n + 1) i ↔ i ∈ S} := by
    ext ω
    exact exact_marks_iff_marked_relation S ha hd had
  rw [heq, choiceLaw_markPattern_real] at hdiff
  exact hdiff.trans (choiceLaw_wrongMerger_le hN hl hh pL pH hFounder)

end Excursion

end Rhone.MarkovChain.TwoTypeCapture
