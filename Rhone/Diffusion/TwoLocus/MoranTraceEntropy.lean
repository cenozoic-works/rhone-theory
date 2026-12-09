/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.MoranAncestryMean
public import Rhone.Diffusion.TwoLocus.MoranGridLimit
public import Rhone.Probability.FiniteTraceEntropy
public import Rhone.MarkovChain.Trajectory
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Finite-grid entropy from shared ancestry and initial matching probabilities -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory ProbabilityTheory InformationTheory MarkovChain Set Finset Rhone.Probability
open scoped NNReal ENNReal

variable {N KA KB : ℕ}

local instance : MeasurableSpace (MoranAncestryTrace N KA KB) := ⊤

local instance : DiscreteMeasurableSpace (MoranAncestryTrace N KA KB) := ⟨fun _ => trivial⟩

def moranMatch (S : Finset (Fin N)) (x : MoranPopulation N KA KB) :
    Set (MoranPopulation N KA KB) := {v | ∀ j ∈ S, v j = x j}

theorem moranTrace_klDiv_map_le_of_match
    (ω : Measure (MoranAncestryTrace N KA KB)) [IsProbabilityMeasure ω]
    (ν : Measure (MoranPopulation N KA KB)) [IsProbabilityMeasure ν]
    (x : MoranPopulation N KA KB) {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hMatch : ∀ S : Finset (Fin N), ENNReal.ofReal (δ * ε ^ S.card) ≤ ν (moranMatch S x)) :
    klDiv (ω.map (fun a => a.output x))
        ((ω.prod ν).map (fun z => z.1.output z.2)) ≤
      ENNReal.ofReal (-Real.log δ - Real.log ε * ∫ a, (moranAncestrySize a : ℝ) ∂ω) := by
  classical
  let F (a : MoranAncestryTrace N KA KB) := a.output x
  let g (z : MoranAncestryTrace N KA KB × MoranPopulation N KA KB) := (z.1, z.1.output z.2)
  have hg : Measurable g := Measurable.of_discrete
  let Q := (ω.prod ν).map g
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2
    inferInstance
  let L (a : MoranAncestryTrace N KA KB) := -Real.log δ + (moranAncestrySize a : ℝ) * -Real.log ε
  have hlogδ : 0 ≤ -Real.log δ := neg_nonneg.mpr (Real.log_nonpos hδ.le hδ1)
  have hlogε : 0 ≤ -Real.log ε := neg_nonneg.mpr (Real.log_nonpos hε.le hε1)
  have hc (a : MoranAncestryTrace N KA KB) :
      ENNReal.ofReal (δ * ε ^ moranAncestrySize a) * ENNReal.ofReal (Real.exp (L a)) = 1 := by
    dsimp only [L]
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_neg, Real.exp_neg,
      Real.exp_log hδ, Real.exp_log hε, ← ENNReal.ofReal_mul (by positivity)]
    have he : δ * ε ^ moranAncestrySize a * (δ⁻¹ * (ε⁻¹) ^ moranAncestrySize a) = 1 := by
      rw [inv_pow]
      field_simp
    rw [he, ENNReal.ofReal_one]
  have hq (a : MoranAncestryTrace N KA KB) : ω {a} * ENNReal.ofReal (δ * ε ^ moranAncestrySize a) ≤
      Q {(a, F a)} := by
    let S := a.activeA ∪ a.activeB
    have hcard : S.card ≤ moranAncestrySize a := card_union_le _ _
    have hp : ε ^ moranAncestrySize a ≤ ε ^ S.card :=
      pow_le_pow_of_le_one hε.le hε1 hcard
    have hbase := (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hp hδ.le)).trans (hMatch S)
    refine (mul_le_mul_of_nonneg_left hbase bot_le).trans ?_
    rw [← Measure.prod_prod, Measure.map_apply hg (MeasurableSet.singleton _)]
    apply measure_mono
    rintro ⟨b, v⟩ ⟨hb, hv⟩
    change b = a at hb
    subst b
    have hab : a.output v = a.output x := a.isDetermined _ _
      (fun j hj => congrArg Prod.fst (hv j (mem_union_left _ hj)))
      (fun j hj => congrArg Prod.snd (hv j (mem_union_right _ hj)))
    simp [g, F, hab]
  have hAtom (a : MoranAncestryTrace N KA KB) :
      ω {a} ≤ ENNReal.ofReal (Real.exp (L a)) * Q {(a, F a)} := by
    calc
      _ = ENNReal.ofReal (Real.exp (L a)) * (ω {a} *
          ENNReal.ofReal (δ * ε ^ moranAncestrySize a)) := by
        calc
          _ = ω {a} * (ENNReal.ofReal (δ * ε ^ moranAncestrySize a) *
              ENNReal.ofReal (Real.exp (L a))) := by rw [hc, mul_one]
          _ = _ := by ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (hq a) bot_le
  have h := klDiv_graph_map_le_of_atom_bound ω Q F L (by intro a; unfold L; positivity) hAtom
  have hmap : Q.map Prod.snd = (ω.prod ν).map (fun z => z.1.output z.2) :=
    Measure.map_map measurable_snd hg
  have hi : (∫ a, L a ∂ω) =
      -Real.log δ - Real.log ε * ∫ a, (moranAncestrySize a : ℝ) ∂ω := by
    dsimp only [L]
    simp_rw [mul_comm (_ : ℝ) (-Real.log ε)]
    rw [integral_add (integrable_const _) Integrable.of_finite, integral_const,
      integral_const_mul]
    simp only [probReal_univ, one_smul]
    ring
  rwa [hmap, hi] at h

noncomputable def moranTraceTimeDistribution (T : FinChain (MoranAncestryTrace N KA KB)) (m : ℕ) :
    Measure (MoranAncestryTrace N KA KB) :=
  (T.pathLaw moranTraceInitial).map (fun w => w m)

instance (T : FinChain (MoranAncestryTrace N KA KB)) (m : ℕ) :
    IsProbabilityMeasure (moranTraceTimeDistribution T m) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply m).aemeasurable).2 inferInstance

theorem integral_moranTraceTimeDistribution (T : FinChain (MoranAncestryTrace N KA KB)) (m : ℕ)
    (f : MoranAncestryTrace N KA KB → ℝ) :
    (∫ a, f a ∂moranTraceTimeDistribution T m) = T.expectN m f moranTraceInitial := by
  unfold moranTraceTimeDistribution
  rw [integral_map (measurable_pi_apply m).aemeasurable
    (Measurable.of_discrete (f := f)).aestronglyMeasurable]
  exact T.integral_eval m f moranTraceInitial

theorem moranSelectedTraceTime_freq_klDiv_le_of_match
    {θA θB ρ σ : ℝ} (hN : 0 < N) (hA : 0 ≤ θA) (hB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    (hNθ : θA + θB + ρ + |σ| ≤ (N : ℝ))
    (hNlarge : 2 * (θA + θB + ρ + |σ|) ≤ (N : ℝ)) {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (i₀ : Fin KA) {t : ℝ} (ht : 0 < t)
    (ν : Measure (MoranPopulation N KA KB)) [IsProbabilityMeasure ν]
    (x : MoranPopulation N KA KB) {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hMatch : ∀ S : Finset (Fin N), ENNReal.ofReal (δ * ε ^ S.card) ≤ ν (moranMatch S x)) :
    let T := moranSelectedTraceChain hN σ hA hB hρ hNθ hπA0 hπB0 hπA hπB i₀
    let ω := moranTraceTimeDistribution T ⌈(N : ℝ)^2 * t⌉₊
    klDiv (ω.map (fun a => moranFreq N (a.output x)))
        ((ω.prod ν).map (fun z => moranFreq N (z.1.output z.2))) ≤
      ENNReal.ofReal (-Real.log δ - Real.log ε * (24 * |σ| + 2 + 8 / t)) := by
  intro T ω
  have h := moranTrace_klDiv_map_le_of_match ω ν x hδ hδ1 hε hε1 hMatch
  have hm := moranSelectedTraceChain_ancestry_mean_at_time_le σ hN hA hB hρ hNθ
    hπA0 hπB0 hπA hπB i₀ hNlarge ht moranTraceInitial
  have hi : (∫ a, (moranAncestrySize a : ℝ) ∂ω) ≤ 24 * |σ| + 2 + 8 / t := by
    rw [integral_moranTraceTimeDistribution]
    exact hm
  let P := ω.map (fun a => a.output x)
  let Q := (ω.prod ν).map (fun z => z.1.output z.2)
  have hf : Measurable (moranFreq N (KA := KA) (KB := KB)) := Measurable.of_discrete
  calc
    _ = klDiv (P.map (moranFreq N)) (Q.map (moranFreq N)) := by
      rw [Measure.map_map hf Measurable.of_discrete, Measure.map_map hf Measurable.of_discrete]
      rfl
    _ ≤ klDiv P Q := klDiv_map_le P Q hf
    _ ≤ _ := h.trans (ENNReal.ofReal_le_ofReal (by
      have hεlog : Real.log ε ≤ 0 := Real.log_nonpos hε.le hε1
      exact sub_le_sub_left (mul_le_mul_of_nonpos_left hi hεlog) _))

theorem moranSelectedGridTrace_frequency_eq
    {θA θB ρ : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (i₀ : Fin KA) (σ : ℝ)
    (t : ℝ≥0) (n : ℕ) (x : MoranPopulation (n + moranOffset θA θB ρ σ) KA KB) :
    let N := n + moranOffset θA θB ρ σ
    let T := moranSelectedTraceChain (moranOffset_pos θA θB ρ σ n) σ hθA hθB hρ
      (le_moranOffset θA θB ρ σ n) hπA0 hπB0 hπA hπB i₀
    let ω := moranTraceTimeDistribution T ⌈(N : ℝ)^2 * (t : ℝ)⌉₊
    ω.map (fun a => moranFreq N (a.output x)) =
      (moranGridTransition hθA hθB hρ hπA0 hπB0 hπA hπB i₀ σ t n x : Measure _) := by
  intro N T ω
  let k := ⌈(N : ℝ)^2 * (t : ℝ)⌉₊
  let C := moranChain hθA hθB hρ hπA0 hπB0 hπA hπB i₀ σ n
  let Y (a : MoranAncestryTrace N KA KB) := moranFreq N (a.output x)
  have hY : Measurable Y := Measurable.of_discrete
  have hRaw : Measurable (fun w : ℕ → MoranPopulation N KA KB => moranFreq N (w k)) :=
    (measurable_of_finite (moranFreq N)).comp (measurable_pi_apply k)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  change integral (ω.map Y) f = integral ((C.pathLaw x).map (fun w => moranFreq N (w k))) f
  rw [integral_map hY.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map hRaw.aemeasurable f.continuous.aestronglyMeasurable]
  let F (v : MoranPopulation N KA KB) := f (moranFreq N v)
  let H (a : MoranAncestryTrace N KA KB) := F (a.output x)
  change integral (moranTraceTimeDistribution T k) H =
    integral (C.pathLaw x) (fun w => F (w k))
  rw [integral_moranTraceTimeDistribution, C.integral_eval k F x]
  exact moranSelectedTraceChain_expectN_output hθA hθB hρ hπA0 hπB0 hπA hπB i₀ σ n k F x

theorem moranMixedGridTrace_frequency_eq
    {θA θB ρ : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (i₀ : Fin KA) (σ : ℝ)
    (t : ℝ≥0) (n : ℕ) (ν : Measure (MoranPopulation (n + moranOffset θA θB ρ σ) KA KB))
    [IsProbabilityMeasure ν] :
    let N := n + moranOffset θA θB ρ σ
    let T := moranSelectedTraceChain (moranOffset_pos θA θB ρ σ n) σ hθA hθB hρ
      (le_moranOffset θA θB ρ σ n) hπA0 hπB0 hπA hπB i₀
    let ω := moranTraceTimeDistribution T ⌈(N : ℝ)^2 * (t : ℝ)⌉₊
    ((ω.prod ν).map (fun z => moranFreq N (z.1.output z.2))) =
      ν.bind (fun x =>
        (moranGridTransition hθA hθB hρ hπA0 hπB0 hπA hπB i₀ σ t n x : Measure _)) := by
  intro N T ω
  let f (z : MoranPopulation N KA KB × MoranAncestryTrace N KA KB) :=
    moranFreq N (z.2.output z.1)
  have hf : Measurable f := Measurable.of_discrete
  have hRow :
      ∀ x : MoranPopulation N KA KB,
        ω.map (fun a => f (x, a)) =
          (moranGridTransition hθA hθB hρ hπA0 hπB0 hπA hπB i₀ σ t n x : Measure _) :=
    moranSelectedGridTrace_frequency_eq hθA hθB hρ hπA0 hπB0 hπA hπB i₀ σ t n
  change (ω.prod ν).map (f ∘ Prod.swap) = _
  rw [← Measure.map_map hf measurable_swap, Measure.prod_swap]
  ext S hS
  rw [Measure.map_apply hf hS, Measure.prod_apply (hf hS),
    Measure.bind_apply hS Measurable.of_discrete.aemeasurable]
  apply lintegral_congr
  intro x
  have hfx : Measurable (fun a : MoranAncestryTrace N KA KB => f (x, a)) := Measurable.of_discrete
  rw [← hRow x, Measure.map_apply hfx hS]
  rfl

end Rhone.Diffusion
