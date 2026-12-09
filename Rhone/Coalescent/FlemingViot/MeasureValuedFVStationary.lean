/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.FlemingViot.DirichletProcessMeasure
public import Rhone.Diffusion.ChainPathLimitDrift
public import Rhone.MarkovChain.ChainDynkin
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Measure-valued Fleming–Viot stationary distributions with mutation and fertility selection

Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eqs. (1.1)–(1.3);
ethier_kurtz1986, ch. 10, sec. 4.
-/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory Filter Topology Set
open Rhone.LinearAlgebra.Recursion
open scoped NNReal ENNReal BigOperators

/-! ## Measure-valued Fleming–Viot generator and carré du champ -/

section FVGenerator

variable {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
noncomputable def copyCoord {m : ℕ} (i j : Fin m) (φ : C(Fin m → E, ℝ)) : C(Fin m → E, ℝ) :=
  ⟨fun x => φ (Function.update x j (x i)),
    φ.continuous.comp (continuous_id.update j (continuous_apply i))⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem norm_copyCoord_le {m : ℕ} (i j : Fin m) (φ : C(Fin m → E, ℝ)) :
    ‖copyCoord i j φ‖ ≤ ‖φ‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg φ)]
  intro x
  exact ContinuousMap.norm_coe_le_norm φ (Function.update x j (x i))

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
noncomputable def mutCoord {m : ℕ} (ν₀ : ProbabilityMeasure E) (i : Fin m)
    (φ : C(Fin m → E, ℝ)) : C(Fin m → E, ℝ) :=
  ⟨fun x => ∫ y, φ (Function.update x i y) ∂(ν₀ : Measure E), by
    refine continuous_of_dominated (bound := fun _ : E => ‖φ‖) ?_ ?_ (integrable_const ‖φ‖) ?_
    · intro x
      exact (φ.continuous.comp
        (continuous_const.update i continuous_id)).aestronglyMeasurable
    · intro x
      exact Eventually.of_forall fun y => ContinuousMap.norm_coe_le_norm φ _
    · exact Eventually.of_forall fun y =>
        φ.continuous.comp (continuous_id.update i continuous_const)⟩

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem norm_mutCoord_le {m : ℕ} (ν₀ : ProbabilityMeasure E) (i : Fin m)
    (φ : C(Fin m → E, ℝ)) : ‖mutCoord ν₀ i φ‖ ≤ ‖φ‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg φ)]
  intro x
  change |∫ y, φ (Function.update x i y) ∂(ν₀ : Measure E)| ≤ ‖φ‖
  have hInt : Integrable (fun y : E => φ (Function.update x i y)) (ν₀ : Measure E) :=
    (integrable_const ‖φ‖).mono'
      (φ.continuous.comp (continuous_const.update i continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y => ContinuousMap.norm_coe_le_norm φ _)
  calc |∫ y, φ (Function.update x i y) ∂(ν₀ : Measure E)|
      ≤ ∫ y, |φ (Function.update x i y)| ∂(ν₀ : Measure E) := abs_integral_le_integral_abs
    _ ≤ ∫ _, ‖φ‖ ∂(ν₀ : Measure E) := integral_mono hInt.abs (integrable_const ‖φ‖) fun y => by
        rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm φ _
    _ = ‖φ‖ := by simp

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eqs. (1.2)–(1.3). -/
noncomputable def pairCyl (σ : C(E × E, ℝ)) : C(Fin 2 → E, ℝ) :=
  ⟨fun x => σ (x 0, x 1), σ.continuous.comp ((continuous_apply 0).prodMk (continuous_apply 1))⟩

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.3). -/
theorem cylEval_pairCyl (σ : C(E × E, ℝ)) (μ : ProbabilityMeasure E) :
    cylEval (pairCyl σ) μ = pairEval σ μ :=
  (pairEval_eq_cylEval σ μ).symm

omit [MeasurableSpace E] [BorelSpace E] in
/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.3). -/
theorem norm_pairCyl_le (σ : C(E × E, ℝ)) : ‖pairCyl σ‖ ≤ ‖σ‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg σ)]
  intro x
  exact ContinuousMap.norm_coe_le_norm σ (x 0, x 1)

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.2). -/
noncomputable def selAddCoord {m : ℕ} (σ : C(E × E, ℝ)) (i : Fin m)
    (φ : C(Fin m → E, ℝ)) : C(Fin (m + 1) → E, ℝ) :=
  ⟨fun x => φ (fun k => x k.castSucc) * σ (x i.castSucc, x (Fin.last m)),
    (φ.continuous.comp (continuous_pi fun k => continuous_apply k.castSucc)).mul
      (σ.continuous.comp ((continuous_apply i.castSucc).prodMk (continuous_apply (Fin.last m))))⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.2). -/
theorem norm_selAddCoord_le {m : ℕ} (σ : C(E × E, ℝ)) (i : Fin m)
    (φ : C(Fin m → E, ℝ)) : ‖selAddCoord σ i φ‖ ≤ ‖φ‖ * ‖σ‖ := by
  rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg φ) (norm_nonneg σ))]
  intro x
  change ‖φ (fun k => x k.castSucc) * σ (x i.castSucc, x (Fin.last m))‖ ≤ ‖φ‖ * ‖σ‖
  rw [norm_mul]
  exact mul_le_mul (ContinuousMap.norm_coe_le_norm φ _) (ContinuousMap.norm_coe_le_norm σ _)
    (norm_nonneg _) (norm_nonneg φ)

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
noncomputable def tensorCyl {m n : ℕ} (φ : C(Fin m → E, ℝ)) (ψ : C(Fin n → E, ℝ)) :
    C(Fin (m + n) → E, ℝ) :=
  ⟨fun x => φ (fun a => x (Fin.castAdd n a)) * ψ (fun b => x (Fin.natAdd m b)),
    (φ.continuous.comp (continuous_pi fun a => continuous_apply (Fin.castAdd n a))).mul
      (ψ.continuous.comp (continuous_pi fun b => continuous_apply (Fin.natAdd m b)))⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem norm_tensorCyl_le {m n : ℕ} (φ : C(Fin m → E, ℝ)) (ψ : C(Fin n → E, ℝ)) :
    ‖tensorCyl φ ψ‖ ≤ ‖φ‖ * ‖ψ‖ := by
  rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg φ) (norm_nonneg ψ))]
  intro x
  change ‖φ (fun a => x (Fin.castAdd n a)) * ψ (fun b => x (Fin.natAdd m b))‖ ≤ ‖φ‖ * ‖ψ‖
  rw [norm_mul]
  exact mul_le_mul (ContinuousMap.norm_coe_le_norm φ _) (ContinuousMap.norm_coe_le_norm ψ _)
    (norm_nonneg _) (norm_nonneg φ)

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
def piAddEquiv (m n : ℕ) : (Fin (m + n) → E) ≃ᵐ (Fin m → E) × (Fin n → E) where
  toFun x := (fun a => x (Fin.castAdd n a), fun b => x (Fin.natAdd m b))
  invFun p := Fin.addCases p.1 p.2
  left_inv x := by
    funext k
    refine Fin.addCases (fun a => ?_) (fun b => ?_) k
    · simp
    · simp
  right_inv p := by
    rcases p with ⟨x, y⟩
    ext a
    · simp
    · simp
  measurable_toFun :=
    (Measurable.of_eval fun a => measurable_pi_apply (Fin.castAdd n a)).prodMk
      (Measurable.of_eval fun b => measurable_pi_apply (Fin.natAdd m b))
  measurable_invFun := Measurable.of_eval fun k => by
    refine Fin.addCases (fun a => ?_) (fun b => ?_) k
    · have hf : (fun p : (Fin m → E) × (Fin n → E) =>
          Fin.addCases (motive := fun _ => E) p.1 p.2 (Fin.castAdd n a)) =
          fun p => p.1 a := by
        funext p; simp
      change Measurable (fun p : (Fin m → E) × (Fin n → E) =>
        Fin.addCases (motive := fun _ => E) p.1 p.2 (Fin.castAdd n a))
      rw [hf]
      exact (measurable_pi_apply a).comp measurable_fst
    · have hf : (fun p : (Fin m → E) × (Fin n → E) =>
          Fin.addCases (motive := fun _ => E) p.1 p.2 (Fin.natAdd m b)) =
          fun p => p.2 b := by
        funext p; simp
      change Measurable (fun p : (Fin m → E) × (Fin n → E) =>
        Fin.addCases (motive := fun _ => E) p.1 p.2 (Fin.natAdd m b))
      rw [hf]
      exact (measurable_pi_apply b).comp measurable_snd

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem measurePreserving_piAddEquiv (μ : ProbabilityMeasure E) (m n : ℕ) :
    MeasurePreserving (piAddEquiv (E := E) m n)
      (Measure.pi fun _ : Fin (m + n) => (μ : Measure E))
      ((Measure.pi fun _ : Fin m => (μ : Measure E)).prod
        (Measure.pi fun _ : Fin n => (μ : Measure E))) := by
  refine ⟨(piAddEquiv m n).measurable, ?_⟩
  have hsym :
      ((Measure.pi fun _ : Fin m => (μ : Measure E)).prod
        (Measure.pi fun _ : Fin n => (μ : Measure E))).map (piAddEquiv m n).symm =
        Measure.pi fun _ : Fin (m + n) => (μ : Measure E) := by
    symm
    refine Measure.pi_eq fun t ht => ?_
    have hpre : (piAddEquiv m n).symm ⁻¹' Set.univ.pi t =
        Set.univ.pi (fun a : Fin m => t (Fin.castAdd n a)) ×ˢ
          Set.univ.pi (fun b : Fin n => t (Fin.natAdd m b)) := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, piAddEquiv]
      constructor
      · intro h
        exact ⟨fun a => by simpa using h (Fin.castAdd n a),
          fun b => by simpa using h (Fin.natAdd m b)⟩
      · rintro ⟨hx, hy⟩ k
        refine Fin.addCases (fun a => ?_) (fun b => ?_) k
        · simpa using hx a
        · simpa using hy b
    rw [Measure.map_apply (piAddEquiv m n).symm.measurable (MeasurableSet.univ_pi ht),
      hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Fin.prod_univ_add]
  calc (Measure.pi fun _ : Fin (m + n) => (μ : Measure E)).map (piAddEquiv m n)
      = (((Measure.pi fun _ : Fin m => (μ : Measure E)).prod
          (Measure.pi fun _ : Fin n => (μ : Measure E))).map (piAddEquiv m n).symm).map
          (piAddEquiv m n) := by rw [hsym]
    _ = ((Measure.pi fun _ : Fin m => (μ : Measure E)).prod
          (Measure.pi fun _ : Fin n => (μ : Measure E))).map
          ((piAddEquiv m n) ∘ (piAddEquiv m n).symm) :=
        Measure.map_map (piAddEquiv m n).measurable (piAddEquiv m n).symm.measurable
    _ = (Measure.pi fun _ : Fin m => (μ : Measure E)).prod
          (Measure.pi fun _ : Fin n => (μ : Measure E)) := by simp [Function.comp_def]

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem cylEval_tensorCyl {m n : ℕ} (φ : C(Fin m → E, ℝ)) (ψ : C(Fin n → E, ℝ))
    (μ : ProbabilityMeasure E) :
    cylEval (tensorCyl φ ψ) μ = cylEval φ μ * cylEval ψ μ := by
  unfold cylEval
  have hmp := measurePreserving_piAddEquiv μ m n
  have h1 : (∫ x, tensorCyl φ ψ x ∂(Measure.pi fun _ : Fin (m + n) => (μ : Measure E))) =
      ∫ p : (Fin m → E) × (Fin n → E), φ p.1 * ψ p.2
        ∂((Measure.pi fun _ : Fin m => (μ : Measure E)).prod
          (Measure.pi fun _ : Fin n => (μ : Measure E))) := by
    rw [← hmp.integral_comp' (g := fun p : (Fin m → E) × (Fin n → E) => φ p.1 * ψ p.2)]
    rfl
  rw [h1, integral_prod_mul]

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
noncomputable def crossCoord {m n : ℕ} (i : Fin m) (j : Fin n)
    (φ : C(Fin m → E, ℝ)) (ψ : C(Fin n → E, ℝ)) : C(Fin (m + n) → E, ℝ) :=
  copyCoord (Fin.natAdd m j) (Fin.castAdd n i) (tensorCyl φ ψ)

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
noncomputable def fvCoalGen {m : ℕ} (φ : C(Fin m → E, ℝ)) (μ : ProbabilityMeasure E) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin m, ∑ i ∈ Finset.univ.erase j,
    (cylEval (copyCoord i j φ) μ - cylEval φ μ)

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
noncomputable def fvMutGen (θ : ℝ) (ν₀ : ProbabilityMeasure E) {m : ℕ}
    (φ : C(Fin m → E, ℝ)) (μ : ProbabilityMeasure E) : ℝ :=
  (θ / 2) * ∑ j : Fin m, (cylEval (mutCoord ν₀ j φ) μ - cylEval φ μ)

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
noncomputable def fvNeutralGen (θ : ℝ) (ν₀ : ProbabilityMeasure E) {m : ℕ}
    (φ : C(Fin m → E, ℝ)) (μ : ProbabilityMeasure E) : ℝ :=
  fvCoalGen φ μ + fvMutGen θ ν₀ φ μ

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
noncomputable def fvCarreDuChamp {m n : ℕ} (φ : C(Fin m → E, ℝ)) (ψ : C(Fin n → E, ℝ))
    (μ : ProbabilityMeasure E) : ℝ :=
  ∑ j : Fin m, ∑ k : Fin n,
    (cylEval (crossCoord j k φ ψ) μ - cylEval φ μ * cylEval ψ μ)

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eqs. (1.2)–(1.3). -/
noncomputable def fvSelGen (σ : C(E × E, ℝ)) {m : ℕ}
    (φ : C(Fin m → E, ℝ)) (μ : ProbabilityMeasure E) : ℝ :=
  ∑ j : Fin m, (cylEval (selAddCoord σ j φ) μ - cylEval φ μ * pairEval σ μ)

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eqs. (1.2)–(1.3). -/
noncomputable def fvGenerator (θ : ℝ) (ν₀ : ProbabilityMeasure E) (σ : C(E × E, ℝ))
    {m : ℕ} (φ : C(Fin m → E, ℝ)) (μ : ProbabilityMeasure E) : ℝ :=
  fvNeutralGen θ ν₀ φ μ + fvSelGen σ φ μ

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eqs. (1.1)–(1.2). -/
theorem fvGenerator_zero (θ : ℝ) (ν₀ : ProbabilityMeasure E) {m : ℕ}
    (φ : C(Fin m → E, ℝ)) (μ : ProbabilityMeasure E) :
    fvGenerator θ ν₀ 0 φ μ = fvNeutralGen θ ν₀ φ μ := by
  have hsel : fvSelGen (0 : C(E × E, ℝ)) φ μ = 0 := by
    unfold fvSelGen
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 : selAddCoord (0 : C(E × E, ℝ)) j φ = 0 := by
      ext x; simp [selAddCoord]
    have h2 : pairEval (0 : C(E × E, ℝ)) μ = 0 := by simp [pairEval]
    simp [h1, h2, cylEval]
  simp [fvGenerator, hsel]

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem continuous_fvCoalGen {m : ℕ} (φ : C(Fin m → E, ℝ)) :
    Continuous (fvCoalGen φ) :=
  continuous_const.mul (continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun i _ =>
      (continuous_cylEval (copyCoord i j φ)).sub (continuous_cylEval φ))

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem continuous_fvMutGen (θ : ℝ) (ν₀ : ProbabilityMeasure E) {m : ℕ}
    (φ : C(Fin m → E, ℝ)) : Continuous (fvMutGen θ ν₀ φ) :=
  continuous_const.mul (continuous_finsetSum _ fun j _ =>
    (continuous_cylEval (mutCoord ν₀ j φ)).sub (continuous_cylEval φ))

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem continuous_fvNeutralGen (θ : ℝ) (ν₀ : ProbabilityMeasure E) {m : ℕ}
    (φ : C(Fin m → E, ℝ)) : Continuous (fvNeutralGen θ ν₀ φ) :=
  (continuous_fvCoalGen φ).add (continuous_fvMutGen θ ν₀ φ)

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem continuous_fvCarreDuChamp {m n : ℕ} (φ : C(Fin m → E, ℝ)) (ψ : C(Fin n → E, ℝ)) :
    Continuous (fvCarreDuChamp φ ψ) :=
  continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun k _ =>
      (continuous_cylEval (crossCoord j k φ ψ)).sub
        ((continuous_cylEval φ).mul (continuous_cylEval ψ))

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.2). -/
theorem continuous_fvSelGen (σ : C(E × E, ℝ)) {m : ℕ} (φ : C(Fin m → E, ℝ)) :
    Continuous (fvSelGen σ φ) :=
  continuous_finsetSum _ fun j _ =>
    (continuous_cylEval (selAddCoord σ j φ)).sub
      ((continuous_cylEval φ).mul (continuous_pairEval σ))

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.2). -/
theorem continuous_fvGenerator (θ : ℝ) (ν₀ : ProbabilityMeasure E) (σ : C(E × E, ℝ))
    {m : ℕ} (φ : C(Fin m → E, ℝ)) : Continuous (fvGenerator θ ν₀ σ φ) :=
  (continuous_fvNeutralGen θ ν₀ φ).add (continuous_fvSelGen σ φ)

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem abs_fvNeutralGen_le (θ : ℝ) (ν₀ : ProbabilityMeasure E) {m : ℕ}
    (φ : C(Fin m → E, ℝ)) (μ : ProbabilityMeasure E) :
    |fvNeutralGen θ ν₀ φ μ| ≤ ((m : ℝ) * m + |θ| * m) * ‖φ‖ := by
  have hcyl (ψ : C(Fin m → E, ℝ)) : |cylEval ψ μ| ≤ ‖ψ‖ :=
    abs_cylEval_le (norm_nonneg ψ) (fun x => by
      rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm ψ x) μ
  have hcoal : |fvCoalGen φ μ| ≤ (m : ℝ) * m * ‖φ‖ := by
    unfold fvCoalGen
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2 : ℝ) * |∑ j : Fin m, ∑ i ∈ Finset.univ.erase j,
            (cylEval (copyCoord i j φ) μ - cylEval φ μ)|
        ≤ (1 / 2 : ℝ) * ∑ j : Fin m, ∑ i ∈ Finset.univ.erase j,
            |cylEval (copyCoord i j φ) μ - cylEval φ μ| := by
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (1 / 2 : ℝ) * ∑ j : Fin m, ∑ _i ∈ Finset.univ.erase j, (2 * ‖φ‖) := by
          gcongr with j _ i _
          calc |cylEval (copyCoord i j φ) μ - cylEval φ μ|
              ≤ |cylEval (copyCoord i j φ) μ| + |cylEval φ μ| := abs_sub _ _
            _ ≤ ‖copyCoord i j φ‖ + ‖φ‖ := add_le_add (hcyl _) (hcyl _)
            _ ≤ ‖φ‖ + ‖φ‖ := add_le_add (norm_copyCoord_le i j φ) le_rfl
            _ = 2 * ‖φ‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ∑ _j : Fin m, ∑ _i : Fin m, (2 * ‖φ‖) := by
          gcongr with j _
          exact Finset.erase_subset j _
      _ = (m : ℝ) * m * ‖φ‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hmut : |fvMutGen θ ν₀ φ μ| ≤ |θ| * m * ‖φ‖ := by
    unfold fvMutGen
    rw [abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    calc |θ| / 2 * |∑ j : Fin m, (cylEval (mutCoord ν₀ j φ) μ - cylEval φ μ)|
        ≤ |θ| / 2 * ∑ j : Fin m, |cylEval (mutCoord ν₀ j φ) μ - cylEval φ μ| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ |θ| / 2 * ∑ _j : Fin m, (2 * ‖φ‖) := by
          gcongr with j _
          calc |cylEval (mutCoord ν₀ j φ) μ - cylEval φ μ|
              ≤ |cylEval (mutCoord ν₀ j φ) μ| + |cylEval φ μ| := abs_sub _ _
            _ ≤ ‖mutCoord ν₀ j φ‖ + ‖φ‖ := add_le_add (hcyl _) (hcyl _)
            _ ≤ ‖φ‖ + ‖φ‖ := add_le_add (norm_mutCoord_le ν₀ j φ) le_rfl
            _ = 2 * ‖φ‖ := by ring
      _ = |θ| * m * ‖φ‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  calc |fvNeutralGen θ ν₀ φ μ| ≤ |fvCoalGen φ μ| + |fvMutGen θ ν₀ φ μ| := abs_add_le _ _
    _ ≤ (m : ℝ) * m * ‖φ‖ + |θ| * m * ‖φ‖ := add_le_add hcoal hmut
    _ = ((m : ℝ) * m + |θ| * m) * ‖φ‖ := by ring

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.2). -/
theorem abs_fvSelGen_le (σ : C(E × E, ℝ)) {m : ℕ}
    (φ : C(Fin m → E, ℝ)) (μ : ProbabilityMeasure E) :
    |fvSelGen σ φ μ| ≤ 2 * (m : ℝ) * ‖σ‖ * ‖φ‖ := by
  unfold fvSelGen
  calc |∑ j : Fin m, (cylEval (selAddCoord σ j φ) μ - cylEval φ μ * pairEval σ μ)|
      ≤ ∑ j : Fin m, |cylEval (selAddCoord σ j φ) μ - cylEval φ μ * pairEval σ μ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin m, (2 * ‖σ‖ * ‖φ‖) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 : |cylEval (selAddCoord σ j φ) μ| ≤ ‖φ‖ * ‖σ‖ :=
          (abs_cylEval_le (norm_nonneg _) (fun x => by
            rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm _ x) μ).trans
            (norm_selAddCoord_le σ j φ)
        have h2 : |cylEval φ μ * pairEval σ μ| ≤ ‖φ‖ * ‖σ‖ := by
          rw [abs_mul]
          exact mul_le_mul (abs_cylEval_le (norm_nonneg φ) (fun x => by
              rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm φ x) μ)
            (abs_pairEval_le σ μ) (abs_nonneg _) (norm_nonneg φ)
        calc |cylEval (selAddCoord σ j φ) μ - cylEval φ μ * pairEval σ μ|
            ≤ |cylEval (selAddCoord σ j φ) μ| + |cylEval φ μ * pairEval σ μ| := abs_sub _ _
          _ ≤ ‖φ‖ * ‖σ‖ + ‖φ‖ * ‖σ‖ := add_le_add h1 h2
          _ = 2 * ‖σ‖ * ‖φ‖ := by ring
    _ = 2 * (m : ℝ) * ‖σ‖ * ‖φ‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.2). -/
theorem abs_fvGenerator_le (θ : ℝ) (ν₀ : ProbabilityMeasure E) (σ : C(E × E, ℝ))
    {m : ℕ} (φ : C(Fin m → E, ℝ)) (μ : ProbabilityMeasure E) :
    |fvGenerator θ ν₀ σ φ μ| ≤ ((m : ℝ) * m + |θ| * m + 2 * m * ‖σ‖) * ‖φ‖ := by
  calc |fvGenerator θ ν₀ σ φ μ|
      ≤ |fvNeutralGen θ ν₀ φ μ| + |fvSelGen σ φ μ| := abs_add_le _ _
    _ ≤ ((m : ℝ) * m + |θ| * m) * ‖φ‖ + 2 * (m : ℝ) * ‖σ‖ * ‖φ‖ :=
        add_le_add (abs_fvNeutralGen_le θ ν₀ φ μ) (abs_fvSelGen_le σ φ μ)
    _ = ((m : ℝ) * m + |θ| * m + 2 * m * ‖σ‖) * ‖φ‖ := by ring

set_option maxHeartbeats 800000 in
/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.3). -/
theorem cylEval_crossCoord_pairCyl {σ : C(E × E, ℝ)} (hσsym : ∀ x y, σ (x, y) = σ (y, x))
    {m : ℕ} (j : Fin m) (k : Fin 2) (φ : C(Fin m → E, ℝ)) (μ : ProbabilityMeasure E) :
    cylEval (crossCoord j k φ (pairCyl σ)) μ = cylEval (selAddCoord σ j φ) μ := by
  let e : (Fin (m + 2) → E) ≃ᵐ E × (Fin (m + 1) → E) :=
    { toFun := fun x => (x (Fin.castAdd 2 j),
        Fin.snoc (fun a : Fin m => if a = j then x (Fin.natAdd m k) else x (Fin.castAdd 2 a))
          (x (Fin.natAdd m (1 - k))))
      invFun := fun p idx =>
        Fin.addCases (fun a => if a = j then p.1 else p.2 a.castSucc)
          (fun b => if b = k then p.2 j.castSucc else p.2 (Fin.last m)) idx
      left_inv := fun x => by
        funext idx
        refine Fin.addCases (fun a => ?_) (fun b => ?_) idx
        · simp only [Fin.addCases_left]
          by_cases haj : a = j
          · subst haj; simp
          · simp [haj, Fin.snoc_castSucc]
        · simp only [Fin.addCases_right]
          by_cases hbk : b = k
          · subst hbk; simp [Fin.snoc_castSucc]
          · have h1k : 1 - k = b := by fin_cases k <;> fin_cases b <;> simp_all
            simp [hbk, Fin.snoc_last, h1k]
      right_inv := fun ⟨y₀, z⟩ => by
        ext
        · simp
        · rename_i a
          refine Fin.lastCases ?_ (fun i => ?_) a
          · have hne : (1 - k : Fin 2) ≠ k := by fin_cases k <;> decide
            simp [Fin.snoc_last, hne]
          · by_cases hij : i = j
            · subst hij; simp [Fin.snoc_castSucc]
            · simp [Fin.snoc_castSucc, hij]
      measurable_toFun :=
        (measurable_pi_apply _).prodMk (Measurable.of_eval fun a => by
          refine Fin.lastCases ?_ (fun i => ?_) a
          · simpa [Fin.snoc_last] using measurable_pi_apply (Fin.natAdd m (1 - k))
          · by_cases hij : i = j
            · subst hij
              simpa [Fin.snoc_castSucc] using measurable_pi_apply (Fin.natAdd m k)
            · simpa [Fin.snoc_castSucc, hij] using measurable_pi_apply (Fin.castAdd 2 i))
      measurable_invFun := Measurable.of_eval fun idx => by
        refine Fin.addCases (fun a => ?_) (fun b => ?_) idx
        · by_cases haj : a = j
          · subst haj
            have hf : (fun p : E × (Fin (m + 1) → E) =>
                Fin.addCases (motive := fun _ => E)
                  (fun a' => if a' = a then p.1 else p.2 a'.castSucc)
                  (fun b => if b = k then p.2 a.castSucc else p.2 (Fin.last m))
                  (Fin.castAdd 2 a)) = Prod.fst := by funext p; simp
            simpa [hf] using measurable_fst (α := E) (β := Fin (m + 1) → E)
          · have hf : (fun p : E × (Fin (m + 1) → E) =>
                Fin.addCases (motive := fun _ => E)
                  (fun a' => if a' = j then p.1 else p.2 a'.castSucc)
                  (fun b => if b = k then p.2 j.castSucc else p.2 (Fin.last m))
                  (Fin.castAdd 2 a)) = fun p => p.2 a.castSucc := by
              funext p; simp [haj]
            change Measurable (fun p : E × (Fin (m + 1) → E) =>
              Fin.addCases (motive := fun _ => E)
                (fun a' => if a' = j then p.1 else p.2 a'.castSucc)
                (fun b => if b = k then p.2 j.castSucc else p.2 (Fin.last m))
                (Fin.castAdd 2 a))
            rw [hf]
            exact (measurable_pi_apply a.castSucc).comp measurable_snd
        · by_cases hbk : b = k
          · subst hbk
            have hf : (fun p : E × (Fin (m + 1) → E) =>
                Fin.addCases (motive := fun _ => E)
                  (fun a => if a = j then p.1 else p.2 a.castSucc)
                  (fun b' => if b' = b then p.2 j.castSucc else p.2 (Fin.last m))
                  (Fin.natAdd m b)) = fun p => p.2 j.castSucc := by
              funext p; simp
            change Measurable (fun p : E × (Fin (m + 1) → E) =>
              Fin.addCases (motive := fun _ => E)
                (fun a => if a = j then p.1 else p.2 a.castSucc)
                (fun b' => if b' = b then p.2 j.castSucc else p.2 (Fin.last m))
                (Fin.natAdd m b))
            rw [hf]
            exact (measurable_pi_apply j.castSucc).comp measurable_snd
          · have hf : (fun p : E × (Fin (m + 1) → E) =>
                Fin.addCases (motive := fun _ => E)
                  (fun a => if a = j then p.1 else p.2 a.castSucc)
                  (fun b' => if b' = k then p.2 j.castSucc else p.2 (Fin.last m))
                  (Fin.natAdd m b)) = fun p => p.2 (Fin.last m) := by
              funext p; simp [hbk]
            change Measurable (fun p : E × (Fin (m + 1) → E) =>
              Fin.addCases (motive := fun _ => E)
                (fun a => if a = j then p.1 else p.2 a.castSucc)
                (fun b' => if b' = k then p.2 j.castSucc else p.2 (Fin.last m))
                (Fin.natAdd m b))
            rw [hf]
            exact (measurable_pi_apply (Fin.last m)).comp measurable_snd }
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (m + 2) => (μ : Measure E))
      ((μ : Measure E).prod (Measure.pi fun _ : Fin (m + 1) => (μ : Measure E))) := by
    let idxEquiv : Fin (m + 2) ≃ Option (Fin (m + 1)) :=
      { toFun := Fin.addCases (fun a => if a = j then none else some a.castSucc)
          (fun b => if b = k then some j.castSucc else some (Fin.last m))
        invFun := fun o => match o with
          | none => Fin.castAdd 2 j
          | some i => Fin.lastCases (Fin.natAdd m (1 - k))
              (fun a => if a = j then Fin.natAdd m k else Fin.castAdd 2 a) i
        left_inv := fun idx => by
          refine Fin.addCases (fun a => ?_) (fun b => ?_) idx
          · by_cases haj : a = j
            · subst haj; simp
            · simp [haj, Fin.lastCases_castSucc]
          · by_cases hbk : b = k
            · subst hbk; simp [Fin.lastCases_castSucc]
            · have h1k : 1 - k = b := by fin_cases k <;> fin_cases b <;> simp_all
              simp [hbk, Fin.lastCases_last, h1k]
        right_inv := fun o => by
          cases o with
          | none => simp
          | some i =>
            refine Fin.lastCases ?_ (fun a => ?_) i
            · have hne : (1 - k : Fin 2) ≠ k := by fin_cases k <;> decide
              simp [Fin.lastCases_last, hne]
            · by_cases haj : a = j
              · subst haj; simp [Fin.lastCases_castSucc]
              · simp [Fin.lastCases_castSucc, haj] }
    refine ⟨e.measurable, ?_⟩
    have hsym : ((μ : Measure E).prod
        (Measure.pi fun _ : Fin (m + 1) => (μ : Measure E))).map e.symm =
        Measure.pi fun _ : Fin (m + 2) => (μ : Measure E) := by
      symm
      refine Measure.pi_eq fun t ht => ?_
      have hpre : e.symm ⁻¹' Set.univ.pi t =
          t (Fin.castAdd 2 j) ×ˢ
            Set.univ.pi (fun i : Fin (m + 1) => t (idxEquiv.symm (some i))) := by
        ext ⟨y₀, z⟩
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, e, idxEquiv]
        constructor
        · intro h
          refine ⟨by simpa using h (Fin.castAdd 2 j), fun i => ?_⟩
          refine Fin.lastCases ?_ (fun a => ?_) i
          · have hne : (1 - k : Fin 2) ≠ k := by fin_cases k <;> decide
            simpa [Fin.lastCases_last, hne] using h (Fin.natAdd m (1 - k))
          · by_cases haj : a = j
            · subst haj; simpa [Fin.lastCases_castSucc] using h (Fin.natAdd m k)
            · simpa [Fin.lastCases_castSucc, haj] using h (Fin.castAdd 2 a)
        · rintro ⟨hy, hz⟩ idx
          refine Fin.addCases (fun a => ?_) (fun b => ?_) idx
          · by_cases haj : a = j
            · subst haj; simpa using hy
            · simpa [haj, Fin.lastCases_castSucc] using hz a.castSucc
          · by_cases hbk : b = k
            · subst hbk; simpa [Fin.lastCases_castSucc] using hz j.castSucc
            · have h1k : 1 - k = b := by fin_cases k <;> fin_cases b <;> simp_all
              have hne : b ≠ k := hbk
              simpa [hne, Fin.lastCases_last, h1k] using hz (Fin.last m)
      rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi ht), hpre,
        Measure.prod_prod, Measure.pi_pi]
      have hprod := Fintype.prod_equiv idxEquiv.symm
        (fun o : Option (Fin (m + 1)) => (μ : Measure E) (t (idxEquiv.symm o)))
        (fun idx : Fin (m + 2) => (μ : Measure E) (t idx))
        (fun o => rfl)
      rw [← hprod, Fintype.prod_option]
      rfl
    calc (Measure.pi fun _ : Fin (m + 2) => (μ : Measure E)).map e
        = (((μ : Measure E).prod (Measure.pi fun _ : Fin (m + 1) => (μ : Measure E))).map
            e.symm).map e := by rw [hsym]
      _ = ((μ : Measure E).prod (Measure.pi fun _ : Fin (m + 1) => (μ : Measure E))).map
            (e ∘ e.symm) := Measure.map_map e.measurable e.symm.measurable
      _ = (μ : Measure E).prod (Measure.pi fun _ : Fin (m + 1) => (μ : Measure E)) := by
          simp [Function.comp_def]
  unfold cylEval
  have hval : ∀ x : Fin (m + 2) → E,
      crossCoord j k φ (pairCyl σ) x = selAddCoord σ j φ (e x).2 := by
    intro x
    simp only [crossCoord, copyCoord, tensorCyl, pairCyl, selAddCoord, ContinuousMap.coe_mk, e]
    congr 1
    · congr 1
      funext a
      by_cases haj : a = j
      · subst haj; simp [Fin.snoc_castSucc]
      · have hne : Fin.castAdd 2 a ≠ Fin.castAdd 2 j := fun h =>
          haj (Fin.ext (by simpa using congrArg Fin.val h))
        simp [haj, hne, Fin.snoc_castSucc]
    · have h0 : Fin.natAdd m (0 : Fin 2) ≠ Fin.castAdd 2 j := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have h1 : Fin.natAdd m (1 : Fin 2) ≠ Fin.castAdd 2 j := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp only [Function.update_of_ne h0, Function.update_of_ne h1]
      fin_cases k
      · simp [Fin.snoc_castSucc, Fin.snoc_last]
      · simpa [Fin.snoc_castSucc, Fin.snoc_last] using
          hσsym (x (Fin.natAdd m 0)) (x (Fin.natAdd m 1))
  have hrew : (∫ x, crossCoord j k φ (pairCyl σ) x
        ∂(Measure.pi fun _ : Fin (m + 2) => (μ : Measure E))) =
      ∫ p : E × (Fin (m + 1) → E), selAddCoord σ j φ p.2
        ∂((μ : Measure E).prod (Measure.pi fun _ : Fin (m + 1) => (μ : Measure E))) := by
    rw [← hmp.integral_comp' (g := fun p : E × (Fin (m + 1) → E) => selAddCoord σ j φ p.2)]
    exact integral_congr_ae (Eventually.of_forall hval)
  rw [hrew]
  have hInt : Integrable (fun p : E × (Fin (m + 1) → E) => selAddCoord σ j φ p.2)
      ((μ : Measure E).prod (Measure.pi fun _ : Fin (m + 1) => (μ : Measure E))) :=
    (integrable_const ‖selAddCoord σ j φ‖).mono'
      ((selAddCoord σ j φ).continuous.measurable.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun p => ContinuousMap.norm_coe_le_norm _ p.2)
  rw [integral_prod _ hInt]
  simp [integral_const, Measure.real]

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eqs. (1.2)–(1.3). -/
theorem fvSelGen_eq_half_carreDuChamp {σ : C(E × E, ℝ)} (hσsym : ∀ x y, σ (x, y) = σ (y, x))
    {m : ℕ} (φ : C(Fin m → E, ℝ)) (μ : ProbabilityMeasure E) :
    fvSelGen σ φ μ = (1 / 2 : ℝ) * fvCarreDuChamp φ (pairCyl σ) μ := by
  unfold fvSelGen fvCarreDuChamp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_two, cylEval_crossCoord_pairCyl hσsym j 0 φ μ,
    cylEval_crossCoord_pairCyl hσsym j 1 φ μ, cylEval_pairCyl]
  ring

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem cylEval_crossCoord {m n : ℕ} (j : Fin m) (k : Fin n)
    (φ : C(Fin m → E, ℝ)) (ψ : C(Fin n → E, ℝ)) (μ : ProbabilityMeasure E) :
    cylEval (crossCoord j k φ ψ) μ =
      ∫ p : (Fin m → E) × (Fin n → E), φ (Function.update p.1 j (p.2 k)) * ψ p.2
        ∂((Measure.pi fun _ : Fin m => (μ : Measure E)).prod
          (Measure.pi fun _ : Fin n => (μ : Measure E))) := by
  unfold cylEval
  have hmp := measurePreserving_piAddEquiv μ m n
  rw [← hmp.integral_comp'
    (g := fun p : (Fin m → E) × (Fin n → E) => φ (Function.update p.1 j (p.2 k)) * ψ p.2)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [crossCoord, copyCoord, tensorCyl, ContinuousMap.coe_mk, piAddEquiv,
    MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  congr 1
  · congr 1
    funext a
    by_cases haj : a = j
    · subst haj; simp
    · have hne : Fin.castAdd n a ≠ Fin.castAdd n j :=
        fun h => haj (Fin.ext (by simpa using congrArg Fin.val h))
      simp [haj, hne]
  · congr 1
    funext b
    have hne : Fin.natAdd m b ≠ Fin.castAdd n j := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [hne]

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem fvCarreDuChamp_tensorCyl_right {m n₁ n₂ : ℕ} (φ : C(Fin m → E, ℝ))
    (ψ₁ : C(Fin n₁ → E, ℝ)) (ψ₂ : C(Fin n₂ → E, ℝ)) (μ : ProbabilityMeasure E) :
    fvCarreDuChamp φ (tensorCyl ψ₁ ψ₂) μ =
      fvCarreDuChamp φ ψ₁ μ * cylEval ψ₂ μ + cylEval ψ₁ μ * fvCarreDuChamp φ ψ₂ μ := by
  let μm : Measure (Fin m → E) := Measure.pi fun _ => (μ : Measure E)
  let μ1 : Measure (Fin n₁ → E) := Measure.pi fun _ => (μ : Measure E)
  let μ2 : Measure (Fin n₂ → E) := Measure.pi fun _ => (μ : Measure E)
  let μ12 : Measure (Fin (n₁ + n₂) → E) := Measure.pi fun _ => (μ : Measure E)
  unfold fvCarreDuChamp
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_add, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k₁ _ => ?_
    have hleft : cylEval (crossCoord j (Fin.castAdd n₂ k₁) φ (tensorCyl ψ₁ ψ₂)) μ =
        cylEval (crossCoord j k₁ φ ψ₁) μ * cylEval ψ₂ μ := by
      rw [cylEval_crossCoord, cylEval_crossCoord]
      let eL : (Fin m → E) × (Fin (n₁ + n₂) → E) ≃ᵐ
          ((Fin m → E) × (Fin n₁ → E)) × (Fin n₂ → E) :=
        ((MeasurableEquiv.refl (Fin m → E)).prodCongr (piAddEquiv n₁ n₂)).trans
          MeasurableEquiv.prodAssoc.symm
      have hmpL : MeasurePreserving eL (μm.prod μ12) ((μm.prod μ1).prod μ2) :=
        (MeasureTheory.measurePreserving_prodAssoc μm μ1 μ2).symm.comp
          ((MeasurePreserving.id μm).prod (measurePreserving_piAddEquiv μ n₁ n₂))
      have h1 : (∫ p : (Fin m → E) × (Fin (n₁ + n₂) → E),
            φ (Function.update p.1 j (p.2 (Fin.castAdd n₂ k₁))) * tensorCyl ψ₁ ψ₂ p.2
            ∂(μm.prod μ12)) =
          ∫ q : ((Fin m → E) × (Fin n₁ → E)) × (Fin n₂ → E),
            (φ (Function.update q.1.1 j (q.1.2 k₁)) * ψ₁ q.1.2) * ψ₂ q.2
            ∂((μm.prod μ1).prod μ2) := by
        rw [← hmpL.integral_comp'
          (g := fun q : ((Fin m → E) × (Fin n₁ → E)) × (Fin n₂ → E) =>
            (φ (Function.update q.1.1 j (q.1.2 k₁)) * ψ₁ q.1.2) * ψ₂ q.2)]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        change φ (Function.update p.1 j (p.2 (Fin.castAdd n₂ k₁))) *
            (ψ₁ (fun a => p.2 (Fin.castAdd n₂ a)) * ψ₂ (fun b => p.2 (Fin.natAdd n₁ b))) =
          (φ (Function.update p.1 j (p.2 (Fin.castAdd n₂ k₁))) *
            ψ₁ (fun a => p.2 (Fin.castAdd n₂ a))) * ψ₂ (fun b => p.2 (Fin.natAdd n₁ b))
        ring
      rw [h1]
      exact integral_prod_mul (fun q1 : (Fin m → E) × (Fin n₁ → E) =>
        φ (Function.update q1.1 j (q1.2 k₁)) * ψ₁ q1.2) (fun q2 : Fin n₂ → E => ψ₂ q2)
    rw [hleft, cylEval_tensorCyl]
    ring
  · refine Finset.sum_congr rfl fun k₂ _ => ?_
    have hright : cylEval (crossCoord j (Fin.natAdd n₁ k₂) φ (tensorCyl ψ₁ ψ₂)) μ =
        cylEval ψ₁ μ * cylEval (crossCoord j k₂ φ ψ₂) μ := by
      rw [cylEval_crossCoord, cylEval_crossCoord]
      let eR : (Fin m → E) × (Fin (n₁ + n₂) → E) ≃ᵐ
          ((Fin m → E) × (Fin n₂ → E)) × (Fin n₁ → E) :=
        ((MeasurableEquiv.refl (Fin m → E)).prodCongr
          ((piAddEquiv n₁ n₂).trans MeasurableEquiv.prodComm)).trans
          MeasurableEquiv.prodAssoc.symm
      have hmpR : MeasurePreserving eR (μm.prod μ12) ((μm.prod μ2).prod μ1) :=
        (MeasureTheory.measurePreserving_prodAssoc μm μ2 μ1).symm.comp
          ((MeasurePreserving.id μm).prod
            ((Measure.measurePreserving_swap (μ := μ1) (ν := μ2)).comp
              (measurePreserving_piAddEquiv μ n₁ n₂)))
      have h1 : (∫ p : (Fin m → E) × (Fin (n₁ + n₂) → E),
            φ (Function.update p.1 j (p.2 (Fin.natAdd n₁ k₂))) * tensorCyl ψ₁ ψ₂ p.2
            ∂(μm.prod μ12)) =
          ∫ q : ((Fin m → E) × (Fin n₂ → E)) × (Fin n₁ → E),
            (φ (Function.update q.1.1 j (q.1.2 k₂)) * ψ₂ q.1.2) * ψ₁ q.2
            ∂((μm.prod μ2).prod μ1) := by
        rw [← hmpR.integral_comp'
          (g := fun q : ((Fin m → E) × (Fin n₂ → E)) × (Fin n₁ → E) =>
            (φ (Function.update q.1.1 j (q.1.2 k₂)) * ψ₂ q.1.2) * ψ₁ q.2)]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        change φ (Function.update p.1 j (p.2 (Fin.natAdd n₁ k₂))) *
            (ψ₁ (fun a => p.2 (Fin.castAdd n₂ a)) * ψ₂ (fun b => p.2 (Fin.natAdd n₁ b))) =
          (φ (Function.update p.1 j (p.2 (Fin.natAdd n₁ k₂))) *
            ψ₂ (fun b => p.2 (Fin.natAdd n₁ b))) * ψ₁ (fun a => p.2 (Fin.castAdd n₂ a))
        ring
      rw [h1, mul_comm]
      exact integral_prod_mul (fun q1 : (Fin m → E) × (Fin n₂ → E) =>
        φ (Function.update q1.1 j (q1.2 k₂)) * ψ₂ q1.2) (fun q2 : Fin n₁ → E => ψ₁ q2)
    rw [hright, cylEval_tensorCyl]
    ring

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.3). -/
noncomputable def pairPowCyl (σ : C(E × E, ℝ)) : ∀ k : ℕ, C(Fin (2 * k) → E, ℝ)
  | 0 => ContinuousMap.const (Fin 0 → E) 1
  | k + 1 => tensorCyl (pairPowCyl σ k) (pairCyl σ)

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.3). -/
theorem cylEval_pairPowCyl (σ : C(E × E, ℝ)) (k : ℕ) (μ : ProbabilityMeasure E) :
    cylEval (pairPowCyl σ k) μ = (pairEval σ μ) ^ k := by
  induction k with
  | zero =>
    simp [pairPowCyl, cylEval]
  | succ k ih =>
    simp only [pairPowCyl, pow_succ]
    rw [cylEval_tensorCyl, ih, cylEval_pairCyl]

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eqs. (1.2)–(1.3). -/
theorem fvCarreDuChamp_pairPowCyl {σ : C(E × E, ℝ)} (hσsym : ∀ x y, σ (x, y) = σ (y, x))
    {m : ℕ} (φ : C(Fin m → E, ℝ)) (k : ℕ) (μ : ProbabilityMeasure E) :
    fvCarreDuChamp φ (pairPowCyl σ (k + 1)) μ =
      2 * ((k : ℝ) + 1) * fvSelGen σ φ μ * (pairEval σ μ) ^ k := by
  induction k with
  | zero =>
    simp only [pairPowCyl, pow_zero, Nat.cast_zero, zero_add, mul_one]
    rw [fvCarreDuChamp_tensorCyl_right]
    have h0 : fvCarreDuChamp φ (ContinuousMap.const (Fin 0 → E) (1 : ℝ)) μ = 0 := by
      simp [fvCarreDuChamp]
    have h1 : cylEval (ContinuousMap.const (Fin 0 → E) (1 : ℝ)) μ = 1 := by
      simp [cylEval]
    rw [h0, h1, zero_mul, zero_add, one_mul, fvSelGen_eq_half_carreDuChamp hσsym φ μ]
    ring
  | succ k ih =>
    change fvCarreDuChamp φ (tensorCyl (pairPowCyl σ (k + 1)) (pairCyl σ)) μ = _
    rw [fvCarreDuChamp_tensorCyl_right, ih, cylEval_pairCyl, cylEval_pairPowCyl,
      fvSelGen_eq_half_carreDuChamp hσsym φ μ]
    push_cast
    ring

end FVGenerator

/-! ## Generator reversibility and invariance for Dirichlet and fertility-tilted laws -/

section FVGeneratorInvariance

variable {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
noncomputable def singleCoordDirichletOp (θ : ℝ) (ν₀ : ProbabilityMeasure E)
    {N : ℕ} (a : Fin N) (Φ : C(Fin N → E, ℝ)) (μ : ProbabilityMeasure E) : ℝ :=
  (θ / 2) * (cylEval (mutCoord ν₀ a Φ) μ - cylEval Φ μ) +
    (1 / 2 : ℝ) * ∑ b ∈ Finset.univ.erase a, (cylEval (copyCoord b a Φ) μ - cylEval Φ μ)

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem fvNeutralGen_mul_add_half_carreDuChamp (θ : ℝ) (ν₀ : ProbabilityMeasure E)
    {m n : ℕ} (φ : C(Fin m → E, ℝ)) (ψ : C(Fin n → E, ℝ)) (μ : ProbabilityMeasure E) :
    fvNeutralGen θ ν₀ φ μ * cylEval ψ μ + (1 / 2 : ℝ) * fvCarreDuChamp φ ψ μ =
      ∑ j : Fin m, singleCoordDirichletOp θ ν₀ (Fin.castAdd n j) (tensorCyl φ ψ) μ := by
  have hmut (j : Fin m) :
      cylEval (mutCoord ν₀ (Fin.castAdd n j) (tensorCyl φ ψ)) μ =
        cylEval (mutCoord ν₀ j φ) μ * cylEval ψ μ := by
    have heq : mutCoord ν₀ (Fin.castAdd n j) (tensorCyl φ ψ) =
        tensorCyl (mutCoord ν₀ j φ) ψ := by
      ext x
      simp only [mutCoord, tensorCyl, ContinuousMap.coe_mk]
      have hfn : (fun y : E =>
          φ (fun a => Function.update x (Fin.castAdd n j) y (Fin.castAdd n a)) *
          ψ (fun b => Function.update x (Fin.castAdd n j) y (Fin.natAdd m b))) =
          (fun y : E =>
            φ (Function.update (fun a => x (Fin.castAdd n a)) j y) *
            ψ (fun b => x (Fin.natAdd m b))) := by
        funext y
        congr 1
        · congr 1; funext a
          by_cases haj : a = j
          · subst haj; simp
          · have hne : Fin.castAdd n a ≠ Fin.castAdd n j :=
              fun h => haj (Fin.ext (by simpa using congrArg Fin.val h))
            simp [haj, hne]
        · congr 1; funext b
          have hne : Fin.natAdd m b ≠ Fin.castAdd n j := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [hne]
      rw [hfn, integral_mul_const]
    rw [heq, cylEval_tensorCyl]
  have hcopy_left (j i : Fin m) :
      cylEval (copyCoord (Fin.castAdd n i) (Fin.castAdd n j) (tensorCyl φ ψ)) μ =
        cylEval (copyCoord i j φ) μ * cylEval ψ μ := by
    have heq : copyCoord (Fin.castAdd n i) (Fin.castAdd n j) (tensorCyl φ ψ) =
        tensorCyl (copyCoord i j φ) ψ := by
      ext x
      simp only [copyCoord, tensorCyl, ContinuousMap.coe_mk]
      congr 1
      · congr 1; funext a
        by_cases haj : a = j
        · subst haj; simp
        · have hne : Fin.castAdd n a ≠ Fin.castAdd n j :=
            fun h => haj (Fin.ext (by simpa using congrArg Fin.val h))
          simp [haj, hne]
      · congr 1; funext b
        have hne : Fin.natAdd m b ≠ Fin.castAdd n j := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hne]
    rw [heq, cylEval_tensorCyl]
  have hsum_erase (j : Fin m) :
      (∑ b ∈ Finset.univ.erase (Fin.castAdd n j),
          (cylEval (copyCoord b (Fin.castAdd n j) (tensorCyl φ ψ)) μ -
            cylEval (tensorCyl φ ψ) μ)) =
        (∑ i ∈ Finset.univ.erase j,
          (cylEval (copyCoord i j φ) μ - cylEval φ μ)) * cylEval ψ μ +
        ∑ k : Fin n, (cylEval (crossCoord j k φ ψ) μ - cylEval φ μ * cylEval ψ μ) := by
    have hsplit :
        (∑ b ∈ Finset.univ.erase (Fin.castAdd n j),
          (cylEval (copyCoord b (Fin.castAdd n j) (tensorCyl φ ψ)) μ -
            cylEval (tensorCyl φ ψ) μ)) =
        ∑ b : Fin (m + n),
          (cylEval (copyCoord b (Fin.castAdd n j) (tensorCyl φ ψ)) μ -
            cylEval (tensorCyl φ ψ) μ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.castAdd n j))]
      have hself : copyCoord (Fin.castAdd n j) (Fin.castAdd n j) (tensorCyl φ ψ) =
          tensorCyl φ ψ := by ext x; simp [copyCoord]
      rw [hself, sub_self, zero_add]
    rw [hsplit, Fin.sum_univ_add]
    congr 1
    · have hleft :
          (∑ i : Fin m, (cylEval (copyCoord i j φ) μ - cylEval φ μ)) =
            ∑ i ∈ Finset.univ.erase j, (cylEval (copyCoord i j φ) μ - cylEval φ μ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have hself : copyCoord j j φ = φ := by ext x; simp [copyCoord]
        rw [hself, sub_self, zero_add]
      rw [← hleft, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcopy_left j i, cylEval_tensorCyl]
      ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [cylEval_tensorCyl]
      rfl
  unfold fvNeutralGen fvCoalGen fvMutGen fvCarreDuChamp singleCoordDirichletOp
  simp_rw [hmut, hsum_erase, cylEval_tensorCyl]
  rw [add_mul, mul_assoc, Finset.sum_mul, mul_assoc, Finset.sum_mul, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Source: ethier_kurtz1986, ch. 10, sec. 4; ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem integral_singleCoordDirichletOp_dirichletProcessLaw {θ : ℝ} (hθ : 0 < θ)
    (ν₀ : ProbabilityMeasure E) {N : ℕ} (a : Fin N) (Φ : C(Fin N → E, ℝ)) :
    (∫ μ, singleCoordDirichletOp θ ν₀ a Φ μ ∂dirichletProcessLaw θ ν₀) = 0 := by
  let : IsProbabilityMeasure (dirichletProcessLaw θ ν₀) :=
    dirichletProcessLaw_isProbabilityMeasure hθ ν₀
  let : BorelSpace (ProbabilityMeasure E) := probabilityMeasure_borelSpace
  let S : Finset ℕ := Finset.range N
  let a₀ : ℕ := a.1
  have ha₀S : a₀ ∈ S := Finset.mem_range.mpr a.2
  let s : Finset ℕ := S.erase a₀
  have ha₀s : a₀ ∉ s := Finset.notMem_erase a₀ S
  have hins : insert a₀ s = S := Finset.insert_erase ha₀S
  have hScard : S.card = s.card + 1 := by
    rw [← hins, Finset.card_insert_of_notMem ha₀s]
  let eFin : Fin N ≃ ↥S :=
    { toFun := fun i => ⟨i.1, Finset.mem_range.mpr i.2⟩
      invFun := fun i => ⟨i.1, Finset.mem_range.mp i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let ΦS : (↥S → E) → ℝ := fun x => Φ (fun i => x (eFin i))
  have hΦS_m : Measurable ΦS :=
    Φ.continuous.measurable.comp (Measurable.of_eval fun i => measurable_pi_apply (eFin i))
  have hΦS_b : ∀ x, |ΦS x| ≤ ‖Φ‖ := fun x => by
    rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm Φ _
  let putA (y₀ : E) (z : ↥s → E) (i : ↥S) : E :=
    if h : i.1 = a₀ then y₀ else z ⟨i.1, Finset.mem_erase.mpr ⟨h, i.2⟩⟩
  have hputA_m : Measurable (fun p : E × (↥s → E) => putA p.1 p.2) :=
    Measurable.of_eval fun i => by
      by_cases h : i.1 = a₀
      · have hf : (fun p : E × (↥s → E) => putA p.1 p.2 i) = Prod.fst := by
          funext p; simp [putA, h]
        rw [hf]; exact measurable_fst
      · have hf : (fun p : E × (↥s → E) => putA p.1 p.2 i) =
            (fun z => z ⟨i.1, Finset.mem_erase.mpr ⟨h, i.2⟩⟩) ∘ Prod.snd := by
          funext p; simp [putA, h]
        rw [hf]; exact (measurable_pi_apply _).comp measurable_snd
  have hcyl_Φ (μ : ProbabilityMeasure E) : cylEval Φ μ = cylEvalSet S ΦS μ := by
    have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun _ => (μ : Measure E)) eFin
    unfold cylEval cylEvalSet
    rw [← hmp.integral_comp']
    rfl
  let eSplit : (↥S → E) ≃ᵐ E × (↥s → E) :=
    (MeasurableEquiv.piCongrLeft (fun _ => E)
      (Equiv.subtypeEquivRight fun i => by rw [hins])).trans (piInsertEquiv a₀ s ha₀s)
  have hmpSplit (μ : ProbabilityMeasure E) :
      MeasurePreserving eSplit (Measure.pi fun _ : ↥S => (μ : Measure E))
        ((μ : Measure E).prod (Measure.pi fun _ : ↥s => (μ : Measure E))) :=
    (measurePreserving_piInsertEquiv (μ : Measure E) a₀ s ha₀s).comp
      (MeasureTheory.measurePreserving_piCongrLeft (fun _ => (μ : Measure E)) _)
  have hcyl_drop (f : (↥s → E) → ℝ) (hfm : Measurable f) {C : ℝ} (hfb : ∀ z, |f z| ≤ C)
      (μ : ProbabilityMeasure E) :
      cylEvalSet S (fun x => f (fun i => x ⟨i.1, Finset.mem_of_mem_erase i.2⟩)) μ =
        cylEvalSet s f μ := by
    unfold cylEvalSet
    have hpt : (fun x : ↥S → E => f (fun i => x ⟨i.1, Finset.mem_of_mem_erase i.2⟩)) =
        fun x => f (eSplit x).2 := by
      funext x; rfl
    rw [hpt, (hmpSplit μ).integral_comp' (g := fun p : E × (↥s → E) => f p.2)]
    have hInt : Integrable (fun p : E × (↥s → E) => f p.2)
        ((μ : Measure E).prod (Measure.pi fun _ : ↥s => (μ : Measure E))) :=
      (integrable_const C).mono' (hfm.comp measurable_snd).aestronglyMeasurable
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hfb p.2)
    rw [integral_prod _ hInt]
    simp [integral_const, Measure.real]
  have hΦS_sm : StronglyMeasurable
      (Function.uncurry (fun (y₀ : E) (z : ↥s → E) => ΦS (putA y₀ z))) :=
    (hΦS_m.comp hputA_m).stronglyMeasurable
  have hcyl_mut (μ : ProbabilityMeasure E) :
      cylEval (mutCoord ν₀ a Φ) μ =
        cylEvalSet s (fun z => ∫ y₀, ΦS (putA y₀ z) ∂(ν₀ : Measure E)) μ := by
    have hmut_m : Measurable (fun z : ↥s → E => ∫ y₀, ΦS (putA y₀ z) ∂(ν₀ : Measure E)) :=
      hΦS_sm.integral_prod_left.measurable
    have hmut_b : ∀ z, |∫ y₀, ΦS (putA y₀ z) ∂(ν₀ : Measure E)| ≤ ‖Φ‖ := fun z => by
      have hInt : Integrable (fun y₀ => ΦS (putA y₀ z)) (ν₀ : Measure E) :=
        (integrable_const ‖Φ‖).mono'
          (hΦS_m.comp (hputA_m.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
          (Eventually.of_forall fun y₀ => by rw [Real.norm_eq_abs]; exact hΦS_b _)
      calc |∫ y₀, ΦS (putA y₀ z) ∂(ν₀ : Measure E)|
          ≤ ∫ y₀, |ΦS (putA y₀ z)| ∂(ν₀ : Measure E) := abs_integral_le_integral_abs
        _ ≤ ∫ _, ‖Φ‖ ∂(ν₀ : Measure E) := integral_mono hInt.abs (integrable_const ‖Φ‖)
            (fun y₀ => hΦS_b _)
        _ = ‖Φ‖ := by simp
    have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun _ => (μ : Measure E)) eFin
    calc cylEval (mutCoord ν₀ a Φ) μ
        = cylEvalSet S (fun x => ∫ y₀, ΦS (putA y₀ (fun i =>
            x ⟨i.1, Finset.mem_of_mem_erase i.2⟩)) ∂(ν₀ : Measure E)) μ := by
          unfold cylEval cylEvalSet
          rw [← hmp.integral_comp']
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [mutCoord, ContinuousMap.coe_mk, ΦS]
          refine integral_congr_ae (Eventually.of_forall fun y₀ => ?_)
          refine congrArg Φ (funext fun i => ?_)
          by_cases hia : i = a
          · subst hia
            simp [putA, eFin, a₀]
          · have hne : i.1 ≠ a₀ := Fin.val_ne_of_ne hia
            simp only [Function.update_of_ne hia, putA, eFin, Equiv.coe_fn_mk, hne, ↓reduceDIte,
              MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, Equiv.coe_fn_symm_mk]
      _ = cylEvalSet s (fun z => ∫ y₀, ΦS (putA y₀ z) ∂(ν₀ : Measure E)) μ :=
          hcyl_drop _ hmut_m hmut_b μ
  have hcyl_copy (b : Fin N) (hba : b ≠ a) (μ : ProbabilityMeasure E) :
      cylEval (copyCoord b a Φ) μ =
        cylEvalSet s (fun z => ΦS (putA (z ⟨b.1, Finset.mem_erase.mpr
          ⟨Fin.val_ne_of_ne hba, Finset.mem_range.mpr b.2⟩⟩) z)) μ := by
    let b₀ : ↥s := ⟨b.1, Finset.mem_erase.mpr ⟨Fin.val_ne_of_ne hba, Finset.mem_range.mpr b.2⟩⟩
    have hpair : Measurable (fun z : ↥s → E => (z b₀, z)) :=
      (measurable_pi_apply b₀).prodMk measurable_id
    have hcopy_m : Measurable (fun z : ↥s → E => ΦS (putA (z b₀) z)) :=
      hΦS_m.comp (hputA_m.comp hpair)
    have hcopy_b : ∀ z, |ΦS (putA (z b₀) z)| ≤ ‖Φ‖ := fun z => hΦS_b _
    have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun _ => (μ : Measure E)) eFin
    calc cylEval (copyCoord b a Φ) μ
        = cylEvalSet S (fun x => ΦS (putA (x ⟨b.1, Finset.mem_range.mpr b.2⟩)
            (fun i => x ⟨i.1, Finset.mem_of_mem_erase i.2⟩))) μ := by
          unfold cylEval cylEvalSet
          rw [← hmp.integral_comp']
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [copyCoord, ContinuousMap.coe_mk, ΦS]
          refine congrArg Φ (funext fun i => ?_)
          by_cases hia : i = a
          · subst hia
            simp only [Function.update_self, putA, eFin, Equiv.coe_fn_mk, a₀, ↓reduceDIte,
              MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, Equiv.coe_fn_symm_mk]
          · have hne : i.1 ≠ a₀ := Fin.val_ne_of_ne hia
            simp only [Function.update_of_ne hia, putA, eFin, Equiv.coe_fn_mk, hne, ↓reduceDIte,
              MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, Equiv.coe_fn_symm_mk]
      _ = cylEvalSet s (fun z => ΦS (putA (z b₀) z)) μ :=
          hcyl_drop _ hcopy_m hcopy_b μ
  -- Reduce the integral of `singleCoordDirichletOp` to the CRP sum identity.
  have hInt_cyl (ψ : C(Fin N → E, ℝ)) : Integrable (cylEval ψ) (dirichletProcessLaw θ ν₀) :=
    (continuous_cylEval ψ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmain_eq :
      θ * (∫ μ, cylEval (mutCoord ν₀ a Φ) μ ∂dirichletProcessLaw θ ν₀) +
        ∑ b ∈ Finset.univ.erase a,
          (∫ μ, cylEval (copyCoord b a Φ) μ ∂dirichletProcessLaw θ ν₀) =
      (θ + (s.card : ℝ)) * (∫ μ, cylEval Φ μ ∂dirichletProcessLaw θ ν₀) := by
    have hLHS_mut :
        (∫ μ, cylEval (mutCoord ν₀ a Φ) μ ∂dirichletProcessLaw θ ν₀) =
          ∑ Q : Finpartition s, crpWeightSet θ s Q *
            blockEvalSet ν₀ s Q (fun z => ∫ y₀, ΦS (putA y₀ z) ∂(ν₀ : Measure E)) := by
      simp_rw [hcyl_mut]
      exact integral_cylEvalSet_dirichletProcessLaw hθ ν₀ s
        hΦS_sm.integral_prod_left.measurable
        (fun z => by
          have hInt : Integrable (fun y₀ => ΦS (putA y₀ z)) (ν₀ : Measure E) :=
            (integrable_const ‖Φ‖).mono'
              (hΦS_m.comp (hputA_m.comp
                (measurable_id.prodMk measurable_const))).aestronglyMeasurable
              (Eventually.of_forall fun y₀ => by rw [Real.norm_eq_abs]; exact hΦS_b _)
          calc |∫ y₀, ΦS (putA y₀ z) ∂(ν₀ : Measure E)|
              ≤ ∫ y₀, |ΦS (putA y₀ z)| ∂(ν₀ : Measure E) := abs_integral_le_integral_abs
            _ ≤ ∫ _, ‖Φ‖ ∂(ν₀ : Measure E) :=
                integral_mono hInt.abs (integrable_const ‖Φ‖) (fun y₀ => hΦS_b _)
            _ = ‖Φ‖ := by simp)
    have hLHS_copy_sum :
        (∑ b ∈ Finset.univ.erase a,
            (∫ μ, cylEval (copyCoord b a Φ) μ ∂dirichletProcessLaw θ ν₀)) =
          ∑ b₀ : ↥s, ∑ Q : Finpartition s, crpWeightSet θ s Q *
            blockEvalSet ν₀ s Q (fun z => ΦS (putA (z b₀) z)) := by
      refine (Finset.sum_nbij (fun b₀ : ↥s =>
          (⟨b₀.1, Finset.mem_range.mp (Finset.mem_of_mem_erase b₀.2)⟩ : Fin N)) ?_ ?_ ?_ ?_).symm
      · intro b₀ _
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro heq
        exact (Finset.mem_erase.mp b₀.2).1 (congrArg Fin.val heq)
      · intro b₁ _ b₂ _ heq
        exact Subtype.ext (congrArg Fin.val heq)
      · intro b hb
        have hba : b ≠ a := (Finset.mem_erase.mp hb).1
        have hbmem : b.1 ∈ s :=
          Finset.mem_erase.mpr ⟨Fin.val_ne_of_ne hba, Finset.mem_range.mpr b.2⟩
        exact ⟨⟨b.1, hbmem⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro b₀ _
        let b : Fin N := ⟨b₀.1, Finset.mem_range.mp (Finset.mem_of_mem_erase b₀.2)⟩
        have hba : b ≠ a := fun heq => (Finset.mem_erase.mp b₀.2).1 (congrArg Fin.val heq)
        have hpair : Measurable (fun z : ↥s → E => (z b₀, z)) :=
          (measurable_pi_apply b₀).prodMk measurable_id
        change (∑ Q : Finpartition s, crpWeightSet θ s Q *
            blockEvalSet ν₀ s Q (fun z => ΦS (putA (z b₀) z))) =
          ∫ μ, cylEval (copyCoord b a Φ) μ ∂dirichletProcessLaw θ ν₀
        simp_rw [hcyl_copy b hba]
        exact (integral_cylEvalSet_dirichletProcessLaw hθ ν₀ s
          (hΦS_m.comp (hputA_m.comp hpair)) (fun z => hΦS_b _)).symm
    have hRHS_Φ :
        (∫ μ, cylEval Φ μ ∂dirichletProcessLaw θ ν₀) =
          ∑ P : Finpartition S, crpWeightSet θ S P * blockEvalSet ν₀ S P ΦS := by
      simp_rw [hcyl_Φ]
      exact integral_cylEvalSet_dirichletProcessLaw hθ ν₀ S hΦS_m hΦS_b
    rw [hLHS_mut, hRHS_Φ, hLHS_copy_sum]
    -- Split RHS sum over `P : Finpartition S` into `{a₀} ∈ P.parts` and `{a₀} ∉ P.parts`.
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finpartition S))
      (fun P => {a₀} ∈ P.parts), mul_add]
    have hrising_step : rising θ S.card = rising θ s.card * (θ + (s.card : ℝ)) := by
      rw [hScard, add_comm, rising_add_nat]
      simp
    have hden_ne : θ + (s.card : ℝ) ≠ 0 :=
      (add_pos_of_pos_of_nonneg hθ (Nat.cast_nonneg s.card)).ne'
    congr 1
    · -- Part 1: `{a₀} ∈ P.parts` bijects with `Q : Finpartition s` via singleton extension.
      let extSing (Q : Finpartition s) : Finpartition S :=
        { parts := insert {a₀} Q.parts
          supIndep := by
            rw [Finset.supIndep_iff_pairwiseDisjoint]
            intro B₁ hB₁ B₂ hB₂ hne
            change Disjoint B₁ B₂
            rcases Finset.mem_insert.mp hB₁ with rfl | h1 <;>
            rcases Finset.mem_insert.mp hB₂ with rfl | h2
            · exact absurd rfl hne
            · rw [Finset.disjoint_singleton_left]; exact fun h => ha₀s (Q.le h2 h)
            · rw [Finset.disjoint_singleton_right]; exact fun h => ha₀s (Q.le h1 h)
            · exact Q.disjoint h1 h2 hne
          sup_parts := by
            ext i
            simp only [Finset.mem_sup, id_eq, Finset.mem_insert]
            constructor
            · rintro ⟨B, rfl | hB, hiB⟩
              · exact Finset.mem_singleton.mp hiB ▸ ha₀S
              · exact Finset.mem_of_mem_erase (Q.le hB hiB)
            · intro hiS
              by_cases hia : i = a₀
              · exact ⟨{a₀}, Or.inl rfl, hia ▸ Finset.mem_singleton_self a₀⟩
              · have his : i ∈ s := Finset.mem_erase.mpr ⟨hia, hiS⟩
                exact ⟨Q.part i, Or.inr (Q.part_mem.mpr his), Q.mem_part_self.mpr his⟩
          bot_notMem := by
            simp only [Finset.bot_eq_empty, Finset.mem_insert, not_or]
            exact ⟨(Finset.singleton_ne_empty a₀).symm, Q.bot_notMem⟩ }
      have hsing_not (Q : Finpartition s) : {a₀} ∉ Q.parts :=
        fun h => ha₀s (Q.le h (Finset.mem_singleton_self a₀))
      have hwt_sing (Q : Finpartition s) :
          (θ + (s.card : ℝ)) * crpWeightSet θ S (extSing Q) = θ * crpWeightSet θ s Q := by
        unfold crpWeightSet
        have hparts : (extSing Q).parts = insert {a₀} Q.parts := rfl
        rw [hparts, Finset.card_insert_of_notMem (hsing_not Q), pow_succ',
          Finset.prod_insert (hsing_not Q), Finset.card_singleton, hrising_step]
        simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul]
        rw [← mul_div_assoc, mul_comm (rising θ s.card), mul_div_mul_left _ _ hden_ne]
        ring
      have hblk_sing (Q : Finpartition s) :
          blockEvalSet ν₀ S (extSing Q) ΦS =
            blockEvalSet ν₀ s Q (fun z => ∫ y₀, ΦS (putA y₀ z) ∂(ν₀ : Measure E)) := by
        have hsing_mem : {a₀} ∈ (extSing Q).parts := Finset.mem_insert_self _ _
        let eP : ((extSing Q).parts → E) ≃ᵐ E × (Q.parts → E) :=
          { toFun := fun y => (y ⟨{a₀}, hsing_mem⟩,
              fun B => y ⟨B.1, Finset.mem_insert_of_mem B.2⟩)
            invFun := fun p B =>
              if h : B.1 = {a₀} then p.1
              else p.2 ⟨B.1, (Finset.mem_insert.mp B.2).resolve_left h⟩
            left_inv := fun y => by
              funext B
              by_cases h : B.1 = {a₀}
              · have hB : B = ⟨{a₀}, hsing_mem⟩ := Subtype.ext h
                subst hB; simp
              · simp [h]
            right_inv := fun ⟨y₀, y⟩ => by
              ext
              · simp
              · rename_i B
                have hne : B.1 ≠ {a₀} := fun h => hsing_not Q (h ▸ B.2)
                simp [hne]
            measurable_toFun :=
              (measurable_pi_apply _).prodMk
                (Measurable.of_eval fun B => measurable_pi_apply _)
            measurable_invFun := Measurable.of_eval fun B => by
              change Measurable fun p : E × (Q.parts → E) =>
                if h' : B.1 = {a₀} then p.1
                else p.2 ⟨B.1, (Finset.mem_insert.mp B.2).resolve_left h'⟩
              by_cases h : B.1 = {a₀}
              · have hf : (fun p : E × (Q.parts → E) =>
                    if h' : B.1 = {a₀} then p.1
                    else p.2 ⟨B.1, (Finset.mem_insert.mp B.2).resolve_left h'⟩) = Prod.fst := by
                  funext p; simp [h]
                rw [hf]; exact measurable_fst
              · have hf : (fun p : E × (Q.parts → E) =>
                    if h' : B.1 = {a₀} then p.1
                    else p.2 ⟨B.1, (Finset.mem_insert.mp B.2).resolve_left h'⟩) =
                    (fun y => y ⟨B.1, (Finset.mem_insert.mp B.2).resolve_left h⟩) ∘ Prod.snd := by
                  funext p; simp [h]
                rw [hf]; exact (measurable_pi_apply _).comp measurable_snd }
        have hmpP : MeasurePreserving eP
            (Measure.pi fun _ : (extSing Q).parts => (ν₀ : Measure E))
            ((ν₀ : Measure E).prod (Measure.pi fun _ : Q.parts => (ν₀ : Measure E))) := by
          refine ⟨eP.measurable, ?_⟩
          have hsym : ((ν₀ : Measure E).prod
              (Measure.pi fun _ : Q.parts => (ν₀ : Measure E))).map eP.symm =
              Measure.pi fun _ : (extSing Q).parts => (ν₀ : Measure E) := by
            symm
            refine Measure.pi_eq fun t ht => ?_
            have hpre : eP.symm ⁻¹' Set.univ.pi t =
                t ⟨{a₀}, hsing_mem⟩ ×ˢ
                  Set.univ.pi (fun B : Q.parts => t ⟨B.1, Finset.mem_insert_of_mem B.2⟩) := by
              ext ⟨y₀, y⟩
              simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, eP]
              constructor
              · intro h
                refine ⟨by simpa using h ⟨{a₀}, hsing_mem⟩, fun B => ?_⟩
                have hne : B.1 ≠ {a₀} := fun he => hsing_not Q (he ▸ B.2)
                simpa [hne] using h ⟨B.1, Finset.mem_insert_of_mem B.2⟩
              · rintro ⟨hy₀, hy⟩ B
                by_cases h : B.1 = {a₀}
                · have hB : B = ⟨{a₀}, hsing_mem⟩ := Subtype.ext h
                  subst hB; simpa using hy₀
                · simpa [h] using hy ⟨B.1, (Finset.mem_insert.mp B.2).resolve_left h⟩
            rw [Measure.map_apply eP.symm.measurable (MeasurableSet.univ_pi ht), hpre,
              Measure.prod_prod, Measure.pi_pi]
            let eOpt : Option Q.parts ≃ (extSing Q).parts :=
              { toFun := fun o => match o with
                  | none => ⟨{a₀}, hsing_mem⟩
                  | some B => ⟨B.1, Finset.mem_insert_of_mem B.2⟩
                invFun := fun B =>
                  if h : B.1 = {a₀} then none
                  else some ⟨B.1, (Finset.mem_insert.mp B.2).resolve_left h⟩
                left_inv := fun o => by
                  cases o with
                  | none => simp
                  | some B =>
                    have hne : B.1 ≠ {a₀} := fun he => hsing_not Q (he ▸ B.2)
                    simp [hne]
                right_inv := fun B => by
                  by_cases h : B.1 = {a₀}
                  · simp [h, Subtype.ext_iff]
                  · simp [h] }
            rw [← Fintype.prod_equiv eOpt _ _ (fun _ => rfl), Fintype.prod_option]
            rfl
          calc (Measure.pi fun _ : (extSing Q).parts => (ν₀ : Measure E)).map eP
              = (((ν₀ : Measure E).prod
                  (Measure.pi fun _ : Q.parts => (ν₀ : Measure E))).map eP.symm).map eP := by
                rw [hsym]
            _ = ((ν₀ : Measure E).prod (Measure.pi fun _ : Q.parts => (ν₀ : Measure E))).map
                  (eP ∘ eP.symm) := Measure.map_map eP.measurable eP.symm.measurable
            _ = (ν₀ : Measure E).prod (Measure.pi fun _ : Q.parts => (ν₀ : Measure E)) := by
                simp [Function.comp_def]
        have hlift (y : (extSing Q).parts → E) :
            blockLift S (extSing Q) y =
              putA (eP y).1 (blockLift s Q (eP y).2) := by
          funext ⟨i, hiS⟩
          by_cases hia : i = a₀
          · have hpart : (extSing Q).part a₀ = {a₀} :=
              (extSing Q).part_eq_of_mem hsing_mem (Finset.mem_singleton_self a₀)
            simp [blockLift, putA, eP, hia, hpart]
          · have his : i ∈ s := Finset.mem_erase.mpr ⟨hia, hiS⟩
            have hpart : (extSing Q).part i = Q.part i :=
              (extSing Q).part_eq_of_mem (Finset.mem_insert_of_mem (Q.part_mem.mpr his))
                (Q.mem_part_self.mpr his)
            simp [blockLift, putA, eP, hia, hpart]
        unfold blockEvalSet
        simp_rw [hlift]
        rw [hmpP.integral_comp'
          (g := fun p : E × (Q.parts → E) => ΦS (putA p.1 (blockLift s Q p.2)))]
        have hInt : Integrable
            (fun p : E × (Q.parts → E) => ΦS (putA p.1 (blockLift s Q p.2)))
            ((ν₀ : Measure E).prod (Measure.pi fun _ : Q.parts => (ν₀ : Measure E))) :=
          (integrable_const ‖Φ‖).mono'
            (hΦS_m.comp (hputA_m.comp (measurable_fst.prodMk
              ((measurable_blockLift s Q).comp measurable_snd)))).aestronglyMeasurable
            (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hΦS_b _)
        rw [integral_prod_symm _ hInt]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_nbij extSing ?_ ?_ ?_ ?_
      · intro Q _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩
      · intro Q₁ _ Q₂ _ heq
        apply Finpartition.ext
        have hp : insert {a₀} Q₁.parts = insert {a₀} Q₂.parts :=
          congrArg Finpartition.parts heq
        ext B
        have := Finset.ext_iff.mp hp B
        simp only [Finset.mem_insert] at this
        constructor
        · intro h1
          have hne : B ≠ {a₀} := fun h => hsing_not Q₁ (h ▸ h1)
          exact (this.mp (Or.inr h1)).resolve_left hne
        · intro h2
          have hne : B ≠ {a₀} := fun h => hsing_not Q₂ (h ▸ h2)
          exact (this.mpr (Or.inr h2)).resolve_left hne
      · intro P hP
        have hmem : {a₀} ∈ P.parts := (Finset.mem_filter.mp hP).2
        let Q : Finpartition s := (P.avoid {a₀}).copy (by simp [s, Finset.sdiff_singleton_eq_erase])
        refine ⟨Q, Finset.mem_univ _, ?_⟩
        apply Finpartition.ext
        ext B
        simp only [extSing, Q, Finpartition.copy, Finset.mem_insert, Finpartition.mem_avoid]
        constructor
        · rintro (rfl | ⟨C, hCP, hCle, rfl⟩)
          · exact hmem
          · have hnot : a₀ ∉ C := fun haC => by
              have hCeq : C = {a₀} :=
                (P.part_eq_of_mem hCP haC).symm.trans
                  (P.part_eq_of_mem hmem (Finset.mem_singleton_self a₀))
              exact hCle (hCeq ▸ le_rfl)
            rwa [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hnot]
        · intro hBP
          by_cases hBeq : B = {a₀}
          · exact Or.inl hBeq
          · right
            have hnot : a₀ ∉ B := fun haB => by
              have := (P.part_eq_of_mem hBP haB).symm.trans
                (P.part_eq_of_mem hmem (Finset.mem_singleton_self a₀))
              exact hBeq this
            refine ⟨B, hBP, fun hle => ?_, by
              rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hnot]⟩
            obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hBP
            exact hnot (Finset.mem_singleton.mp (hle hx) ▸ hx)
      · intro Q _
        conv_rhs => rw [← mul_assoc, hwt_sing Q, hblk_sing Q, mul_assoc]
    · -- Part 2: `{a₀} ∉ P.parts` bijects with `(Q, B : Q.parts)` and counts each `b ∈ B`.
      let insBlock (x : Σ Q : Finpartition s, Q.parts) : Finpartition S :=
        { parts := insert (insert a₀ x.2.1) (x.1.parts.erase x.2.1)
          supIndep := by
            rw [Finset.supIndep_iff_pairwiseDisjoint]
            intro B₁ hB₁ B₂ hB₂ hne
            change Disjoint B₁ B₂
            rcases Finset.mem_insert.mp hB₁ with rfl | h1 <;>
            rcases Finset.mem_insert.mp hB₂ with rfl | h2
            · exact absurd rfl hne
            · obtain ⟨h2ne, h2m⟩ := Finset.mem_erase.mp h2
              rw [Finset.disjoint_insert_left]
              exact ⟨fun h => ha₀s (x.1.le h2m h), x.1.disjoint x.2.2 h2m h2ne.symm⟩
            · obtain ⟨h1ne, h1m⟩ := Finset.mem_erase.mp h1
              rw [Finset.disjoint_insert_right]
              exact ⟨fun h => ha₀s (x.1.le h1m h), x.1.disjoint h1m x.2.2 h1ne⟩
            · exact x.1.disjoint (Finset.mem_erase.mp h1).2 (Finset.mem_erase.mp h2).2 hne
          sup_parts := by
            ext i
            simp only [Finset.mem_sup, id_eq, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨B, rfl | ⟨_, hBm⟩, hiB⟩
              · rcases Finset.mem_insert.mp hiB with rfl | hi2
                · exact ha₀S
                · exact Finset.mem_of_mem_erase (x.1.le x.2.2 hi2)
              · exact Finset.mem_of_mem_erase (x.1.le hBm hiB)
            · intro hiS
              by_cases hia : i = a₀
              · exact ⟨insert a₀ x.2.1, Or.inl rfl, hia ▸ Finset.mem_insert_self a₀ x.2.1⟩
              · have his : i ∈ s := Finset.mem_erase.mpr ⟨hia, hiS⟩
                by_cases hpart : x.1.part i = x.2.1
                · exact ⟨insert a₀ x.2.1, Or.inl rfl,
                    Finset.mem_insert_of_mem (hpart ▸ x.1.mem_part_self.mpr his)⟩
                · exact ⟨x.1.part i, Or.inr ⟨hpart, x.1.part_mem.mpr his⟩,
                    x.1.mem_part_self.mpr his⟩
          bot_notMem := by
            simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
            exact ⟨(Finset.insert_ne_empty a₀ x.2.1).symm, fun _ h => x.1.ne_empty h rfl⟩ }
      have hins_blk (x : Σ Q : Finpartition s, Q.parts) (b₀ : ↥s) (hb₀ : b₀.1 ∈ x.2.1) :
          blockEvalSet ν₀ S (insBlock x) ΦS =
            blockEvalSet ν₀ s x.1 (fun z => ΦS (putA (z b₀) z)) := by
        have hnot_ins : insert a₀ x.2.1 ∉ x.1.parts := fun h =>
          ha₀s (x.1.le h (Finset.mem_insert_self a₀ x.2.1))
        let eParts : x.1.parts ≃ (insBlock x).parts :=
          { toFun := fun C =>
              if hC : C.1 = x.2.1 then ⟨insert a₀ x.2.1, Finset.mem_insert_self _ _⟩
              else ⟨C.1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hC, C.2⟩)⟩
            invFun := fun D =>
              if hD : D.1 = insert a₀ x.2.1 then x.2
              else ⟨D.1, (Finset.mem_erase.mp
                ((Finset.mem_insert.mp D.2).resolve_left hD)).2⟩
            left_inv := fun C => by
              by_cases hC : C.1 = x.2.1
              · simp [hC, Subtype.ext_iff]
              · have hne : C.1 ≠ insert a₀ x.2.1 := fun h => hnot_ins (h ▸ C.2)
                simp [hC, hne]
            right_inv := fun D => by
              by_cases hD : D.1 = insert a₀ x.2.1
              · simp [hD, Subtype.ext_iff]
              · have hne : D.1 ≠ x.2.1 :=
                  (Finset.mem_erase.mp ((Finset.mem_insert.mp D.2).resolve_left hD)).1
                simp [hD, hne] }
        have hmpParts := MeasureTheory.measurePreserving_piCongrLeft
          (fun _ => (ν₀ : Measure E)) eParts
        unfold blockEvalSet
        rw [← hmpParts.integral_comp']
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        refine congrArg ΦS (funext fun ⟨i, hiS⟩ => ?_)
        have hpart_b0 : x.1.part b₀.1 = x.2.1 := x.1.part_eq_of_mem x.2.2 hb₀
        by_cases hia : i = a₀
        · have hp : (insBlock x).part a₀ = insert a₀ x.2.1 :=
            (insBlock x).part_eq_of_mem (Finset.mem_insert_self _ _)
              (Finset.mem_insert_self a₀ x.2.1)
          have hsub : (⟨(insBlock x).part a₀, (insBlock x).part_mem.mpr ha₀S⟩ :
              (insBlock x).parts) = eParts x.2 := by
            ext; simp [eParts, hp]
          simp only [blockLift, putA, hia, ↓reduceDIte]
          rw [hsub, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
          congr 1; exact Subtype.ext hpart_b0.symm
        · have his : i ∈ s := Finset.mem_erase.mpr ⟨hia, hiS⟩
          by_cases hpi : x.1.part i = x.2.1
          · have hp : (insBlock x).part i = insert a₀ x.2.1 :=
              (insBlock x).part_eq_of_mem (Finset.mem_insert_self _ _)
                (Finset.mem_insert_of_mem (hpi ▸ x.1.mem_part_self.mpr his))
            have hsub : (⟨(insBlock x).part i, (insBlock x).part_mem.mpr hiS⟩ :
                (insBlock x).parts) = eParts ⟨x.1.part i, x.1.part_mem.mpr his⟩ := by
              ext; simp [eParts, hp, hpi]
            simp only [blockLift, putA, hia, ↓reduceDIte, hsub, MeasurableEquiv.coe_piCongrLeft,
              Equiv.piCongrLeft_apply_apply]
          · have hmem_er : x.1.part i ∈ x.1.parts.erase x.2.1 :=
              Finset.mem_erase.mpr ⟨hpi, x.1.part_mem.mpr his⟩
            have hp : (insBlock x).part i = x.1.part i :=
              (insBlock x).part_eq_of_mem (Finset.mem_insert_of_mem hmem_er)
                (x.1.mem_part_self.mpr his)
            have hsub : (⟨(insBlock x).part i, (insBlock x).part_mem.mpr hiS⟩ :
                (insBlock x).parts) = eParts ⟨x.1.part i, x.1.part_mem.mpr his⟩ := by
              apply Subtype.ext
              dsimp only [eParts, Equiv.coe_fn_mk]
              simp only [hpi, ↓reduceDIte]
              exact hp
            simp only [blockLift, putA, hia, ↓reduceDIte, hsub, MeasurableEquiv.coe_piCongrLeft,
              Equiv.piCongrLeft_apply_apply]
      have hins_wt (x : Σ Q : Finpartition s, Q.parts) :
          (θ + (s.card : ℝ)) * crpWeightSet θ S (insBlock x) =
            (x.2.1.card : ℝ) * crpWeightSet θ s x.1 := by
        unfold crpWeightSet
        have ha₀x2 : a₀ ∉ x.2.1 := fun h => ha₀s (x.1.le x.2.2 h)
        have hnot_ins : insert a₀ x.2.1 ∉ x.1.parts.erase x.2.1 := fun h =>
          ha₀s (x.1.le (Finset.mem_erase.mp h).2 (Finset.mem_insert_self a₀ x.2.1))
        have hparts : (insBlock x).parts = insert (insert a₀ x.2.1) (x.1.parts.erase x.2.1) := rfl
        have hcard_parts : (insBlock x).parts.card = x.1.parts.card := by
          rw [hparts, Finset.card_insert_of_notMem hnot_ins, Finset.card_erase_of_mem x.2.2,
            Nat.sub_add_cancel (Finset.card_pos.mpr ⟨x.2.1, x.2.2⟩)]
        have hne_pos : 0 < x.2.1.card := (x.1.nonempty_of_mem_parts x.2.2).card_pos
        have hprod_parts :
            (∏ C ∈ (insBlock x).parts, ((C.card - 1).factorial : ℝ)) =
              (x.2.1.card : ℝ) * ∏ C ∈ x.1.parts, ((C.card - 1).factorial : ℝ) := by
          rw [hparts, Finset.prod_insert hnot_ins, Finset.card_insert_of_notMem ha₀x2,
            Nat.add_sub_cancel, ← Finset.mul_prod_erase x.1.parts _ x.2.2]
          have hfac : ((x.2.1.card.factorial : ℝ)) =
              (x.2.1.card : ℝ) * ((x.2.1.card - 1).factorial : ℝ) := by
            have hnat : x.2.1.card.factorial = x.2.1.card * (x.2.1.card - 1).factorial := by
              obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne_pos.ne'
              simp [hk, Nat.factorial_succ]
            exact_mod_cast hnat
          rw [hfac]
          ring
        rw [hcard_parts, hprod_parts, hrising_step]
        rw [← mul_div_assoc, mul_comm (rising θ s.card), mul_div_mul_left _ _ hden_ne]
        ring
      have hLHS_sigma :
          (∑ b₀ : ↥s, ∑ Q : Finpartition s, crpWeightSet θ s Q *
              blockEvalSet ν₀ s Q (fun z => ΦS (putA (z b₀) z))) =
            ∑ x : (Σ Q : Finpartition s, Q.parts),
              (x.2.1.card : ℝ) * crpWeightSet θ s x.1 * blockEvalSet ν₀ S (insBlock x) ΦS := by
        rw [Finset.sum_comm, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun Q _ => ?_
        have hsplit_s :
            (∑ b₀ : ↥s, crpWeightSet θ s Q *
                blockEvalSet ν₀ s Q (fun z => ΦS (putA (z b₀) z))) =
              ∑ B : Q.parts, ∑ b ∈ B.1.attach,
                crpWeightSet θ s Q *
                  blockEvalSet ν₀ s Q (fun z => ΦS (putA (z ⟨b.1, Q.le B.2 b.2⟩) z)) := by
          have h1 : (∑ b₀ : ↥s, crpWeightSet θ s Q *
                blockEvalSet ν₀ s Q (fun z => ΦS (putA (z b₀) z))) =
              ∑ b ∈ s.attach, crpWeightSet θ s Q *
                blockEvalSet ν₀ s Q (fun z => ΦS (putA (z b) z)) := rfl
          rw [h1]
          let f_s (n : ℕ) : ℝ :=
            if hn : n ∈ s then
              crpWeightSet θ s Q * blockEvalSet ν₀ s Q (fun z => ΦS (putA (z ⟨n, hn⟩) z))
            else 0
          have hattach_s : (∑ b ∈ s.attach, crpWeightSet θ s Q *
                blockEvalSet ν₀ s Q (fun z => ΦS (putA (z b) z))) = ∑ n ∈ s, f_s n := by
            rw [← Finset.sum_attach s f_s]
            refine Finset.sum_congr rfl fun b _ => by simp [f_s, b.2]
          rw [hattach_s]
          conv_lhs => rw [← Q.biUnion_parts]
          rw [Finset.sum_biUnion (fun B₁ hB₁ B₂ hB₂ hne => Q.disjoint hB₁ hB₂ hne),
            ← Finset.sum_attach Q.parts]
          refine Finset.sum_congr rfl fun B _ => ?_
          simp only [id_eq]
          rw [← Finset.sum_attach B.1 f_s]
          refine Finset.sum_congr rfl fun b _ => by simp [f_s, Q.le B.2 b.2]
        rw [hsplit_s]
        refine Finset.sum_congr rfl fun B _ => ?_
        have hconst : ∀ b ∈ B.1.attach,
            crpWeightSet θ s Q *
              blockEvalSet ν₀ s Q (fun z => ΦS (putA (z ⟨b.1, Q.le B.2 b.2⟩) z)) =
            crpWeightSet θ s Q * blockEvalSet ν₀ S (insBlock ⟨Q, B⟩) ΦS := by
          intro b _
          rw [hins_blk ⟨Q, B⟩ ⟨b.1, Q.le B.2 b.2⟩ b.2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
        ring
      rw [hLHS_sigma, Finset.mul_sum]
      refine Finset.sum_nbij insBlock ?_ ?_ ?_ ?_
      · intro x _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro hmem
        simp only [insBlock, Finset.mem_insert, Finset.mem_erase] at hmem
        rcases hmem with h1 | ⟨_, h2⟩
        · obtain ⟨y, hy⟩ := x.1.nonempty_of_mem_parts x.2.2
          have hy' : y ∈ ({a₀} : Finset ℕ) := h1 ▸ Finset.mem_insert_of_mem hy
          exact ha₀s (Finset.mem_singleton.mp hy' ▸ x.1.le x.2.2 hy)
        · exact ha₀s (x.1.le h2 (Finset.mem_singleton_self a₀))
      · intro x₁ _ x₂ _ heq
        have hpart (x : Σ Q : Finpartition s, Q.parts) : (insBlock x).part a₀ = insert a₀ x.2.1 :=
          (insBlock x).part_eq_of_mem (Finset.mem_insert_self _ _) (Finset.mem_insert_self a₀ _)
        have hB1 : x₁.2.1 = x₂.2.1 := by
          have ha₁ : a₀ ∉ x₁.2.1 := fun h => ha₀s (x₁.1.le x₁.2.2 h)
          have ha₂ : a₀ ∉ x₂.2.1 := fun h => ha₀s (x₂.1.le x₂.2.2 h)
          have hp : insert a₀ x₁.2.1 = insert a₀ x₂.2.1 := by
            rw [← hpart x₁, ← hpart x₂, heq]
          rw [← Finset.erase_insert ha₁, ← Finset.erase_insert ha₂, hp]
        have hQ1 : x₁.1 = x₂.1 := by
          have hrecover (x : Σ Q : Finpartition s, Q.parts) :
              ((insBlock x).avoid {a₀}).copy (by simp [s, Finset.sdiff_singleton_eq_erase]) =
                x.1 := by
            apply Finpartition.ext
            ext D
            simp only [Finpartition.copy, Finpartition.mem_avoid, insBlock, Finset.mem_insert,
              Finset.mem_erase]
            constructor
            · rintro ⟨E', rfl | ⟨_, hE'⟩, _, rfl⟩
              · rw [Finset.sdiff_singleton_eq_erase,
                  Finset.erase_insert (fun h => ha₀s (x.1.le x.2.2 h))]
                exact x.2.2
              · rw [Finset.sdiff_singleton_eq_erase,
                  Finset.erase_eq_of_notMem (fun h => ha₀s (x.1.le hE' h))]
                exact hE'
            · intro hDx
              by_cases hD2 : D = x.2.1
              · refine ⟨insert a₀ x.2.1, Or.inl rfl, fun hle => ?_, ?_⟩
                · obtain ⟨y, hy⟩ := x.1.nonempty_of_mem_parts x.2.2
                  exact ha₀s (Finset.mem_singleton.mp
                    (hle (Finset.mem_insert_of_mem hy)) ▸ x.1.le x.2.2 hy)
                · rw [Finset.sdiff_singleton_eq_erase,
                    Finset.erase_insert (fun h => ha₀s (x.1.le x.2.2 h)), hD2]
              · refine ⟨D, Or.inr ⟨hD2, hDx⟩, fun hle => ?_, ?_⟩
                · obtain ⟨y, hy⟩ := x.1.nonempty_of_mem_parts hDx
                  exact ha₀s (Finset.mem_singleton.mp (hle hy) ▸ x.1.le hDx hy)
                · rw [Finset.sdiff_singleton_eq_erase,
                    Finset.erase_eq_of_notMem (fun h => ha₀s (x.1.le hDx h))]
          rw [← hrecover x₁, ← hrecover x₂, heq]
        rcases x₁ with ⟨Q₁, B₁⟩
        rcases x₂ with ⟨Q₂, B₂⟩
        dsimp only at hQ1 hB1
        subst hQ1
        exact congrArg (Sigma.mk Q₁) (Subtype.ext hB1)
      · intro P hP
        have hnot : {a₀} ∉ P.parts := (Finset.mem_filter.mp hP).2
        let Q : Finpartition s :=
          (P.avoid {a₀}).copy (by simp [s, Finset.sdiff_singleton_eq_erase])
        have hBQ : (P.part a₀).erase a₀ ∈ Q.parts := by
          simp only [Q, Finpartition.copy, Finpartition.mem_avoid]
          have hnotle : ¬ P.part a₀ ≤ {a₀} := fun hle => by
            have heq : P.part a₀ = {a₀} := le_antisymm hle
              (Finset.singleton_subset_iff.mpr (P.mem_part_self.mpr ha₀S))
            exact hnot (heq ▸ P.part_mem.mpr ha₀S)
          exact ⟨P.part a₀, P.part_mem.mpr ha₀S, hnotle,
            Finset.sdiff_singleton_eq_erase a₀ (P.part a₀)⟩
        refine ⟨⟨Q, ⟨(P.part a₀).erase a₀, hBQ⟩⟩, Finset.mem_univ _, ?_⟩
        apply Finpartition.ext
        ext D
        simp only [insBlock, Finset.mem_insert, Finset.mem_erase,
          Finset.insert_erase (P.mem_part_self.mpr ha₀S)]
        constructor
        · rintro (rfl | ⟨hne, hDQ⟩)
          · exact P.part_mem.mpr ha₀S
          · simp only [Q, Finpartition.copy, Finpartition.mem_avoid] at hDQ
            obtain ⟨E', hEP, _, rfl⟩ := hDQ
            by_cases haE : a₀ ∈ E'
            · exfalso
              have hEq : E' = P.part a₀ := (P.part_eq_of_mem hEP haE).symm
              exact hne (by rw [Finset.sdiff_singleton_eq_erase, hEq])
            · rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem haE]
              exact hEP
        · intro hDP
          by_cases haD : a₀ ∈ D
          · exact Or.inl (P.part_eq_of_mem hDP haD).symm
          · right
            refine ⟨?_, ?_⟩
            · intro hDeq
              obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts hDP
              have hyP : y ∈ P.part a₀ := Finset.mem_of_mem_erase (hDeq ▸ hy)
              have hEq : D = P.part a₀ :=
                (P.part_eq_of_mem hDP hy).symm.trans
                  (P.part_eq_of_mem (P.part_mem.mpr ha₀S) hyP)
              exact haD (hEq ▸ P.mem_part_self.mpr ha₀S)
            · simp only [Q, Finpartition.copy, Finpartition.mem_avoid]
              refine ⟨D, hDP, fun hle => ?_, by
                rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem haD]⟩
              obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts hDP
              exact haD (Finset.mem_singleton.mp (hle hy) ▸ hy)
      · intro x _
        conv_rhs => rw [← mul_assoc, hins_wt x]
  have hsingle_int :
      (∫ μ, singleCoordDirichletOp θ ν₀ a Φ μ ∂dirichletProcessLaw θ ν₀) =
        (θ / 2) * ((∫ μ, cylEval (mutCoord ν₀ a Φ) μ ∂dirichletProcessLaw θ ν₀) -
          (∫ μ, cylEval Φ μ ∂dirichletProcessLaw θ ν₀)) +
        (1 / 2 : ℝ) * ∑ b ∈ Finset.univ.erase a,
          ((∫ μ, cylEval (copyCoord b a Φ) μ ∂dirichletProcessLaw θ ν₀) -
            (∫ μ, cylEval Φ μ ∂dirichletProcessLaw θ ν₀)) := by
    unfold singleCoordDirichletOp
    have hI1 : Integrable (fun μ => (θ / 2) * (cylEval (mutCoord ν₀ a Φ) μ - cylEval Φ μ))
        (dirichletProcessLaw θ ν₀) := ((hInt_cyl _).sub (hInt_cyl _)).const_mul _
    have hI2 : Integrable
        (fun μ => (1 / 2 : ℝ) * ∑ b ∈ Finset.univ.erase a,
          (cylEval (copyCoord b a Φ) μ - cylEval Φ μ))
        (dirichletProcessLaw θ ν₀) :=
      (integrable_finsetSum _ fun b _ => (hInt_cyl _).sub (hInt_cyl _)).const_mul _
    rw [integral_add hI1 hI2, integral_const_mul, integral_sub (hInt_cyl _) (hInt_cyl _),
      integral_const_mul,
      integral_finsetSum (f := fun b μ => cylEval (copyCoord b a Φ) μ - cylEval Φ μ)
        _ (fun b _ => (hInt_cyl _).sub (hInt_cyl _))]
    congr 2
    refine Finset.sum_congr rfl fun b _ => integral_sub (hInt_cyl _) (hInt_cyl _)
  have hcard_erase : ((Finset.univ.erase a : Finset (Fin N)).card : ℝ) = (s.card : ℝ) := by
    have h1 : (Finset.univ.erase a : Finset (Fin N)).card = N - 1 := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ a)]
    have h2 : s.card = N - 1 := by
      simp [s, S, Finset.card_erase_of_mem ha₀S]
    rw [h1, h2]
  rw [hsingle_int, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_erase]
  linarith [hmain_eq]

/-- Source: ethier_kurtz1986, ch. 10, sec. 4; ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem integral_fvNeutralGen_mul_dirichletProcessLaw {θ : ℝ} (hθ : 0 < θ)
    (ν₀ : ProbabilityMeasure E) {m n : ℕ} (φ : C(Fin m → E, ℝ)) (ψ : C(Fin n → E, ℝ)) :
    (∫ μ, fvNeutralGen θ ν₀ φ μ * cylEval ψ μ ∂dirichletProcessLaw θ ν₀) =
      -(1 / 2 : ℝ) * ∫ μ, fvCarreDuChamp φ ψ μ ∂dirichletProcessLaw θ ν₀ := by
  let : IsProbabilityMeasure (dirichletProcessLaw θ ν₀) :=
    dirichletProcessLaw_isProbabilityMeasure hθ ν₀
  let : BorelSpace (ProbabilityMeasure E) := probabilityMeasure_borelSpace
  have hInt1 : Integrable (fun μ => fvNeutralGen θ ν₀ φ μ * cylEval ψ μ)
      (dirichletProcessLaw θ ν₀) :=
    ((continuous_fvNeutralGen θ ν₀ φ).mul (continuous_cylEval ψ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hInt2 : Integrable (fun μ => (1 / 2 : ℝ) * fvCarreDuChamp φ ψ μ)
      (dirichletProcessLaw θ ν₀) :=
    (continuous_const.mul (continuous_fvCarreDuChamp φ ψ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hInt3 (j : Fin m) :
      Integrable (singleCoordDirichletOp θ ν₀ (Fin.castAdd n j) (tensorCyl φ ψ))
        (dirichletProcessLaw θ ν₀) := by
    have hc : Continuous (singleCoordDirichletOp θ ν₀ (Fin.castAdd n j) (tensorCyl φ ψ)) :=
      (continuous_const.mul ((continuous_cylEval _).sub (continuous_cylEval _))).add
        (continuous_const.mul (continuous_finsetSum _ fun b _ =>
          (continuous_cylEval _).sub (continuous_cylEval _)))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum0 :
      (∫ μ, (fvNeutralGen θ ν₀ φ μ * cylEval ψ μ + (1 / 2 : ℝ) * fvCarreDuChamp φ ψ μ)
        ∂dirichletProcessLaw θ ν₀) = 0 := by
    simp_rw [fvNeutralGen_mul_add_half_carreDuChamp]
    rw [integral_finsetSum _ (fun j _ => hInt3 j)]
    refine Finset.sum_eq_zero fun j _ =>
      integral_singleCoordDirichletOp_dirichletProcessLaw hθ ν₀ (Fin.castAdd n j) (tensorCyl φ ψ)
  rw [integral_add hInt1 hInt2, integral_const_mul] at hsum0
  linarith

/-- Source: ethier_kurtz1986, ch. 10, sec. 4;
ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.1). -/
theorem neutralFV_dirichletProcess_generator_invariant {θ : ℝ} (hθ : 0 < θ)
    (ν₀ : ProbabilityMeasure E) {m : ℕ} (φ : C(Fin m → E, ℝ)) :
    (∫ μ, fvNeutralGen θ ν₀ φ μ ∂dirichletProcessLaw θ ν₀) = 0 := by
  have h := integral_fvNeutralGen_mul_dirichletProcessLaw hθ ν₀ φ
    (ContinuousMap.const (Fin 0 → E) (1 : ℝ))
  have h1 (μ : ProbabilityMeasure E) :
      cylEval (ContinuousMap.const (Fin 0 → E) (1 : ℝ)) μ = 1 := by simp [cylEval]
  have h2 (μ : ProbabilityMeasure E) :
      fvCarreDuChamp φ (ContinuousMap.const (Fin 0 → E) (1 : ℝ)) μ = 0 := by simp [fvCarreDuChamp]
  simp_rw [h1, mul_one, h2, integral_zero, mul_zero] at h
  exact h

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eqs. (1.2)–(1.3). -/
theorem selectedFV_fertilityTilted_generator_invariant {θ : ℝ} (hθ : 0 < θ)
    (ν₀ : ProbabilityMeasure E) {σ : C(E × E, ℝ)} (hσsym : ∀ x y, σ (x, y) = σ (y, x))
    {m : ℕ} (φ : C(Fin m → E, ℝ)) :
    (∫ μ, fvGenerator θ ν₀ σ φ μ ∂fertilityTiltedDirichletLaw θ ν₀ σ) = 0 := by
  let : IsProbabilityMeasure (dirichletProcessLaw θ ν₀) :=
    dirichletProcessLaw_isProbabilityMeasure hθ ν₀
  let : BorelSpace (ProbabilityMeasure E) := probabilityMeasure_borelSpace
  let F : C(ProbabilityMeasure E, ℝ) :=
    ⟨fvGenerator θ ν₀ σ φ, continuous_fvGenerator θ ν₀ σ φ⟩
  change (∫ μ, F μ ∂fertilityTiltedDirichletLaw θ ν₀ σ) = 0
  rw [integral_fertilityTiltedDirichletLaw hθ ν₀ σ F]
  suffices hzero :
      (∫ μ, fvGenerator θ ν₀ σ φ μ * Real.exp (pairEval σ μ) ∂dirichletProcessLaw θ ν₀) = 0 by
    change (fertilityPartitionFn θ ν₀ σ)⁻¹ *
      (∫ μ, fvGenerator θ ν₀ σ φ μ * Real.exp (pairEval σ μ) ∂dirichletProcessLaw θ ν₀) = 0
    rw [hzero, mul_zero]
  let a : ℕ → ℝ := fun k =>
    ∫ μ, fvNeutralGen θ ν₀ φ μ * ((pairEval σ μ) ^ k / (k.factorial : ℝ))
      ∂dirichletProcessLaw θ ν₀
  let b : ℕ → ℝ := fun k =>
    ∫ μ, fvSelGen σ φ μ * ((pairEval σ μ) ^ k / (k.factorial : ℝ))
      ∂dirichletProcessLaw θ ν₀
  let C : ℝ := ((m : ℝ) * m + |θ| * m + 2 * m * ‖σ‖) * ‖φ‖
  have hC0 : 0 ≤ C :=
    mul_nonneg (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg m))
      (mul_nonneg (abs_nonneg θ) (Nat.cast_nonneg m)))
      (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg m)) (norm_nonneg σ)))
      (norm_nonneg φ)
  let term : ℕ → ProbabilityMeasure E → ℝ := fun k μ =>
    fvGenerator θ ν₀ σ φ μ * ((pairEval σ μ) ^ k / (k.factorial : ℝ))
  have hterm_norm (k : ℕ) (μ : ProbabilityMeasure E) :
      ‖term k μ‖ ≤ C * (‖σ‖ ^ k / (k.factorial : ℝ)) := by
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    exact mul_le_mul (abs_fvGenerator_le θ ν₀ σ φ μ)
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (abs_pairEval_le σ μ) k)
        (Nat.cast_nonneg _))
      (div_nonneg (pow_nonneg (abs_nonneg _) k) (Nat.cast_nonneg _)) hC0
  have hterm_int (k : ℕ) : Integrable (term k) (dirichletProcessLaw θ ν₀) :=
    ((continuous_fvGenerator θ ν₀ σ φ).mul
      (((continuous_pairEval σ).pow k).div_const _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsummable_bd : Summable (fun k : ℕ => C * (‖σ‖ ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ‖σ‖).mul_left C
  have hhasSum :
      HasSum (fun k : ℕ => ∫ μ, term k μ ∂dirichletProcessLaw θ ν₀)
        (∫ μ, fvGenerator θ ν₀ σ φ μ * Real.exp (pairEval σ μ) ∂dirichletProcessLaw θ ν₀) := by
    have hpt (μ : ProbabilityMeasure E) :
        HasSum (fun k : ℕ => term k μ) (fvGenerator θ ν₀ σ φ μ * Real.exp (pairEval σ μ)) := by
      have htsum : Real.exp (pairEval σ μ) =
          ∑' k : ℕ, (pairEval σ μ) ^ k / (k.factorial : ℝ) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      have hexp : HasSum (fun k : ℕ => (pairEval σ μ) ^ k / (k.factorial : ℝ))
          (Real.exp (pairEval σ μ)) :=
        htsum ▸ (Real.summable_pow_div_factorial (pairEval σ μ)).hasSum
      exact hexp.mul_left (fvGenerator θ ν₀ σ φ μ)
    exact hasSum_integral_of_dominated_convergence
      (fun k _ => C * (‖σ‖ ^ k / (k.factorial : ℝ)))
      (fun k => (hterm_int k).aestronglyMeasurable)
      (fun k => Eventually.of_forall fun μ => hterm_norm k μ)
      (Eventually.of_forall fun _ => hsummable_bd)
      (integrable_const _)
      (Eventually.of_forall hpt)
  have hterm_split (k : ℕ) :
      (∫ μ, term k μ ∂dirichletProcessLaw θ ν₀) = a k + b k := by
    have hIntA : Integrable
        (fun μ => fvNeutralGen θ ν₀ φ μ * ((pairEval σ μ) ^ k / (k.factorial : ℝ)))
        (dirichletProcessLaw θ ν₀) :=
      ((continuous_fvNeutralGen θ ν₀ φ).mul
        (((continuous_pairEval σ).pow k).div_const _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hIntB : Integrable
        (fun μ => fvSelGen σ φ μ * ((pairEval σ μ) ^ k / (k.factorial : ℝ)))
        (dirichletProcessLaw θ ν₀) :=
      ((continuous_fvSelGen σ φ).mul
        (((continuous_pairEval σ).pow k).div_const _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have heq : term k = fun μ =>
        fvNeutralGen θ ν₀ φ μ * ((pairEval σ μ) ^ k / (k.factorial : ℝ)) +
        fvSelGen σ φ μ * ((pairEval σ μ) ^ k / (k.factorial : ℝ)) := by
      funext μ; simp [term, fvGenerator, add_mul]
    rw [heq, integral_add hIntA hIntB]
  have ha0 : a 0 = 0 := by
    simp only [a, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    exact neutralFV_dirichletProcess_generator_invariant hθ ν₀ φ
  have hrel (k : ℕ) : a (k + 1) = -b k := by
    have hstep1 :
        a (k + 1) = (((k + 1).factorial : ℝ))⁻¹ *
          ∫ μ, fvNeutralGen θ ν₀ φ μ * cylEval (pairPowCyl σ (k + 1)) μ
            ∂dirichletProcessLaw θ ν₀ := by
      simp_rw [cylEval_pairPowCyl, a, div_eq_inv_mul, ← mul_assoc,
        mul_comm (fvNeutralGen θ ν₀ φ _), mul_assoc, integral_const_mul]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun μ => by ring)
    rw [hstep1, integral_fvNeutralGen_mul_dirichletProcessLaw hθ ν₀ φ (pairPowCyl σ (k + 1))]
    simp_rw [fvCarreDuChamp_pairPowCyl hσsym φ k]
    have hfac : (((k + 1).factorial : ℝ)) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    have hcoeff :
        (((k + 1).factorial : ℝ))⁻¹ * (-(1 / 2 : ℝ) * (2 * ((k : ℝ) + 1))) =
          -(k.factorial : ℝ)⁻¹ := by
      have hk1 : ((k : ℝ) + 1) ≠ 0 := (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) one_pos).ne'
      rw [hfac, mul_inv]
      calc ((k : ℝ) + 1)⁻¹ * (k.factorial : ℝ)⁻¹ * (-(1 / 2 : ℝ) * (2 * ((k : ℝ) + 1)))
          = -((((k : ℝ) + 1)⁻¹ * ((k : ℝ) + 1)) * (k.factorial : ℝ)⁻¹) := by ring
        _ = -(k.factorial : ℝ)⁻¹ := by rw [inv_mul_cancel₀ hk1, one_mul]
    have hpull :
        (∫ μ, 2 * ((k : ℝ) + 1) * fvSelGen σ φ μ * (pairEval σ μ) ^ k
          ∂dirichletProcessLaw θ ν₀) =
          (2 * ((k : ℝ) + 1)) *
            ∫ μ, fvSelGen σ φ μ * (pairEval σ μ) ^ k ∂dirichletProcessLaw θ ν₀ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun μ => by ring)
    rw [hpull, ← mul_assoc (-(1 / 2 : ℝ)), ← mul_assoc, hcoeff, neg_mul, ← integral_const_mul]
    simp only [b, div_eq_inv_mul]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun μ => by ring)
  have hpartial (N : ℕ) :
      (∑ k ∈ Finset.range (N + 1), (a k + b k)) = b N := by
    induction N with
    | zero => simp [ha0]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hrel N]
      ring
  have hb_tendsto : Tendsto b atTop (𝓝 0) := by
    have hb_norm (k : ℕ) : |b k| ≤ (2 * (m : ℝ) * ‖σ‖ * ‖φ‖) * (‖σ‖ ^ k / (k.factorial : ℝ)) := by
      have hInt : Integrable
          (fun μ => fvSelGen σ φ μ * ((pairEval σ μ) ^ k / (k.factorial : ℝ)))
          (dirichletProcessLaw θ ν₀) :=
        ((continuous_fvSelGen σ φ).mul
          (((continuous_pairEval σ).pow k).div_const _)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc |b k|
          ≤ ∫ μ, |fvSelGen σ φ μ * ((pairEval σ μ) ^ k / (k.factorial : ℝ))|
              ∂dirichletProcessLaw θ ν₀ := abs_integral_le_integral_abs
        _ ≤ ∫ _, (2 * (m : ℝ) * ‖σ‖ * ‖φ‖) * (‖σ‖ ^ k / (k.factorial : ℝ))
              ∂dirichletProcessLaw θ ν₀ := by
            refine integral_mono hInt.abs (integrable_const _) fun μ => ?_
            rw [abs_mul, abs_div, abs_pow, Nat.abs_cast]
            exact mul_le_mul (abs_fvSelGen_le σ φ μ)
              (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (abs_pairEval_le σ μ) k)
                (Nat.cast_nonneg _))
              (div_nonneg (pow_nonneg (abs_nonneg _) k) (Nat.cast_nonneg _))
              (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg m))
                (norm_nonneg σ)) (norm_nonneg φ))
        _ = (2 * (m : ℝ) * ‖σ‖ * ‖φ‖) * (‖σ‖ ^ k / (k.factorial : ℝ)) := by simp
    have hzero_lim : Tendsto (fun k : ℕ =>
        (2 * (m : ℝ) * ‖σ‖ * ‖φ‖) * (‖σ‖ ^ k / (k.factorial : ℝ))) atTop (𝓝 0) := by
      simpa using ((Real.summable_pow_div_factorial ‖σ‖).tendsto_atTop_zero).const_mul
        (2 * (m : ℝ) * ‖σ‖ * ‖φ‖)
    exact squeeze_zero_norm (fun k => by rw [Real.norm_eq_abs]; exact hb_norm k) hzero_lim
  have hsum_lim :
      Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), ∫ μ, term k μ ∂dirichletProcessLaw θ ν₀)
        atTop (𝓝 (∫ μ, fvGenerator θ ν₀ σ φ μ * Real.exp (pairEval σ μ)
          ∂dirichletProcessLaw θ ν₀)) :=
    (hhasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hsum_lim0 :
      Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), ∫ μ, term k μ ∂dirichletProcessLaw θ ν₀)
        atTop (𝓝 0) := by
    simp_rw [hterm_split, hpartial]
    exact hb_tendsto
  exact tendsto_nhds_unique hsum_lim hsum_lim0

end FVGeneratorInvariance

/-! ## Measure-valued Fleming–Viot martingale problem and dual uniqueness -/

section FVMartingaleProblem

variable {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem ext_fvPathLaw_of_fdd {P Q : Measure C(ℝ≥0, ProbabilityMeasure E)}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ (k : ℕ) (t : Fin k → ℝ≥0) (H : C(Fin k → ProbabilityMeasure E, ℝ)),
      (∫ w, H (fun j => w (t j)) ∂P) = ∫ w, H (fun j => w (t j)) ∂Q) :
    P = Q := by
  let : BorelSpace (ProbabilityMeasure E) := probabilityMeasure_borelSpace
  let : SecondCountableTopology (ProbabilityMeasure E) :=
    probabilityMeasure_secondCountableTopology
  have hmeas_coe : Measurable (fun (w : C(ℝ≥0, ProbabilityMeasure E)) (t : ℝ≥0) => w t) :=
    Measurable.of_eval fun t => ContinuousMap.measurable_eval t
  have hms_eq :
      (inferInstance : MeasurableSpace C(ℝ≥0, ProbabilityMeasure E)) =
        MeasurableSpace.comap (fun (w : C(ℝ≥0, ProbabilityMeasure E)) (t : ℝ≥0) => w t)
          MeasurableSpace.pi := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    simp_rw [MeasurableSpace.comap_comp]
    change borel C(ℝ≥0, ProbabilityMeasure E) = _
    rw [ContinuousMap.borel_eq_iSup_comap_eval]
    simp_rw [← BorelSpace.measurable_eq (α := ProbabilityMeasure E)]
    rfl
  have hmap_fin (k : ℕ) (t : Fin k → ℝ≥0) :
      P.map (fun w : C(ℝ≥0, ProbabilityMeasure E) => fun j : Fin k => w (t j)) =
        Q.map (fun w : C(ℝ≥0, ProbabilityMeasure E) => fun j : Fin k => w (t j)) := by
    have hm : Measurable (fun w : C(ℝ≥0, ProbabilityMeasure E) => fun j : Fin k => w (t j)) :=
      Measurable.of_eval fun j => ContinuousMap.measurable_eval (t j)
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro H
    rw [integral_map hm.aemeasurable H.continuous.aestronglyMeasurable,
      integral_map hm.aemeasurable H.continuous.aestronglyMeasurable]
    exact h k t H.toContinuousMap
  have hmap_restrict (I : Finset ℝ≥0) :
      P.map (fun w : C(ℝ≥0, ProbabilityMeasure E) => I.restrict (fun u => w u)) =
        Q.map (fun w : C(ℝ≥0, ProbabilityMeasure E) => I.restrict (fun u => w u)) := by
    let eI : ↥I ≃ Fin I.card := I.equivFin
    let t : Fin I.card → ℝ≥0 := fun j => (eI.symm j : ℝ≥0)
    let f : (Fin I.card → ProbabilityMeasure E) → (↥I → ProbabilityMeasure E) :=
      fun z u => z (eI u)
    have hf : Measurable f := Measurable.of_eval fun u => measurable_pi_apply (eI u)
    have hmt : Measurable (fun w : C(ℝ≥0, ProbabilityMeasure E) => fun j : Fin I.card => w (t j)) :=
      Measurable.of_eval fun j => ContinuousMap.measurable_eval (t j)
    have hcomp : (fun w : C(ℝ≥0, ProbabilityMeasure E) => I.restrict (fun u => w u)) =
        f ∘ (fun w => fun j : Fin I.card => w (t j)) := by
      funext w u
      simp [f, t, Finset.restrict]
    rw [hcomp, ← Measure.map_map hf hmt, ← Measure.map_map hf hmt, hmap_fin I.card t]
  have hmap_coe :
      P.map (fun w (t : ℝ≥0) => w t) = Q.map (fun w (t : ℝ≥0) => w t) := by
    have hP := isProjectiveLimit_map
      (X := fun (t : ℝ≥0) (w : C(ℝ≥0, ProbabilityMeasure E)) => w t) (P := P)
      hmeas_coe.aemeasurable
    have hQ := isProjectiveLimit_map
      (X := fun (t : ℝ≥0) (w : C(ℝ≥0, ProbabilityMeasure E)) => w t) (P := Q)
      hmeas_coe.aemeasurable
    have hfam :
        (fun I : Finset ℝ≥0 => P.map (fun w => I.restrict (fun u => w u))) =
          fun I => Q.map (fun w => I.restrict (fun u => w u)) := funext hmap_restrict
    rw [hfam] at hP
    exact hP.unique hQ
  ext A hA
  have hA' : MeasurableSet[MeasurableSpace.comap
      (fun (w : C(ℝ≥0, ProbabilityMeasure E)) (t : ℝ≥0) => w t) MeasurableSpace.pi] A := by
    rw [← hms_eq]; exact hA
  obtain ⟨B, hB, rfl⟩ := hA'
  rw [← Measure.map_apply hmeas_coe hB, hmap_coe, Measure.map_apply hmeas_coe hB]

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem measure_eq_of_forall_prod_cylEval_eq {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ ν : Measure (X × ProbabilityMeasure E)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (H : C(X, ℝ)) (m : ℕ) (φ : C(Fin m → E, ℝ)),
      (∫ p, H p.1 * cylEval φ p.2 ∂μ) = ∫ p, H p.1 * cylEval φ p.2 ∂ν) :
    μ = ν := by
  let : BorelSpace (ProbabilityMeasure E) := probabilityMeasure_borelSpace
  let : SecondCountableTopology (ProbabilityMeasure E) :=
    probabilityMeasure_secondCountableTopology
  let elemTensors : Set C(X × ProbabilityMeasure E, ℝ) :=
    {F : C(X × ProbabilityMeasure E, ℝ) | ∃ (H : C(X, ℝ)) (m : ℕ) (φ : C(Fin m → E, ℝ)),
      F = ⟨fun p => H p.1 * cylEval φ p.2,
        (H.continuous.comp continuous_fst).mul
          ((continuous_cylEval φ).comp continuous_snd)⟩}
  let spanElem : Submodule ℝ C(X × ProbabilityMeasure E, ℝ) := Submodule.span ℝ elemTensors
  have h1_mem : (1 : C(X × ProbabilityMeasure E, ℝ)) ∈ spanElem := by
    refine Submodule.subset_span ⟨1, 0, ContinuousMap.const (Fin 0 → E) 1, ?_⟩
    ext p; simp [cylEval]
  have hmul_elem : ∀ F₁ ∈ elemTensors, ∀ F₂ ∈ elemTensors, F₁ * F₂ ∈ elemTensors := by
    rintro _ ⟨H₁, m₁, φ₁, rfl⟩ _ ⟨H₂, m₂, φ₂, rfl⟩
    refine ⟨H₁ * H₂, m₁ + m₂, tensorCyl φ₁ φ₂, ?_⟩
    ext p
    simp only [ContinuousMap.mul_apply, ContinuousMap.coe_mk, cylEval_tensorCyl]
    ring
  have hmul_mem : ∀ F₁ ∈ spanElem, ∀ F₂ ∈ spanElem, F₁ * F₂ ∈ spanElem := by
    intro F₁ hF₁
    refine Submodule.span_induction (p := fun a _ => ∀ F₂ ∈ spanElem, a * F₂ ∈ spanElem)
      ?_ ?_ ?_ ?_ hF₁
    · intro a ha F₂ hF₂
      refine Submodule.span_induction (p := fun b _ => a * b ∈ spanElem) ?_ ?_ ?_ ?_ hF₂
      · intro b hb; exact Submodule.subset_span (hmul_elem a ha b hb)
      · simp
      · intro b₁ b₂ _ _ h1 h2; rw [mul_add]; exact spanElem.add_mem h1 h2
      · intro r b _ hb; rw [mul_smul_comm]; exact spanElem.smul_mem r hb
    · intro _ _; simp
    · intro a₁ a₂ _ _ h1 h2 F₂ hF₂; rw [add_mul]; exact spanElem.add_mem (h1 F₂ hF₂) (h2 F₂ hF₂)
    · intro r a _ ha F₂ hF₂; rw [smul_mul_assoc]; exact spanElem.smul_mem r (ha F₂ hF₂)
  let A : StarSubalgebra ℝ C(X × ProbabilityMeasure E, ℝ) :=
    { carrier := spanElem
      add_mem' := fun ha hb => spanElem.add_mem ha hb
      one_mem' := h1_mem
      mul_mem' := fun ha hb => hmul_mem _ ha _ hb
      algebraMap_mem' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one]; exact spanElem.smul_mem r h1_mem
      star_mem' := fun ha => by simpa using ha }
  have hA_sep : A.SeparatesPoints := by
    intro p q hpq
    by_cases h1 : p.1 ≠ q.1
    · obtain ⟨H, hH0, hH1, _⟩ := exists_continuous_zero_one_of_isClosed
        isClosed_singleton isClosed_singleton (Set.disjoint_singleton.mpr h1)
      let F : C(X × ProbabilityMeasure E, ℝ) :=
        ⟨fun r => H r.1 * cylEval (ContinuousMap.const (Fin 0 → E) 1) r.2,
          (H.continuous.comp continuous_fst).mul
            ((continuous_cylEval _).comp continuous_snd)⟩
      have hFA : F ∈ A := Submodule.subset_span
        (show F ∈ elemTensors from ⟨H, 0, ContinuousMap.const (Fin 0 → E) 1, rfl⟩)
      refine ⟨⇑F, ⟨F, hFA, rfl⟩, ?_⟩
      have hp0 : H p.1 = 0 := hH0 rfl
      have hq1 : H q.1 = 1 := hH1 rfl
      simp [F, cylEval, hp0, hq1]
    · push Not at h1
      have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
      by_contra hsep
      push Not at hsep
      apply h2
      apply (ProbabilityMeasure.toFiniteMeasure_isEmbedding E).injective
      apply FiniteMeasure.ext_of_forall_integral_eq
      intro f
      let φ : C(Fin 1 → E, ℝ) :=
        ⟨fun x => f.toContinuousMap (x 0), f.continuous.comp (continuous_apply 0)⟩
      let F : C(X × ProbabilityMeasure E, ℝ) :=
        ⟨fun r => (1 : C(X, ℝ)) r.1 * cylEval φ r.2,
          (continuous_const.comp continuous_fst).mul
            ((continuous_cylEval φ).comp continuous_snd)⟩
      have hFA : F ∈ A := Submodule.subset_span
        (show F ∈ elemTensors from ⟨1, 1, φ, rfl⟩)
      have heq := hsep ⇑F ⟨F, hFA, rfl⟩
      have hcyl_1 (ρ : ProbabilityMeasure E) : cylEval φ ρ = ∫ x, f x ∂(ρ : Measure E) := by
        have h := cylEval_prod (fun _ : Fin 1 => (f : E → ℝ)) ρ
        simpa [φ, Fin.prod_univ_one] using h
      simpa [F, hcyl_1] using heq
  have hA_dense : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hA_sep
  have hA_eq : ∀ F ∈ A, (∫ p, F p ∂μ) = ∫ p, F p ∂ν := by
    intro F hF
    refine Submodule.span_induction (p := fun (G : C(X × ProbabilityMeasure E, ℝ)) _ =>
      (∫ p, G p ∂μ) = ∫ p, G p ∂ν) ?_ ?_ ?_ ?_ hF
    · rintro _ ⟨H, m, φ, rfl⟩; exact h H m φ
    · simp
    · intro G₁ G₂ _ _ h1 h2
      have h1μ : Integrable G₁ μ :=
        G₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h2μ : Integrable G₂ μ :=
        G₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h1ν : Integrable G₁ ν :=
        G₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h2ν : Integrable G₂ ν :=
        G₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      change (∫ p, (G₁ p + G₂ p) ∂μ) = ∫ p, (G₁ p + G₂ p) ∂ν
      rw [integral_add h1μ h2μ, integral_add h1ν h2ν, h1, h2]
    · intro r G _ hG
      change (∫ p, r * G p ∂μ) = ∫ p, r * G p ∂ν
      rw [integral_const_mul, integral_const_mul, hG]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  have hclose : ∀ ε > 0, |(∫ p, F p ∂μ) - ∫ p, F p ∂ν| ≤ (μ.real univ + ν.real univ) * ε := by
    intro ε hε
    let Fc : C(X × ProbabilityMeasure E, ℝ) := F.toContinuousMap
    have hmem : Fc ∈ closure (A : Set C(X × ProbabilityMeasure E, ℝ)) := by
      change Fc ∈ A.topologicalClosure; rw [hA_dense]; trivial
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨G, hGA, hGd⟩ := hmem ε hε
    have hbd (ρ : Measure (X × ProbabilityMeasure E)) [IsFiniteMeasure ρ] :
        |(∫ p, F p ∂ρ) - ∫ p, G p ∂ρ| ≤ ρ.real univ * ε := by
      have hFi : Integrable F ρ := F.integrable (μ := ρ)
      have hGi : Integrable G ρ :=
        G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← integral_sub hFi hGi]
      calc |∫ p, (F p - G p) ∂ρ|
          ≤ ∫ p, |F p - G p| ∂ρ := abs_integral_le_integral_abs
        _ ≤ ∫ _, ε ∂ρ := integral_mono (hFi.sub hGi).abs (integrable_const ε) fun p => by
            have h1 : dist (Fc p) (G p) ≤ dist Fc G := ContinuousMap.dist_apply_le_dist p
            rw [Real.dist_eq] at h1
            exact h1.trans hGd.le
        _ = ρ.real univ * ε := by simp [smul_eq_mul]
    have h1 := hbd μ
    have h2 := hbd ν
    rw [abs_sub_comm] at h2
    calc |(∫ p, F p ∂μ) - ∫ p, F p ∂ν|
        = |((∫ p, F p ∂μ) - ∫ p, G p ∂μ) + ((∫ p, G p ∂ν) - ∫ p, F p ∂ν)| := by
          rw [hA_eq G hGA]; ring_nf
      _ ≤ |(∫ p, F p ∂μ) - ∫ p, G p ∂μ| + |(∫ p, G p ∂ν) - ∫ p, F p ∂ν| := abs_add_le _ _
      _ ≤ μ.real univ * ε + ν.real univ * ε := add_le_add h1 h2
      _ = (μ.real univ + ν.real univ) * ε := by ring
  by_contra hne
  have hpos : 0 < |(∫ p, F p ∂μ) - ∫ p, F p ∂ν| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hsum : 0 < μ.real univ + ν.real univ + 1 :=
    add_pos_of_nonneg_of_pos (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) one_pos
  have h2sum : 0 < 2 * (μ.real univ + ν.real univ + 1) := mul_pos two_pos hsum
  have := hclose (|(∫ p, F p ∂μ) - ∫ p, F p ∂ν| / (2 * (μ.real univ + ν.real univ + 1)))
    (div_pos hpos h2sum)
  have hlt : (μ.real univ + ν.real univ) *
      (|(∫ p, F p ∂μ) - ∫ p, F p ∂ν| / (2 * (μ.real univ + ν.real univ + 1))) <
      |(∫ p, F p ∂μ) - ∫ p, F p ∂ν| := by
    rw [mul_div_assoc', div_lt_iff₀ h2sum]
    nlinarith
  linarith

/-- Source: ethier_kurtz1986, ch. 10, sec. 4; ruggiero_walker2009_fertility, sec. 1, p. 708. -/
structure IsFVPathLaw (θ : ℝ) (ν₀ : ProbabilityMeasure E) (σ : C(E × E, ℝ))
    (Λ₀ : Measure (ProbabilityMeasure E))
    (P : Measure C(ℝ≥0, ProbabilityMeasure E)) : Prop where
  prob : IsProbabilityMeasure P
  init : P.map (fun w => w (0 : ℝ≥0)) = Λ₀
  martingale :
    ∀ (k : ℕ) (u : Fin k → ℝ≥0) (H : C(Fin k → ProbabilityMeasure E, ℝ))
      (s t : ℝ≥0), (∀ j, u j ≤ s) → s ≤ t →
      ∀ (m : ℕ) (φ : C(Fin m → E, ℝ)),
        (∫ w, H (fun j => w (u j)) *
            (cylEval φ (w t) - cylEval φ (w s) -
              ∫ r in (s : ℝ)..(t : ℝ), fvGenerator θ ν₀ σ φ (w r.toNNReal))
          ∂P) = 0

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
noncomputable def fvShiftPath (a : ℝ≥0) (w : C(ℝ≥0, ProbabilityMeasure E)) :
    C(ℝ≥0, ProbabilityMeasure E) :=
  w.comp ⟨fun u : ℝ≥0 => a + u, continuous_const.add continuous_id⟩

omit [CompactSpace E] in
/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem continuous_fvShiftPath (a : ℝ≥0) : Continuous (fvShiftPath (E := E) a) :=
  ContinuousMap.continuous_of_continuous_uncurry _ <|
    continuous_eval.comp (continuous_fst.prodMk (continuous_const.add continuous_snd))

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem IsFVPathLaw.timeShift {θ : ℝ} {ν₀ : ProbabilityMeasure E} {σ : C(E × E, ℝ)}
    {Λ₀ : Measure (ProbabilityMeasure E)} {P : Measure C(ℝ≥0, ProbabilityMeasure E)}
    (hP : IsFVPathLaw θ ν₀ σ Λ₀ P) (a : ℝ≥0) :
    IsFVPathLaw θ ν₀ σ (P.map (fun w => w a)) (P.map (fvShiftPath a)) := by
  let : IsProbabilityMeasure P := hP.prob
  let : BorelSpace (ProbabilityMeasure E) := probabilityMeasure_borelSpace
  have hsh_m : Measurable (fvShiftPath (E := E) a) := (continuous_fvShiftPath a).measurable
  refine ⟨(Measure.isProbabilityMeasure_map_iff hsh_m.aemeasurable).mpr hP.prob, ?_, ?_⟩
  · rw [Measure.map_map (ContinuousMap.measurable_eval 0) hsh_m]
    congr 1; funext w; simp [fvShiftPath]
  · intro k u H s t hu hst m φ
    let g : C(ℝ≥0, ProbabilityMeasure E) → ℝ := fun w =>
      H (fun j => w (u j)) *
        (cylEval φ (w t) - cylEval φ (w s) -
          ∫ r in (s : ℝ)..(t : ℝ), fvGenerator θ ν₀ σ φ (w r.toNNReal))
    have hg_cont : Continuous g := by
      have h1 : Continuous (fun w : C(ℝ≥0, ProbabilityMeasure E) => H (fun j => w (u j))) :=
        H.continuous.comp (continuous_pi fun j => continuous_eval_const (u j))
      have h2 : Continuous (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
          cylEval φ (w t) - cylEval φ (w s)) :=
        ((continuous_cylEval φ).comp (continuous_eval_const t)).sub
          ((continuous_cylEval φ).comp (continuous_eval_const s))
      have h3 : Continuous (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
          ∫ r in (s : ℝ)..(t : ℝ), fvGenerator θ ν₀ σ φ (w r.toNNReal)) := by
        let K : ℝ := ((m : ℝ) * m + |θ| * m + 2 * m * ‖σ‖) * ‖φ‖
        have hIcc : Continuous (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
            ∫ r in Set.Ioc (s : ℝ) (t : ℝ), fvGenerator θ ν₀ σ φ (w r.toNNReal)) := by
          refine continuous_of_dominated (bound := fun _ : ℝ => K) ?_ ?_ (integrable_const K) ?_
          · intro w
            exact ((continuous_fvGenerator θ ν₀ σ φ).comp
              (w.continuous.comp continuous_real_toNNReal)).aestronglyMeasurable
          · intro w
            exact Eventually.of_forall fun r => by
              rw [Real.norm_eq_abs]; exact abs_fvGenerator_le θ ν₀ σ φ _
          · exact Eventually.of_forall fun r =>
              (continuous_fvGenerator θ ν₀ σ φ).comp
                (continuous_eval_const r.toNNReal)
        simpa [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst)] using hIcc
      exact h1.mul (h2.sub h3)
    rw [integral_map hsh_m.aemeasurable hg_cont.aestronglyMeasurable]
    have hcomp : (fun w : C(ℝ≥0, ProbabilityMeasure E) => g (fvShiftPath a w)) =
        fun w => H (fun j => w (a + u j)) *
          (cylEval φ (w (a + t)) - cylEval φ (w (a + s)) -
            ∫ r in ((a + s : ℝ≥0) : ℝ)..((a + t : ℝ≥0) : ℝ),
              fvGenerator θ ν₀ σ φ (w r.toNNReal)) := by
      funext w
      simp only [g, fvShiftPath, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      congr 2
      have hsub := intervalIntegral.integral_comp_add_left
        (f := fun r : ℝ => fvGenerator θ ν₀ σ φ (w r.toNNReal))
        (a : ℝ) (a := (s : ℝ)) (b := (t : ℝ))
      simp only [NNReal.coe_add]
      rw [← hsub]
      refine intervalIntegral.integral_congr fun r hr => ?_
      have hr0 : 0 ≤ r := le_trans s.2 (by
        rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr hst)] at hr; exact hr.1)
      congr 1
      have hnn : ((a : ℝ) + r).toNNReal = a + r.toNNReal := by
        ext
        simp [Real.coe_toNNReal ((a : ℝ) + r) (add_nonneg a.2 hr0), Real.coe_toNNReal r hr0]
      rw [hnn]
    rw [hcomp]
    exact hP.martingale k (fun j => a + u j) H (a + s) (a + t)
      (fun j => add_le_add_right (hu j) a) (add_le_add_right hst a) m φ

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
noncomputable def dropCopyCoord {m : ℕ} (i j : Fin (m + 1)) (hij : i ≠ j)
    (φ : C(Fin (m + 1) → E, ℝ)) : C(Fin m → E, ℝ) :=
  let i' : Fin m := Classical.choose (Fin.exists_succAbove_eq hij)
  ⟨fun z => φ (j.insertNth (z i') z),
    φ.continuous.comp (continuous_pi fun k => by
      refine Fin.succAboveCases j ?_ (fun r => ?_) k
      · simpa [Fin.insertNth_apply_same] using continuous_apply i'
      · simpa [Fin.insertNth_apply_succAbove] using continuous_apply r)⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem norm_dropCopyCoord_le {m : ℕ} (i j : Fin (m + 1)) (hij : i ≠ j)
    (φ : C(Fin (m + 1) → E, ℝ)) : ‖dropCopyCoord i j hij φ‖ ≤ ‖φ‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg φ)]
  intro z
  exact ContinuousMap.norm_coe_le_norm φ _

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem cylEval_copyCoord_eq_dropCopyCoord {m : ℕ} (i j : Fin (m + 1)) (hij : i ≠ j)
    (φ : C(Fin (m + 1) → E, ℝ)) (μ : ProbabilityMeasure E) :
    cylEval (copyCoord i j φ) μ = cylEval (dropCopyCoord i j hij φ) μ := by
  let i' : Fin m := Classical.choose (Fin.exists_succAbove_eq hij)
  have hi' : j.succAbove i' = i := Classical.choose_spec (Fin.exists_succAbove_eq hij)
  have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (m + 1) => (μ : Measure E)) j
  have hval (x : Fin (m + 1) → E) :
      copyCoord i j φ x =
        dropCopyCoord i j hij φ (MeasurableEquiv.piFinSuccAbove (fun _ => E) j x).2 := by
    simp only [copyCoord, dropCopyCoord, ContinuousMap.coe_mk,
      MeasurableEquiv.piFinSuccAbove_apply]
    congr 1
    funext k
    refine Fin.succAboveCases j ?_ (fun r => ?_) k
    · simp only [Function.update_self, Fin.insertNth_apply_same]
      exact congrArg x hi'.symm
    · simp only [Function.update_of_ne (Fin.succAbove_ne j r), Fin.insertNth_apply_succAbove]
      rfl
  unfold cylEval
  simp_rw [hval]
  rw [hmp.integral_comp'
    (g := fun p : E × (Fin m → E) => dropCopyCoord i j hij φ p.2)]
  have hInt : Integrable (fun p : E × (Fin m → E) => dropCopyCoord i j hij φ p.2)
      ((μ : Measure E).prod (Measure.pi fun _ : Fin m => (μ : Measure E))) :=
    (integrable_const ‖φ‖).mono'
      ((dropCopyCoord i j hij φ).continuous.measurable.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun p =>
        (ContinuousMap.norm_coe_le_norm _ p.2).trans (norm_dropCopyCoord_le i j hij φ))
  rw [integral_prod _ hInt]
  simp [integral_const, Measure.real]

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
noncomputable def dropMutCoord {m : ℕ} (ν₀ : ProbabilityMeasure E) (j : Fin (m + 1))
    (φ : C(Fin (m + 1) → E, ℝ)) : C(Fin m → E, ℝ) :=
  ⟨fun z => ∫ y₀, φ (j.insertNth y₀ z) ∂(ν₀ : Measure E), by
    refine continuous_of_dominated (bound := fun _ : E => ‖φ‖) ?_ ?_ (integrable_const ‖φ‖) ?_
    · intro z
      refine (φ.continuous.comp (continuous_pi fun k => ?_)).aestronglyMeasurable
      refine Fin.succAboveCases j ?_ (fun r => ?_) k
      · simp only [Fin.insertNth_apply_same]; exact continuous_id
      · simp only [Fin.insertNth_apply_succAbove]; exact continuous_const
    · intro z; exact Eventually.of_forall fun y₀ => ContinuousMap.norm_coe_le_norm φ _
    · exact Eventually.of_forall fun y₀ => φ.continuous.comp (continuous_pi fun k => by
        refine Fin.succAboveCases j ?_ (fun r => ?_) k
        · simp only [Fin.insertNth_apply_same]; exact continuous_const
        · simp only [Fin.insertNth_apply_succAbove]; exact continuous_apply r)⟩

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem norm_dropMutCoord_le {m : ℕ} (ν₀ : ProbabilityMeasure E) (j : Fin (m + 1))
    (φ : C(Fin (m + 1) → E, ℝ)) : ‖dropMutCoord ν₀ j φ‖ ≤ ‖φ‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg φ)]
  intro z
  change |∫ y₀, φ (j.insertNth y₀ z) ∂(ν₀ : Measure E)| ≤ ‖φ‖
  have hInt : Integrable (fun y₀ => φ (j.insertNth y₀ z)) (ν₀ : Measure E) :=
    (integrable_const ‖φ‖).mono'
      (φ.continuous.comp (continuous_pi fun k => by
        refine Fin.succAboveCases j ?_ (fun r => ?_) k
        · simp only [Fin.insertNth_apply_same]; exact continuous_id
        · simp only [Fin.insertNth_apply_succAbove]; exact continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun y₀ => ContinuousMap.norm_coe_le_norm φ _)
  calc |∫ y₀, φ (j.insertNth y₀ z) ∂(ν₀ : Measure E)|
      ≤ ∫ y₀, |φ (j.insertNth y₀ z)| ∂(ν₀ : Measure E) := abs_integral_le_integral_abs
    _ ≤ ∫ _, ‖φ‖ ∂(ν₀ : Measure E) := integral_mono hInt.abs (integrable_const ‖φ‖) fun y₀ => by
        rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm φ _
    _ = ‖φ‖ := by simp

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem cylEval_mutCoord_eq_dropMutCoord {m : ℕ} (ν₀ : ProbabilityMeasure E) (j : Fin (m + 1))
    (φ : C(Fin (m + 1) → E, ℝ)) (μ : ProbabilityMeasure E) :
    cylEval (mutCoord ν₀ j φ) μ = cylEval (dropMutCoord ν₀ j φ) μ := by
  have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (m + 1) => (μ : Measure E)) j
  have hval (x : Fin (m + 1) → E) :
      mutCoord ν₀ j φ x =
        dropMutCoord ν₀ j φ (MeasurableEquiv.piFinSuccAbove (fun _ => E) j x).2 := by
    simp only [mutCoord, dropMutCoord, ContinuousMap.coe_mk,
      MeasurableEquiv.piFinSuccAbove_apply]
    refine integral_congr_ae (Eventually.of_forall fun y₀ => ?_)
    dsimp only
    congr 1
    funext k
    refine Fin.succAboveCases j ?_ (fun r => ?_) k
    · simp only [Function.update_self, Fin.insertNth_apply_same]
    · simp only [Function.update_of_ne (Fin.succAbove_ne j r), Fin.insertNth_apply_succAbove]
      rfl
  unfold cylEval
  simp_rw [hval]
  rw [hmp.integral_comp'
    (g := fun p : E × (Fin m → E) => dropMutCoord ν₀ j φ p.2)]
  have hInt : Integrable (fun p : E × (Fin m → E) => dropMutCoord ν₀ j φ p.2)
      ((μ : Measure E).prod (Measure.pi fun _ : Fin m => (μ : Measure E))) :=
    (integrable_const ‖φ‖).mono'
      ((dropMutCoord ν₀ j φ).continuous.measurable.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun p =>
        (ContinuousMap.norm_coe_le_norm _ p.2).trans (norm_dropMutCoord_le ν₀ j φ))
  rw [integral_prod _ hInt]
  simp [integral_const, Measure.real]

/-- Source: ethier_kurtz1986, ch. 10, sec. 4; ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem fvMomentDiff_eq_zero {θ : ℝ} (hθ : 0 ≤ θ) (ν₀ : ProbabilityMeasure E) (σ : C(E × E, ℝ))
    {s T B : ℝ} (hsT : s ≤ T) (hB : 0 ≤ B)
    (D : ∀ m : ℕ, ℝ → C(Fin m → E, ℝ) → ℝ)
    (h0 : ∀ m φ, D m s φ = 0)
    (hbd : ∀ m r φ, r ∈ Set.Icc s T → |D m r φ| ≤ B * ‖φ‖)
    (hcont : ∀ m φ, ContinuousOn (fun r => D m r φ) (Set.Icc s T))
    (hsmul : ∀ m r (c : ℝ) φ, D m r (c • φ) = c * D m r φ)
    (heq0 : ∀ (φ : C(Fin 0 → E, ℝ)) t, t ∈ Set.Icc s T → D 0 t φ = 0)
    (heq : ∀ (n : ℕ) (φ : C(Fin (n + 1) → E, ℝ)) t, t ∈ Set.Icc s T →
      D (n + 1) t φ = ∫ r in s..t,
        (-( ((n + 1 : ℝ) * n + θ * (n + 1 : ℝ)) / 2 ) * D (n + 1) r φ +
          ((1 / 2 : ℝ) * ∑ j : Fin (n + 1),
              ∑ i ∈ (Finset.univ.erase j).attach,
                D n r (dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 φ) +
            (θ / 2) * ∑ j : Fin (n + 1), D n r (dropMutCoord ν₀ j φ) +
            ∑ j : Fin (n + 1),
              (D (n + 2) r (selAddCoord σ j φ) -
                D ((n + 1) + 2) r (tensorCyl φ (pairCyl σ)))))) :
    ∀ m t φ, t ∈ Set.Icc s T → D m t φ = 0 := by
  let C : ℝ := (12 * ‖σ‖ + 1) ^ 2 + 1
  have hC_ge : 2 ≤ C := by
    have : 1 ≤ (12 * ‖σ‖ + 1) ^ 2 := by nlinarith [norm_nonneg σ]
    linarith
  have hC_pos : 0 < C := by linarith
  let lam (m : ℕ) : ℝ := ((m : ℝ) * ((m : ℝ) - 1) + θ * (m : ℝ)) / 2
  have hlam_nonneg (m : ℕ) : 0 ≤ lam m := by
    unfold lam
    cases m with
    | zero => simp
    | succ n =>
      push_cast
      have : (0 : ℝ) ≤ ((n : ℝ) + 1) * (n : ℝ) := by positivity
      have : (0 : ℝ) ≤ θ * ((n : ℝ) + 1) := by positivity
      linarith
  have hlam_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : lam m₁ ≤ lam m₂ := by
    unfold lam
    have hm : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr h
    cases m₁ with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, zero_div]
      exact hlam_nonneg m₂
    | succ k =>
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
      have hm2 : (1 : ℝ) ≤ (m₂ : ℝ) := hk1.trans hm
      nlinarith
  -- Cap-truncation bound for every `K ≥ 1`.
  have hcap (K : ℕ) (hK : 1 ≤ K) :
      ∀ m ≤ K, ∀ t ∈ Set.Icc s T, ∀ φ : C(Fin m → E, ℝ),
        |D m t φ| ≤ B * (2 : ℝ) ^ ((m : ℤ) - (K : ℤ)) * Real.exp (C * (t - s)) * ‖φ‖ := by
    let w (m : ℕ) (r : ℝ) : ℝ := (2 : ℝ) ^ ((m : ℤ) - (K : ℤ)) * Real.exp (C * (r - s))
    have hw_pos (m : ℕ) (r : ℝ) : 0 < w m r :=
      mul_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _) (Real.exp_pos _)
    let Sset : Set ℝ :=
      { v : ℝ | ∃ (m : ℕ) (_ : m ≤ K) (r : ℝ) (_ : r ∈ Set.Icc s T)
          (φ : C(Fin m → E, ℝ)) (_ : ‖φ‖ ≤ 1), v = |D m r φ| / w m r }
    have hS_ne : Sset.Nonempty := by
      refine ⟨0, 0, Nat.zero_le K, s, ⟨le_rfl, hsT⟩, 0, by simp, ?_⟩
      simp [h0 0 0]
    have hS_bdd : BddAbove Sset := by
      refine ⟨B * (2 : ℝ) ^ (K : ℤ), ?_⟩
      rintro v ⟨m, hmK, r, hr, φ, hφ1, rfl⟩
      have h1 : |D m r φ| ≤ B := (hbd m r φ hr).trans (by nlinarith)
      have hpow : (2 : ℝ) ^ (-(K : ℤ)) ≤ (2 : ℝ) ^ ((m : ℤ) - (K : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      have hexp : 1 ≤ Real.exp (C * (r - s)) :=
        Real.one_le_exp (mul_nonneg hC_pos.le (sub_nonneg.mpr hr.1))
      have hw_ge : (2 : ℝ) ^ (-(K : ℤ)) ≤ w m r := by
        calc (2 : ℝ) ^ (-(K : ℤ)) = (2 : ℝ) ^ (-(K : ℤ)) * 1 := (mul_one _).symm
          _ ≤ (2 : ℝ) ^ ((m : ℤ) - (K : ℤ)) * Real.exp (C * (r - s)) :=
              mul_le_mul hpow hexp zero_le_one (zpow_nonneg (by norm_num) _)
      rw [div_le_iff₀ (hw_pos m r)]
      calc |D m r φ| ≤ B := h1
        _ = B * ((2 : ℝ) ^ (K : ℤ) * (2 : ℝ) ^ (-(K : ℤ))) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, mul_one]
        _ = B * (2 : ℝ) ^ (K : ℤ) * (2 : ℝ) ^ (-(K : ℤ)) := by ring
        _ ≤ B * (2 : ℝ) ^ (K : ℤ) * w m r :=
            mul_le_mul_of_nonneg_left hw_ge (mul_nonneg hB (zpow_nonneg (by norm_num) _))
    let α : ℝ := sSup Sset
    have hα_nonneg : 0 ≤ α := le_csSup hS_bdd ⟨0, Nat.zero_le K, s, ⟨le_rfl, hsT⟩, 0, by simp, by
      simp [h0 0 0]⟩
    have hα_bound (m : ℕ) (hmK : m ≤ K) (r : ℝ) (hr : r ∈ Set.Icc s T) (φ : C(Fin m → E, ℝ)) :
        |D m r φ| ≤ α * w m r * ‖φ‖ := by
      by_cases hφ0 : ‖φ‖ = 0
      · have hφz : φ = 0 := norm_eq_zero.mp hφ0
        have hDz : D m r 0 = 0 := by
          have := hsmul m r 0 (0 : C(Fin m → E, ℝ))
          simpa using this
        rw [hφz, hDz, abs_zero, norm_zero, mul_zero]
      · have hpos : 0 < ‖φ‖ := lt_of_le_of_ne (norm_nonneg φ) (Ne.symm hφ0)
        let ψ : C(Fin m → E, ℝ) := (‖φ‖⁻¹) • φ
        have hψ1 : ‖ψ‖ ≤ 1 := by
          simp [ψ, norm_smul, inv_mul_cancel₀ hpos.ne']
        have hmem : |D m r ψ| / w m r ∈ Sset := ⟨m, hmK, r, hr, ψ, hψ1, rfl⟩
        have hle : |D m r ψ| / w m r ≤ α := le_csSup hS_bdd hmem
        have hDψ : |D m r ψ| = ‖φ‖⁻¹ * |D m r φ| := by
          rw [hsmul, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
        rw [div_le_iff₀ (hw_pos m r), hDψ] at hle
        calc |D m r φ| = ‖φ‖ * (‖φ‖⁻¹ * |D m r φ|) := by
              rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
          _ ≤ ‖φ‖ * (α * w m r) := mul_le_mul_of_nonneg_left hle hpos.le
          _ = α * w m r * ‖φ‖ := by ring
    let M : ℝ := max α B
    have hM_nonneg : 0 ≤ M := le_trans hB (le_max_right α B)
    have hα_le_M : α ≤ M := le_max_left α B
    have hB_le_M : B ≤ M := le_max_right α B
    have hα_contract : α ≤ (1 - 1 / (lam K + C)) * M := by
      refine csSup_le hS_ne ?_
      rintro v ⟨m, hmK, t, ht, φ, hφ1, rfl⟩
      cases m with
      | zero =>
        rw [heq0 φ t ht, abs_zero, zero_div]
        have hden : 1 ≤ lam K + C := by linarith [hlam_nonneg K, hC_ge]
        have hfac : 0 ≤ 1 - 1 / (lam K + C) := by
          rw [sub_nonneg, div_le_one (by linarith)]; exact hden
        exact mul_nonneg hfac hM_nonneg
      | succ n =>
        let R (r : ℝ) : ℝ :=
          (1 / 2 : ℝ) * ∑ j : Fin (n + 1),
            ∑ i ∈ (Finset.univ.erase j).attach,
              D n r (dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 φ) +
          (θ / 2) * ∑ j : Fin (n + 1), D n r (dropMutCoord ν₀ j φ) +
          ∑ j : Fin (n + 1),
            (D (n + 2) r (selAddCoord σ j φ) - D ((n + 1) + 2) r (tensorCyl φ (pairCyl σ)))
        have hR_cont : ContinuousOn R (Set.Icc s T) := by
          refine ((continuousOn_const.mul (continuousOn_finsetSum _ fun j _ =>
            continuousOn_finsetSum _ fun i _ => hcont n _)).add
            (continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => hcont n _))).add
            (continuousOn_finsetSum _ fun j _ => (hcont (n + 2) _).sub (hcont ((n + 1) + 2) _))
        have hlam_eq : lam (n + 1) = (((n + 1 : ℝ) * n + θ * (n + 1 : ℝ)) / 2) := by
          unfold lam; push_cast; ring
        have hD_eq (r : ℝ) (hr : r ∈ Set.Icc s T) :
            D (n + 1) r φ = ∫ u in s..r, (-lam (n + 1) * D (n + 1) u φ + R u) := by
          rw [hlam_eq]; exact heq n φ r hr
        -- Integrating factor `g(r) = exp(lam (n + 1) * (r - s)) * D (n + 1) r φ`.
        have hD_repr :
            D (n + 1) t φ =
              ∫ r in s..t, Real.exp (-lam (n + 1) * (t - r)) * R r := by
          have hI_cont : ContinuousOn (fun u => -lam (n + 1) * D (n + 1) u φ + R u)
              (Set.Icc s T) := (continuousOn_const.mul (hcont (n + 1) φ)).add hR_cont
          have hftc :
              Real.exp (lam (n + 1) * (t - s)) * D (n + 1) t φ -
                Real.exp (lam (n + 1) * (s - s)) * D (n + 1) s φ =
              ∫ r in s..t, Real.exp (lam (n + 1) * (r - s)) * R r := by
            symm
            refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
              (f := fun u => Real.exp (lam (n + 1) * (u - s)) * D (n + 1) u φ)
              (f' := fun r => Real.exp (lam (n + 1) * (r - s)) * R r) ht.1 ?_ ?_ ?_
            · exact ((Real.continuous_exp.comp
                (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul
                (hcont (n + 1) φ)).mono (Set.Icc_subset_Icc_right ht.2)
            · intro r hr
              have hderiv_exp : HasDerivAt (fun u => Real.exp (lam (n + 1) * (u - s)))
                  (lam (n + 1) * Real.exp (lam (n + 1) * (r - s))) r := by
                have h1 : HasDerivAt (fun u : ℝ => lam (n + 1) * (u - s)) (lam (n + 1)) r := by
                  simpa using ((hasDerivAt_id r).sub_const s).const_mul (lam (n + 1))
                simpa [mul_comm] using h1.exp
              have hderiv_D : HasDerivAt (fun u => D (n + 1) u φ)
                  (-lam (n + 1) * D (n + 1) r φ + R r) r := by
                have hloc : (fun u => D (n + 1) u φ) =ᶠ[𝓝 r]
                    (fun u => ∫ x in s..u, (-lam (n + 1) * D (n + 1) x φ + R x)) := by
                  have hopen : Set.Ioo s t ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr
                  filter_upwards [hopen] with u hu
                  exact hD_eq u ⟨hu.1.le, hu.2.le.trans ht.2⟩
                have hI_int : IntervalIntegrable
                    (fun x => -lam (n + 1) * D (n + 1) x φ + R x) volume s r :=
                  (hI_cont.mono (Set.Icc_subset_Icc_right (hr.2.le.trans ht.2)))
                    |>.intervalIntegrable_of_Icc hr.1.le
                have hI_smeas : StronglyMeasurableAtFilter
                    (fun x => -lam (n + 1) * D (n + 1) x φ + R x) (𝓝 r) volume := by
                  have hsub : Set.Ioo s t ⊆ Set.Icc s T :=
                    fun u hu => ⟨hu.1.le, hu.2.le.trans ht.2⟩
                  exact (hI_cont.mono hsub).stronglyMeasurableAtFilter isOpen_Ioo r hr
                have hI_ca : ContinuousAt (fun x => -lam (n + 1) * D (n + 1) x φ + R x) r :=
                  hI_cont.continuousAt (Icc_mem_nhds hr.1 (lt_of_lt_of_le hr.2 ht.2))
                exact (intervalIntegral.integral_hasDerivAt_right
                  hI_int hI_smeas hI_ca).congr_of_eventuallyEq hloc
              have hmul := hderiv_exp.mul hderiv_D
              convert hmul using 1
              ring
            · exact ((Real.continuous_exp.comp
                (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul
                hR_cont).mono (Set.Icc_subset_Icc_right ht.2) |>.intervalIntegrable_of_Icc ht.1
          rw [h0 (n + 1) φ, mul_zero, sub_zero] at hftc
          have hexp_mul := congrArg (fun x => Real.exp (-lam (n + 1) * (t - s)) * x) hftc
          rw [← mul_assoc, ← Real.exp_add] at hexp_mul
          have hzero_exp : -lam (n + 1) * (t - s) + lam (n + 1) * (t - s) = 0 := by ring
          rw [hzero_exp, Real.exp_zero, one_mul, ← intervalIntegral.integral_const_mul] at hexp_mul
          rw [hexp_mul]
          refine intervalIntegral.integral_congr fun r _ => ?_
          rw [← mul_assoc, ← Real.exp_add]
          congr 1; ring
        -- Bound `|R r|` by `(lam (n + 1) + C - 1) * M * w (n + 1) r`.
        have hR_bound (r : ℝ) (hr : r ∈ Set.Icc s T) :
            |R r| ≤ (lam (n + 1) + C - 1) * M * w (n + 1) r := by
          have hw_prev : w n r = w (n + 1) r / 2 := by
            unfold w
            have h2 : (2 : ℝ) ^ ((n : ℤ) - (K : ℤ)) =
                (2 : ℝ) ^ (((n + 1 : ℕ) : ℤ) - (K : ℤ)) / 2 := by
              have hexp : (((n + 1 : ℕ) : ℤ) - (K : ℤ)) = ((n : ℤ) - (K : ℤ)) + 1 := by omega
              rw [hexp, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
              ring
            rw [h2]; ring
          have hcoal_bd :
              |(1 / 2 : ℝ) * ∑ j : Fin (n + 1), ∑ i ∈ (Finset.univ.erase j).attach,
                D n r (dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 φ)| ≤
              ((n + 1 : ℝ) * n / 2) * M * (w (n + 1) r / 2) := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            calc (1 / 2 : ℝ) * |∑ j : Fin (n + 1), ∑ i ∈ (Finset.univ.erase j).attach,
                    D n r (dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 φ)|
                ≤ (1 / 2 : ℝ) * ∑ j : Fin (n + 1), ∑ i ∈ (Finset.univ.erase j).attach,
                    |D n r (dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 φ)| := by
                  gcongr
                  exact (Finset.abs_sum_le_sum_abs _ _).trans
                    (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
              _ ≤ (1 / 2 : ℝ) * ∑ j : Fin (n + 1), ∑ _i ∈ (Finset.univ.erase j).attach,
                    (M * (w (n + 1) r / 2)) := by
                  gcongr with j _ i _
                  calc |D n r (dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 φ)|
                      ≤ α * w n r * ‖dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 φ‖ :=
                        hα_bound n (by omega) r hr _
                    _ ≤ M * w n r * 1 := by
                        have hnorm : ‖dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 φ‖ ≤ 1 :=
                          (norm_dropCopyCoord_le _ _ _ _).trans hφ1
                        exact mul_le_mul (mul_le_mul_of_nonneg_right hα_le_M (hw_pos n r).le)
                          hnorm (norm_nonneg _) (mul_nonneg hM_nonneg (hw_pos n r).le)
                    _ = M * (w (n + 1) r / 2) := by rw [mul_one, hw_prev]
              _ = ((n + 1 : ℝ) * n / 2) * M * (w (n + 1) r / 2) := by
                  simp [Finset.sum_const, Finset.card_attach,
                    Finset.card_erase_of_mem (Finset.mem_univ _), nsmul_eq_mul]
                  ring
          have hmut_bd :
              |(θ / 2) * ∑ j : Fin (n + 1), D n r (dropMutCoord ν₀ j φ)| ≤
              (θ * (n + 1 : ℝ) / 2) * M * (w (n + 1) r / 2) := by
            rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ θ / 2)]
            calc (θ / 2) * |∑ j : Fin (n + 1), D n r (dropMutCoord ν₀ j φ)|
                ≤ (θ / 2) * ∑ j : Fin (n + 1), |D n r (dropMutCoord ν₀ j φ)| := by
                  gcongr; exact Finset.abs_sum_le_sum_abs _ _
              _ ≤ (θ / 2) * ∑ _j : Fin (n + 1), (M * (w (n + 1) r / 2)) := by
                  gcongr with j _
                  calc |D n r (dropMutCoord ν₀ j φ)|
                      ≤ α * w n r * ‖dropMutCoord ν₀ j φ‖ := hα_bound n (by omega) r hr _
                    _ ≤ M * w n r * 1 := by
                        have hnorm : ‖dropMutCoord ν₀ j φ‖ ≤ 1 :=
                          (norm_dropMutCoord_le _ _ _).trans hφ1
                        exact mul_le_mul (mul_le_mul_of_nonneg_right hα_le_M (hw_pos n r).le)
                          hnorm (norm_nonneg _) (mul_nonneg hM_nonneg (hw_pos n r).le)
                    _ = M * (w (n + 1) r / 2) := by rw [mul_one, hw_prev]
              _ = (θ * (n + 1 : ℝ) / 2) * M * (w (n + 1) r / 2) := by
                  simp [Finset.sum_const, nsmul_eq_mul]; ring
          have hsel1_bd (j : Fin (n + 1)) :
              |D (n + 2) r (selAddCoord σ j φ)| ≤ 2 * ‖σ‖ * M * w (n + 1) r := by
            have hnorm : ‖selAddCoord σ j φ‖ ≤ ‖σ‖ :=
              (norm_selAddCoord_le σ j φ).trans (by nlinarith [norm_nonneg σ])
            by_cases hle : n + 2 ≤ K
            · have hw_next : w (n + 2) r = 2 * w (n + 1) r := by
                unfold w
                have hexp : (((n + 2 : ℕ) : ℤ) - (K : ℤ)) =
                    (((n + 1 : ℕ) : ℤ) - (K : ℤ)) + 1 := by omega
                rw [hexp, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
              calc |D (n + 2) r (selAddCoord σ j φ)|
                  ≤ α * w (n + 2) r * ‖selAddCoord σ j φ‖ := hα_bound (n + 2) hle r hr _
                _ ≤ M * (2 * w (n + 1) r) * ‖σ‖ := by
                    rw [hw_next]
                    exact mul_le_mul
                      (mul_le_mul_of_nonneg_right hα_le_M (mul_nonneg zero_le_two (hw_pos _ _).le))
                      hnorm (norm_nonneg _) (by positivity)
                _ = 2 * ‖σ‖ * M * w (n + 1) r := by ring
            · have hnK : n + 1 = K := by omega
              have hw_ge1 : 1 ≤ w (n + 1) r := by
                unfold w; rw [hnK, sub_self, zpow_zero, one_mul]
                exact Real.one_le_exp (mul_nonneg hC_pos.le (sub_nonneg.mpr hr.1))
              have hMσ : 0 ≤ M * ‖σ‖ := mul_nonneg hM_nonneg (norm_nonneg σ)
              calc |D (n + 2) r (selAddCoord σ j φ)|
                  ≤ B * ‖selAddCoord σ j φ‖ := hbd (n + 2) r _ hr
                _ ≤ M * ‖σ‖ := mul_le_mul hB_le_M hnorm (norm_nonneg _) hM_nonneg
                _ ≤ 2 * ‖σ‖ * M * w (n + 1) r := by nlinarith [hMσ, hw_ge1]
          have hsel2_bd (j : Fin (n + 1)) :
              |D ((n + 1) + 2) r (tensorCyl φ (pairCyl σ))| ≤ 4 * ‖σ‖ * M * w (n + 1) r := by
            have hnorm : ‖tensorCyl φ (pairCyl σ)‖ ≤ ‖σ‖ :=
              (norm_tensorCyl_le φ (pairCyl σ)).trans
                ((mul_le_mul hφ1 (norm_pairCyl_le σ) (norm_nonneg _) zero_le_one).trans_eq
                  (one_mul ‖σ‖))
            by_cases hle : (n + 1) + 2 ≤ K
            · have hw_next2 : w ((n + 1) + 2) r = 4 * w (n + 1) r := by
                unfold w
                have hexp : ((((n + 1) + 2 : ℕ) : ℤ) - (K : ℤ)) =
                    (((n + 1 : ℕ) : ℤ) - (K : ℤ)) + 2 := by omega
                rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
              calc |D ((n + 1) + 2) r (tensorCyl φ (pairCyl σ))|
                  ≤ α * w ((n + 1) + 2) r * ‖tensorCyl φ (pairCyl σ)‖ :=
                    hα_bound ((n + 1) + 2) hle r hr _
                _ ≤ M * (4 * w (n + 1) r) * ‖σ‖ := by
                    rw [hw_next2]
                    exact mul_le_mul
                      (mul_le_mul_of_nonneg_right hα_le_M
                        (mul_nonneg (by norm_num) (hw_pos _ _).le))
                      hnorm (norm_nonneg _)
                      (mul_nonneg hM_nonneg (mul_nonneg (by norm_num) (hw_pos _ _).le))
                _ = 4 * ‖σ‖ * M * w (n + 1) r := by ring
            · have hge_half : (1 / 2 : ℝ) ≤ w (n + 1) r := by
                unfold w
                have hpow : (2 : ℝ) ^ (-1 : ℤ) ≤ (2 : ℝ) ^ (((n + 1 : ℕ) : ℤ) - (K : ℤ)) :=
                  zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
                have hexp : 1 ≤ Real.exp (C * (r - s)) :=
                  Real.one_le_exp (mul_nonneg hC_pos.le (sub_nonneg.mpr hr.1))
                calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) * 1 := by norm_num
                  _ ≤ (2 : ℝ) ^ (((n + 1 : ℕ) : ℤ) - (K : ℤ)) * Real.exp (C * (r - s)) :=
                      mul_le_mul hpow hexp zero_le_one (zpow_nonneg (by norm_num) _)
              have hMσ : 0 ≤ M * ‖σ‖ := mul_nonneg hM_nonneg (norm_nonneg σ)
              calc |D ((n + 1) + 2) r (tensorCyl φ (pairCyl σ))|
                  ≤ B * ‖tensorCyl φ (pairCyl σ)‖ := hbd ((n + 1) + 2) r _ hr
                _ ≤ M * ‖σ‖ := mul_le_mul hB_le_M hnorm (norm_nonneg _) hM_nonneg
                _ ≤ 4 * ‖σ‖ * M * w (n + 1) r := by nlinarith [hMσ, hge_half]
          have hsel_bd :
              |∑ j : Fin (n + 1),
                (D (n + 2) r (selAddCoord σ j φ) -
                  D ((n + 1) + 2) r (tensorCyl φ (pairCyl σ)))| ≤
              6 * (n + 1 : ℝ) * ‖σ‖ * M * w (n + 1) r := by
            calc |∑ j : Fin (n + 1),
                    (D (n + 2) r (selAddCoord σ j φ) -
                      D ((n + 1) + 2) r (tensorCyl φ (pairCyl σ)))|
                ≤ ∑ j : Fin (n + 1),
                    |D (n + 2) r (selAddCoord σ j φ) -
                      D ((n + 1) + 2) r (tensorCyl φ (pairCyl σ))| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _j : Fin (n + 1), (6 * ‖σ‖ * M * w (n + 1) r) := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  calc |D (n + 2) r (selAddCoord σ j φ) -
                          D ((n + 1) + 2) r (tensorCyl φ (pairCyl σ))|
                      ≤ |D (n + 2) r (selAddCoord σ j φ)| +
                          |D ((n + 1) + 2) r (tensorCyl φ (pairCyl σ))| := abs_sub _ _
                    _ ≤ 2 * ‖σ‖ * M * w (n + 1) r + 4 * ‖σ‖ * M * w (n + 1) r :=
                        add_le_add (hsel1_bd j) (hsel2_bd j)
                    _ = 6 * ‖σ‖ * M * w (n + 1) r := by ring
              _ = 6 * (n + 1 : ℝ) * ‖σ‖ * M * w (n + 1) r := by
                  simp [Finset.sum_const, nsmul_eq_mul]; ring
          have hquad :
              lam (n + 1) / 2 + 6 * (n + 1 : ℝ) * ‖σ‖ ≤ lam (n + 1) + C - 1 := by
            have hsq : 0 ≤ ((n + 1 : ℝ) - (12 * ‖σ‖ + 1 / 2)) ^ 2 := sq_nonneg _
            have hθm : 0 ≤ θ * (n + 1 : ℝ) :=
              mul_nonneg hθ (add_nonneg (Nat.cast_nonneg n) zero_le_one)
            rw [hlam_eq]
            dsimp only [C]
            nlinarith [norm_nonneg σ]
          calc |R r|
              ≤ |(1 / 2 : ℝ) * ∑ j : Fin (n + 1), ∑ i ∈ (Finset.univ.erase j).attach,
                    D n r (dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 φ)| +
                |(θ / 2) * ∑ j : Fin (n + 1), D n r (dropMutCoord ν₀ j φ)| +
                |∑ j : Fin (n + 1),
                    (D (n + 2) r (selAddCoord σ j φ) -
                      D ((n + 1) + 2) r (tensorCyl φ (pairCyl σ)))| :=
                (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
            _ ≤ ((n + 1 : ℝ) * n / 2) * M * (w (n + 1) r / 2) +
                (θ * (n + 1 : ℝ) / 2) * M * (w (n + 1) r / 2) +
                6 * (n + 1 : ℝ) * ‖σ‖ * M * w (n + 1) r :=
                add_le_add (add_le_add hcoal_bd hmut_bd) hsel_bd
            _ = (lam (n + 1) / 2 + 6 * (n + 1 : ℝ) * ‖σ‖) * M * w (n + 1) r := by
                rw [hlam_eq]; ring
            _ ≤ (lam (n + 1) + C - 1) * M * w (n + 1) r :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hquad hM_nonneg)
                  (hw_pos (n + 1) r).le
        -- Integrate the bound over `[s, t]`.
        have hpos_den : 0 < lam (n + 1) + C := by linarith [hlam_nonneg (n + 1), hC_pos]
        have hexp_int :
            (∫ r in s..t, Real.exp (-lam (n + 1) * (t - r)) * w (n + 1) r) =
              w (n + 1) t * ((1 - Real.exp (-(lam (n + 1) + C) * (t - s))) /
                (lam (n + 1) + C)) := by
          have hrew : ∀ r : ℝ,
              Real.exp (-lam (n + 1) * (t - r)) * w (n + 1) r =
              (2 : ℝ) ^ (((n + 1 : ℕ) : ℤ) - (K : ℤ)) *
                Real.exp (-lam (n + 1) * t - C * s) *
                Real.exp ((lam (n + 1) + C) * r) := by
            intro r; unfold w
            rw [mul_left_comm (Real.exp (-lam (n + 1) * (t - r))), ← Real.exp_add,
              mul_assoc ((2 : ℝ) ^ (((n + 1 : ℕ) : ℤ) - (K : ℤ))), ← Real.exp_add]
            congr 2; ring
          simp_rw [hrew, intervalIntegral.integral_const_mul]
          have hftc_exp :
              (∫ r in s..t, Real.exp ((lam (n + 1) + C) * r)) =
                (Real.exp ((lam (n + 1) + C) * t) - Real.exp ((lam (n + 1) + C) * s)) /
                  (lam (n + 1) + C) := by
            have hderiv (r : ℝ) :
                HasDerivAt (fun u => Real.exp ((lam (n + 1) + C) * u) / (lam (n + 1) + C))
                  (Real.exp ((lam (n + 1) + C) * r)) r := by
              have h1 : HasDerivAt (fun u : ℝ => (lam (n + 1) + C) * u) (lam (n + 1) + C) r := by
                simpa using (hasDerivAt_id r).const_mul (lam (n + 1) + C)
              have h2 := (h1.exp).div_const (lam (n + 1) + C)
              convert h2 using 1
              field_simp [hpos_den.ne']
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hderiv r)
              ((Real.continuous_exp.comp
                (continuous_const.mul continuous_id)).intervalIntegrable s t),
              sub_div]
          rw [hftc_exp]
          unfold w
          have h1 : Real.exp (-lam (n + 1) * t - C * s) *
              (Real.exp ((lam (n + 1) + C) * t) - Real.exp ((lam (n + 1) + C) * s)) =
              Real.exp (C * (t - s)) * (1 - Real.exp (-(lam (n + 1) + C) * (t - s))) := by
            rw [mul_sub, mul_sub, mul_one, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 1 <;> congr 1 <;> ring
          rw [mul_div_assoc', mul_assoc, h1]
          ring
        have hD_abs :
            |D (n + 1) t φ| ≤
              ((lam (n + 1) + C - 1) / (lam (n + 1) + C)) * M * w (n + 1) t := by
          rw [hD_repr]
          have hint1 : IntervalIntegrable
              (fun r => Real.exp (-lam (n + 1) * (t - r)) * R r) volume s t :=
            ((Real.continuous_exp.comp (continuous_const.mul
              (continuous_const.sub continuous_id))).continuousOn.mul
              hR_cont).mono (Set.Icc_subset_Icc_right ht.2) |>.intervalIntegrable_of_Icc ht.1
          have hint2 : IntervalIntegrable
              (fun r => (lam (n + 1) + C - 1) * M *
                (Real.exp (-lam (n + 1) * (t - r)) * w (n + 1) r)) volume s t :=
            (continuous_const.mul ((Real.continuous_exp.comp
              (continuous_const.mul (continuous_const.sub continuous_id))).mul
              (continuous_const.mul (Real.continuous_exp.comp
                (continuous_const.mul
                  (continuous_id.sub continuous_const)))))).intervalIntegrable s t
          calc |∫ r in s..t, Real.exp (-lam (n + 1) * (t - r)) * R r|
              ≤ ∫ r in s..t, |Real.exp (-lam (n + 1) * (t - r)) * R r| :=
                intervalIntegral.abs_integral_le_integral_abs ht.1
            _ ≤ ∫ r in s..t, (lam (n + 1) + C - 1) * M *
                  (Real.exp (-lam (n + 1) * (t - r)) * w (n + 1) r) := by
                refine intervalIntegral.integral_mono_on ht.1 hint1.abs hint2 fun r hr => ?_
                rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                have hrT : r ∈ Set.Icc s T := ⟨hr.1, hr.2.trans ht.2⟩
                calc Real.exp (-lam (n + 1) * (t - r)) * |R r|
                    ≤ Real.exp (-lam (n + 1) * (t - r)) *
                        ((lam (n + 1) + C - 1) * M * w (n + 1) r) :=
                      mul_le_mul_of_nonneg_left (hR_bound r hrT) (Real.exp_pos _).le
                  _ = (lam (n + 1) + C - 1) * M *
                        (Real.exp (-lam (n + 1) * (t - r)) * w (n + 1) r) := by ring
            _ = (lam (n + 1) + C - 1) * M *
                  (w (n + 1) t * ((1 - Real.exp (-(lam (n + 1) + C) * (t - s))) /
                    (lam (n + 1) + C))) := by
                rw [intervalIntegral.integral_const_mul, hexp_int]
            _ ≤ (lam (n + 1) + C - 1) * M * (w (n + 1) t * (1 / (lam (n + 1) + C))) := by
                have hcoeff_nn : 0 ≤ (lam (n + 1) + C - 1) * M :=
                  mul_nonneg (by linarith [hlam_nonneg (n + 1), hC_ge]) hM_nonneg
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hw_pos _ _).le)
                  hcoeff_nn
                exact div_le_div_of_nonneg_right
                  (sub_le_self 1 (Real.exp_pos _).le) hpos_den.le
            _ = ((lam (n + 1) + C - 1) / (lam (n + 1) + C)) * M * w (n + 1) t := by ring
        rw [div_le_iff₀ (hw_pos (n + 1) t)]
        have hfrac : (lam (n + 1) + C - 1) / (lam (n + 1) + C) ≤ 1 - 1 / (lam K + C) := by
          have h1 : (lam (n + 1) + C - 1) / (lam (n + 1) + C) = 1 - 1 / (lam (n + 1) + C) := by
            rw [sub_div, div_self hpos_den.ne']
          rw [h1]
          have hden_le : lam (n + 1) + C ≤ lam K + C := by linarith [hlam_mono hmK]
          linarith [one_div_le_one_div_of_le hpos_den hden_le]
        calc |D (n + 1) t φ|
            ≤ ((lam (n + 1) + C - 1) / (lam (n + 1) + C)) * M * w (n + 1) t := hD_abs
          _ ≤ (1 - 1 / (lam K + C)) * M * w (n + 1) t :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfrac hM_nonneg)
                (hw_pos _ _).le
    have hα_le_B : α ≤ B := by
      by_contra hgt
      push Not at hgt
      have hM_eq : M = α := max_eq_left hgt.le
      have hα_pos : 0 < α := lt_of_le_of_lt hB hgt
      have hdenK : 0 < lam K + C := by linarith [hlam_nonneg K, hC_pos]
      have hlt : (1 - 1 / (lam K + C)) * α < α := by
        have : 0 < 1 / (lam K + C) := one_div_pos.mpr hdenK
        nlinarith
      rw [hM_eq] at hα_contract
      linarith
    intro m hmK t ht φ
    exact (hα_bound m hmK t ht φ).trans (by
      unfold w
      have h1 : α * ((2 : ℝ) ^ ((m : ℤ) - (K : ℤ)) * Real.exp (C * (t - s))) * ‖φ‖ ≤
          B * ((2 : ℝ) ^ ((m : ℤ) - (K : ℤ)) * Real.exp (C * (t - s))) * ‖φ‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hα_le_B (hw_pos m t).le) (norm_nonneg φ)
      linarith)
  -- Let `K → ∞` for any fixed `(m, t, φ)`.
  intro m t φ ht
  by_contra hne
  have hpos : 0 < |D m t φ| := abs_pos.mpr hne
  have htend : Tendsto (fun K : ℕ =>
      B * (2 : ℝ) ^ ((m : ℤ) - (K : ℤ)) * Real.exp (C * (t - s)) * ‖φ‖) atTop (𝓝 0) := by
    have hrew : (fun K : ℕ =>
        B * (2 : ℝ) ^ ((m : ℤ) - (K : ℤ)) * Real.exp (C * (t - s)) * ‖φ‖) =
        fun K : ℕ => (B * (2 : ℝ) ^ (m : ℤ) * Real.exp (C * (t - s)) * ‖φ‖) *
          ((1 / 2 : ℝ) ^ K) := by
      funext K
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_natCast,
        zpow_natCast, one_div, inv_pow]
      ring
    rw [hrew]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul _
  obtain ⟨K, hKm, hKlt⟩ : ∃ K : ℕ, max m 1 ≤ K ∧
      B * (2 : ℝ) ^ ((m : ℤ) - (K : ℤ)) * Real.exp (C * (t - s)) * ‖φ‖ < |D m t φ| := by
    have hev1 : ∀ᶠ K : ℕ in atTop, max m 1 ≤ K := eventually_ge_atTop (max m 1)
    have hev2 : ∀ᶠ K : ℕ in atTop,
        B * (2 : ℝ) ^ ((m : ℤ) - (K : ℤ)) * Real.exp (C * (t - s)) * ‖φ‖ < |D m t φ| :=
      htend.eventually (gt_mem_nhds hpos)
    exact (hev1.and hev2).exists
  have hle := hcap K (le_trans (le_max_right m 1) hKm) m (le_trans (le_max_left m 1) hKm) t ht φ
  linarith

/-- Source: ethier_kurtz1986, ch. 10, sec. 4; ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem IsFVPathLaw.unique {θ : ℝ} (hθ : 0 ≤ θ) {ν₀ : ProbabilityMeasure E} {σ : C(E × E, ℝ)}
    {Λ₀ : Measure (ProbabilityMeasure E)} {P Q : Measure C(ℝ≥0, ProbabilityMeasure E)}
    (hP : IsFVPathLaw θ ν₀ σ Λ₀ P) (hQ : IsFVPathLaw θ ν₀ σ Λ₀ Q) :
    P = Q := by
  let : IsProbabilityMeasure P := hP.prob
  let : IsProbabilityMeasure Q := hQ.prob
  let : BorelSpace (ProbabilityMeasure E) := probabilityMeasure_borelSpace
  let : SecondCountableTopology (ProbabilityMeasure E) :=
    probabilityMeasure_secondCountableTopology
  -- Step 1: prove equality of finite-dimensional distributions on nondecreasing grids by induction.
  have hfdd_mono : ∀ (k : ℕ) (t : Fin k → ℝ≥0), Monotone t →
      ∀ (H : C(Fin k → ProbabilityMeasure E, ℝ)),
        (∫ w, H (fun j => w (t j)) ∂P) = ∫ w, H (fun j => w (t j)) ∂Q := by
    intro k
    induction k with
    | zero =>
      intro t _ H
      have hconst (w : C(ℝ≥0, ProbabilityMeasure E)) :
          H (fun j => w (t j)) = H Fin.elim0 := by
        congr 1; funext j; exact Fin.elim0 j
      simp_rw [hconst, integral_const]
      simp [Measure.real]
    | succ k ih =>
      intro t ht H
      let u : Fin k → ℝ≥0 := fun j => t j.castSucc
      have hu_mono : Monotone u := fun a b hab => ht (Fin.castSucc_le_castSucc_iff.mpr hab)
      let t_last : ℝ≥0 := t (Fin.last k)
      have hu_le : ∀ j : Fin k, u j ≤ t_last := fun j => ht (Fin.le_last j.castSucc)
      -- Use `measure_eq_of_forall_prod_cylEval_eq` on the product space.
      let π : C(ℝ≥0, ProbabilityMeasure E) →
          (Fin k → ProbabilityMeasure E) × ProbabilityMeasure E :=
        fun w => (fun j => w (u j), w t_last)
      have hπm : Measurable π :=
        (Measurable.of_eval fun j => ContinuousMap.measurable_eval (u j)).prodMk
          (ContinuousMap.measurable_eval t_last)
      let eSnoc : (Fin k → ProbabilityMeasure E) × ProbabilityMeasure E →
          (Fin (k + 1) → ProbabilityMeasure E) := fun p => Fin.snoc p.1 p.2
      have heSnoc_cont : Continuous eSnoc :=
        continuous_pi fun j => by
          refine Fin.lastCases ?_ (fun i => ?_) j
          · simp only [eSnoc, Fin.snoc_last]; exact continuous_snd
          · simp only [eSnoc, Fin.snoc_castSucc]; exact (continuous_apply i).comp continuous_fst
      have hπ_eq : P.map π = Q.map π := by
        refine measure_eq_of_forall_prod_cylEval_eq fun Hpast m φ => ?_
        have hcont_prod : Continuous
            (fun p : (Fin k → ProbabilityMeasure E) × ProbabilityMeasure E =>
              Hpast p.1 * cylEval φ p.2) :=
          (Hpast.continuous.comp continuous_fst).mul ((continuous_cylEval φ).comp continuous_snd)
        rw [integral_map hπm.aemeasurable hcont_prod.aestronglyMeasurable,
          integral_map hπm.aemeasurable hcont_prod.aestronglyMeasurable]
        -- Choose base time `s₀`: `0` when `k = 0`, else `u (Fin.last (k - 1))`.
        let s₀ : ℝ≥0 := match k, u with
          | 0, _ => 0
          | k' + 1, u' => u' (Fin.last k')
        have hu_le_s0 : ∀ j : Fin k, u j ≤ s₀ := by
          cases k with
          | zero => intro j; exact Fin.elim0 j
          | succ k' => intro j; exact hu_mono (Fin.le_last j)
        have hs0_le : s₀ ≤ t_last := by
          cases k with
          | zero => exact bot_le
          | succ k' => exact hu_le (Fin.last k')
        -- Define `D n r ψ = E_P[Hpast(w(u)) * cylEval ψ (w(r))] - E_Q[...]`.
        let D (n : ℕ) (r : ℝ) (ψ : C(Fin n → E, ℝ)) : ℝ :=
          (∫ w, Hpast (fun j => w (u j)) * cylEval ψ (w r.toNNReal) ∂P) -
            (∫ w, Hpast (fun j => w (u j)) * cylEval ψ (w r.toNNReal) ∂Q)
        have hD_s0 (n : ℕ) (ψ : C(Fin n → E, ℝ)) : D n (s₀ : ℝ) ψ = 0 := by
          simp only [D, Real.toNNReal_coe]
          cases k with
          | zero =>
            have hconst (w : C(ℝ≥0, ProbabilityMeasure E)) :
                Hpast (fun j => w (u j)) = Hpast Fin.elim0 := by
              congr 1; funext j; exact Fin.elim0 j
            simp_rw [hconst, integral_const_mul]
            have hev : (∫ w, cylEval ψ (w (0 : ℝ≥0)) ∂P) = ∫ w, cylEval ψ (w (0 : ℝ≥0)) ∂Q := by
              have h1 := integral_map (ContinuousMap.measurable_eval (0 : ℝ≥0)).aemeasurable
                (continuous_cylEval ψ).aestronglyMeasurable (μ := P)
              have h2 := integral_map (ContinuousMap.measurable_eval (0 : ℝ≥0)).aemeasurable
                (continuous_cylEval ψ).aestronglyMeasurable (μ := Q)
              rw [← h1, ← h2, hP.init, hQ.init]
            rw [hev, sub_self]
          | succ k' =>
            let Hfull : C(Fin (k' + 1) → ProbabilityMeasure E, ℝ) :=
              ⟨fun z => Hpast z * cylEval ψ (z (Fin.last k')),
                Hpast.continuous.mul ((continuous_cylEval ψ).comp (continuous_apply _))⟩
            have heq := ih u hu_mono Hfull
            exact sub_eq_zero.mpr heq
        have hD_bd (n : ℕ) (r : ℝ) (ψ : C(Fin n → E, ℝ)) (_ : r ∈ Set.Icc (s₀ : ℝ) (t_last : ℝ)) :
            |D n r ψ| ≤ (2 * ‖Hpast‖) * ‖ψ‖ := by
          have hbd_law (R : Measure C(ℝ≥0, ProbabilityMeasure E)) [IsProbabilityMeasure R] :
              |∫ w, Hpast (fun j => w (u j)) * cylEval ψ (w r.toNNReal) ∂ R| ≤ ‖Hpast‖ * ‖ψ‖ := by
            have hInt : Integrable (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
                Hpast (fun j => w (u j)) * cylEval ψ (w r.toNNReal)) R :=
              (integrable_const (‖Hpast‖ * ‖ψ‖)).mono'
                ((Hpast.continuous.comp (continuous_pi fun j =>
                  continuous_eval_const (u j))).mul
                  ((continuous_cylEval ψ).comp
                    (continuous_eval_const r.toNNReal))).aestronglyMeasurable
                (Eventually.of_forall fun w => by
                  rw [Real.norm_eq_abs, abs_mul]
                  exact mul_le_mul
                    (by rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm _ _)
                    (abs_cylEval_le (norm_nonneg ψ) (fun x => by
                      rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm ψ x) _)
                    (abs_nonneg _) (norm_nonneg Hpast))
            calc |∫ w, Hpast (fun j => w (u j)) * cylEval ψ (w r.toNNReal) ∂ R|
                ≤ ∫ w, |Hpast (fun j => w (u j)) * cylEval ψ (w r.toNNReal)| ∂ R :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ _, ‖Hpast‖ * ‖ψ‖ ∂ R := integral_mono hInt.abs (integrable_const _) fun w => by
                  rw [abs_mul]
                  exact mul_le_mul
                    (by rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm _ _)
                    (abs_cylEval_le (norm_nonneg ψ) (fun x => by
                      rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm ψ x) _)
                    (abs_nonneg _) (norm_nonneg Hpast)
              _ = ‖Hpast‖ * ‖ψ‖ := by simp
          calc |D n r ψ|
              ≤ |∫ w, Hpast (fun j => w (u j)) * cylEval ψ (w r.toNNReal) ∂P| +
                |∫ w, Hpast (fun j => w (u j)) * cylEval ψ (w r.toNNReal) ∂Q| := abs_sub _ _
            _ ≤ ‖Hpast‖ * ‖ψ‖ + ‖Hpast‖ * ‖ψ‖ := add_le_add (hbd_law P) (hbd_law Q)
            _ = (2 * ‖Hpast‖) * ‖ψ‖ := by ring
        have hD_cont (n : ℕ) (ψ : C(Fin n → E, ℝ)) :
            ContinuousOn (fun r => D n r ψ) (Set.Icc (s₀ : ℝ) (t_last : ℝ)) := by
          have hc_law (R : Measure C(ℝ≥0, ProbabilityMeasure E)) [IsProbabilityMeasure R] :
              Continuous (fun r : ℝ =>
                ∫ w, Hpast (fun j => w (u j)) * cylEval ψ (w r.toNNReal) ∂ R) := by
            refine continuous_of_dominated (bound := fun _ => ‖Hpast‖ * ‖ψ‖) ?_ ?_
              (integrable_const _) ?_
            · intro r
              exact ((Hpast.continuous.comp (continuous_pi fun j =>
                continuous_eval_const (u j))).mul
                ((continuous_cylEval ψ).comp
                  (continuous_eval_const r.toNNReal))).aestronglyMeasurable
            · intro r
              exact Eventually.of_forall fun w => by
                rw [Real.norm_eq_abs, abs_mul]
                exact mul_le_mul
                    (by rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm _ _)
                  (abs_cylEval_le (norm_nonneg ψ) (fun x => by
                    rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm ψ x) _)
                  (abs_nonneg _) (norm_nonneg Hpast)
            · exact Eventually.of_forall fun w =>
                continuous_const.mul ((continuous_cylEval ψ).comp
                  (w.continuous.comp continuous_real_toNNReal))
          exact ((hc_law P).sub (hc_law Q)).continuousOn
        have hD_smul (n : ℕ) (r : ℝ) (c : ℝ) (ψ : C(Fin n → E, ℝ)) :
            D n r (c • ψ) = c * D n r ψ := by
          have hcyl_smul (μ : ProbabilityMeasure E) : cylEval (c • ψ) μ = c * cylEval ψ μ := by
            unfold cylEval; exact integral_const_mul c _
          simp only [D, hcyl_smul]
          have h1 : ∀ (R : Measure C(ℝ≥0, ProbabilityMeasure E)),
              (∫ w, Hpast (fun j => w (u j)) * (c * cylEval ψ (w r.toNNReal)) ∂ R) =
                c * ∫ w, Hpast (fun j => w (u j)) * cylEval ψ (w r.toNNReal) ∂ R := fun R => by
            rw [← integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun w => by ring)
          rw [h1 P, h1 Q]; ring
        -- Extract integral equation from `IsFVPathLaw.martingale` via Fubini.
        have hD_int_eq (n : ℕ) (ψ : C(Fin n → E, ℝ)) (r : ℝ)
            (hr : r ∈ Set.Icc (s₀ : ℝ) (t_last : ℝ)) :
            D n r ψ = ∫ v in (s₀ : ℝ)..r,
              ((∫ w, Hpast (fun j => w (u j)) * fvGenerator θ ν₀ σ ψ (w v.toNNReal) ∂P) -
                (∫ w, Hpast (fun j => w (u j)) * fvGenerator θ ν₀ σ ψ (w v.toNNReal) ∂Q)) := by
          have hr0 : 0 ≤ r := le_trans s₀.2 hr.1
          let r' : ℝ≥0 := r.toNNReal
          have hr'_coe : (r' : ℝ) = r := Real.coe_toNNReal r hr0
          have hs0_r' : s₀ ≤ r' := by rw [← NNReal.coe_le_coe, hr'_coe]; exact hr.1
          have hlaw_step (R : Measure C(ℝ≥0, ProbabilityMeasure E))
              (hR : IsFVPathLaw θ ν₀ σ Λ₀ R) :
              (∫ w, Hpast (fun j => w (u j)) * cylEval ψ (w r') ∂ R) -
                (∫ w, Hpast (fun j => w (u j)) * cylEval ψ (w s₀) ∂ R) =
              ∫ v in (s₀ : ℝ)..r,
                ∫ w, Hpast (fun j => w (u j)) * fvGenerator θ ν₀ σ ψ (w v.toNNReal) ∂ R := by
            let : IsProbabilityMeasure R := hR.prob
            have hm := hR.martingale k u Hpast s₀ r' hu_le_s0 hs0_r' n ψ
            rw [hr'_coe] at hm
            let K : ℝ := ((n : ℝ) * n + |θ| * n + 2 * n * ‖σ‖) * ‖ψ‖
            have hInt_cyl (q : ℝ≥0) : Integrable (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
                Hpast (fun j => w (u j)) * cylEval ψ (w q)) R :=
              (integrable_const (‖Hpast‖ * ‖ψ‖)).mono'
                ((Hpast.continuous.comp (continuous_pi fun j =>
                  continuous_eval_const (u j))).mul
                  ((continuous_cylEval ψ).comp
                    (continuous_eval_const q))).aestronglyMeasurable
                (Eventually.of_forall fun w => by
                  rw [Real.norm_eq_abs, abs_mul]
                  exact mul_le_mul
                    (by rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm _ _)
                    (abs_cylEval_le (norm_nonneg ψ) (fun x => by
                      rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm ψ x) _)
                    (abs_nonneg _) (norm_nonneg Hpast))
            have hjoint_cont : Continuous
                (fun p : C(ℝ≥0, ProbabilityMeasure E) × ℝ =>
                  Hpast (fun j => p.1 (u j)) * fvGenerator θ ν₀ σ ψ (p.1 p.2.toNNReal)) :=
              (Hpast.continuous.comp (continuous_pi fun j =>
                (continuous_eval_const (u j)).comp continuous_fst)).mul
                ((continuous_fvGenerator θ ν₀ σ ψ).comp
                  (continuous_eval.comp (continuous_fst.prodMk
                    (continuous_real_toNNReal.comp continuous_snd))))
            have hjoint_Int : Integrable
                (fun p : C(ℝ≥0, ProbabilityMeasure E) × ℝ =>
                  Hpast (fun j => p.1 (u j)) * fvGenerator θ ν₀ σ ψ (p.1 p.2.toNNReal))
                (R.prod (volume.restrict (Set.Ioc (s₀ : ℝ) r))) := by
              have : IsFiniteMeasure (volume.restrict (Set.Ioc (s₀ : ℝ) r)) :=
                isFiniteMeasure_restrict.mpr (by simp)
              exact (integrable_const (‖Hpast‖ * K)).mono' hjoint_cont.aestronglyMeasurable
                (Eventually.of_forall fun p => by
                  rw [Real.norm_eq_abs, abs_mul]
                  exact mul_le_mul
                    (by rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm _ _)
                    (abs_fvGenerator_le θ ν₀ σ ψ _) (abs_nonneg _) (norm_nonneg Hpast))
            have hInt_gen : Integrable (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
                Hpast (fun j => w (u j)) *
                  ∫ v in (s₀ : ℝ)..r, fvGenerator θ ν₀ σ ψ (w v.toNNReal)) R := by
              have hrew : (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
                  Hpast (fun j => w (u j)) *
                    ∫ v in (s₀ : ℝ)..r, fvGenerator θ ν₀ σ ψ (w v.toNNReal)) =
                  fun w => ∫ v in Set.Ioc (s₀ : ℝ) r,
                    Hpast (fun j => w (u j)) * fvGenerator θ ν₀ σ ψ (w v.toNNReal) := by
                funext w
                rw [intervalIntegral.integral_of_le hr.1, ← integral_const_mul]
              rw [hrew]
              exact hjoint_Int.integral_prod_left
            have hsplit :
                (∫ w, Hpast (fun j => w (u j)) *
                    (cylEval ψ (w r') - cylEval ψ (w s₀) -
                      ∫ v in (s₀ : ℝ)..r, fvGenerator θ ν₀ σ ψ (w v.toNNReal)) ∂ R) =
                (∫ w, Hpast (fun j => w (u j)) * cylEval ψ (w r') ∂ R) -
                  (∫ w, Hpast (fun j => w (u j)) * cylEval ψ (w s₀) ∂ R) -
                  (∫ w, Hpast (fun j => w (u j)) *
                    (∫ v in (s₀ : ℝ)..r, fvGenerator θ ν₀ σ ψ (w v.toNNReal)) ∂ R) := by
              have hfun : (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
                  Hpast (fun j => w (u j)) *
                    (cylEval ψ (w r') - cylEval ψ (w s₀) -
                      ∫ v in (s₀ : ℝ)..r, fvGenerator θ ν₀ σ ψ (w v.toNNReal))) =
                  fun w =>
                    (Hpast (fun j => w (u j)) * cylEval ψ (w r') -
                      Hpast (fun j => w (u j)) * cylEval ψ (w s₀)) -
                    Hpast (fun j => w (u j)) *
                      ∫ v in (s₀ : ℝ)..r, fvGenerator θ ν₀ σ ψ (w v.toNNReal) := by
                funext w; ring
              have hInt_cyl_sub : Integrable (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
                  Hpast (fun j => w (u j)) * cylEval ψ (w r') -
                    Hpast (fun j => w (u j)) * cylEval ψ (w s₀)) R :=
                (hInt_cyl r').sub (hInt_cyl s₀)
              rw [hfun, integral_sub hInt_cyl_sub hInt_gen,
                integral_sub (hInt_cyl r') (hInt_cyl s₀)]
            rw [hsplit] at hm
            have hfub :
                (∫ w, Hpast (fun j => w (u j)) *
                  (∫ v in (s₀ : ℝ)..r, fvGenerator θ ν₀ σ ψ (w v.toNNReal)) ∂ R) =
                ∫ v in (s₀ : ℝ)..r,
                  ∫ w, Hpast (fun j => w (u j)) * fvGenerator θ ν₀ σ ψ (w v.toNNReal) ∂ R := by
              simp_rw [intervalIntegral.integral_of_le hr.1, ← integral_const_mul]
              exact integral_integral_swap hjoint_Int
            linarith
          have hPstep := hlaw_step P hP
          have hQstep := hlaw_step Q hQ
          have hsub_D : D n r ψ - D n (s₀ : ℝ) ψ =
              ((∫ w, Hpast (fun j => w (u j)) * cylEval ψ (w r') ∂P) -
                (∫ w, Hpast (fun j => w (u j)) * cylEval ψ (w s₀) ∂P)) -
              ((∫ w, Hpast (fun j => w (u j)) * cylEval ψ (w r') ∂Q) -
                (∫ w, Hpast (fun j => w (u j)) * cylEval ψ (w s₀) ∂Q)) := by
            simp only [D, r', Real.toNNReal_coe]; ring
          have hcont_g (R : Measure C(ℝ≥0, ProbabilityMeasure E)) [IsProbabilityMeasure R] :
              Continuous (fun v : ℝ =>
                ∫ w, Hpast (fun j => w (u j)) * fvGenerator θ ν₀ σ ψ (w v.toNNReal) ∂ R) := by
            let K : ℝ := ((n : ℝ) * n + |θ| * n + 2 * n * ‖σ‖) * ‖ψ‖
            refine continuous_of_dominated (bound := fun _ => ‖Hpast‖ * K) ?_ ?_
              (integrable_const _) ?_
            · intro v
              exact ((Hpast.continuous.comp (continuous_pi fun j =>
                continuous_eval_const (u j))).mul
                ((continuous_fvGenerator θ ν₀ σ ψ).comp
                  (continuous_eval_const v.toNNReal))).aestronglyMeasurable
            · intro v
              exact Eventually.of_forall fun w => by
                rw [Real.norm_eq_abs, abs_mul]
                exact mul_le_mul
                    (by rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm _ _)
                  (abs_fvGenerator_le θ ν₀ σ ψ _) (abs_nonneg _) (norm_nonneg Hpast)
            · exact Eventually.of_forall fun w =>
                continuous_const.mul ((continuous_fvGenerator θ ν₀ σ ψ).comp
                  (w.continuous.comp continuous_real_toNNReal))
          rw [hD_s0 n ψ, sub_zero, hPstep, hQstep,
            ← intervalIntegral.integral_sub ((hcont_g P).intervalIntegrable _ _)
              ((hcont_g Q).intervalIntegrable _ _)] at hsub_D
          exact hsub_D
        have hD_eq0 (ψ : C(Fin 0 → E, ℝ)) (r : ℝ) (hr : r ∈ Set.Icc (s₀ : ℝ) (t_last : ℝ)) :
            D 0 r ψ = 0 := by
          rw [hD_int_eq 0 ψ r hr]
          have hgen0 (μ : ProbabilityMeasure E) : fvGenerator θ ν₀ σ ψ μ = 0 := by
            simp [fvGenerator, fvNeutralGen, fvCoalGen, fvMutGen, fvSelGen]
          simp [hgen0]
        have hD_eq_succ (n : ℕ) (ψ : C(Fin (n + 1) → E, ℝ)) (r : ℝ)
            (hr : r ∈ Set.Icc (s₀ : ℝ) (t_last : ℝ)) :
            D (n + 1) r ψ = ∫ v in (s₀ : ℝ)..r,
              (-(((n + 1 : ℝ) * n + θ * (n + 1 : ℝ)) / 2) * D (n + 1) v ψ +
                ((1 / 2 : ℝ) * ∑ j : Fin (n + 1),
                    ∑ i ∈ (Finset.univ.erase j).attach,
                      D n v (dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 ψ) +
                  (θ / 2) * ∑ j : Fin (n + 1), D n v (dropMutCoord ν₀ j ψ) +
                  ∑ j : Fin (n + 1),
                    (D (n + 2) v (selAddCoord σ j ψ) -
                      D ((n + 1) + 2) v (tensorCyl ψ (pairCyl σ))))) := by
          rw [hD_int_eq (n + 1) ψ r hr]
          refine intervalIntegral.integral_congr fun v _ => ?_
          have hgen_expand (μ : ProbabilityMeasure E) :
              fvGenerator θ ν₀ σ ψ μ =
                -(((n + 1 : ℝ) * n + θ * (n + 1 : ℝ)) / 2) * cylEval ψ μ +
                  ((1 / 2 : ℝ) * ∑ j : Fin (n + 1),
                      ∑ i ∈ (Finset.univ.erase j).attach,
                        cylEval (dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 ψ) μ +
                    (θ / 2) * ∑ j : Fin (n + 1), cylEval (dropMutCoord ν₀ j ψ) μ +
                    ∑ j : Fin (n + 1),
                      (cylEval (selAddCoord σ j ψ) μ -
                        cylEval (tensorCyl ψ (pairCyl σ)) μ)) := by
            unfold fvGenerator fvNeutralGen fvCoalGen fvMutGen fvSelGen
            have hcoal :
                (∑ j : Fin (n + 1), ∑ i ∈ Finset.univ.erase j,
                    (cylEval (copyCoord i j ψ) μ - cylEval ψ μ)) =
                  (∑ j : Fin (n + 1), ∑ i ∈ (Finset.univ.erase j).attach,
                    cylEval (dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 ψ) μ) -
                  (n + 1 : ℝ) * n * cylEval ψ μ := by
              have h1 : ∀ j : Fin (n + 1),
                  (∑ i ∈ Finset.univ.erase j, (cylEval (copyCoord i j ψ) μ - cylEval ψ μ)) =
                    (∑ i ∈ (Finset.univ.erase j).attach,
                      cylEval (dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 ψ) μ) -
                    (n : ℝ) * cylEval ψ μ := fun j => by
                rw [Finset.sum_sub_distrib, Finset.sum_const,
                  Finset.card_erase_of_mem (Finset.mem_univ j), nsmul_eq_mul]
                simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
                congr 1
                rw [← Finset.sum_attach (Finset.univ.erase j)]
                refine Finset.sum_congr rfl fun i _ =>
                  cylEval_copyCoord_eq_dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 ψ μ
              simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
              simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
              ring
            have hmut :
                (∑ j : Fin (n + 1), (cylEval (mutCoord ν₀ j ψ) μ - cylEval ψ μ)) =
                  (∑ j : Fin (n + 1), cylEval (dropMutCoord ν₀ j ψ) μ) -
                  (n + 1 : ℝ) * cylEval ψ μ := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
              simp_rw [cylEval_mutCoord_eq_dropMutCoord]
              simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
            have hsel :
                (∑ j : Fin (n + 1), (cylEval (selAddCoord σ j ψ) μ - cylEval ψ μ * pairEval σ μ)) =
                  ∑ j : Fin (n + 1),
                    (cylEval (selAddCoord σ j ψ) μ - cylEval (tensorCyl ψ (pairCyl σ)) μ) := by
              refine Finset.sum_congr rfl fun j _ => by rw [cylEval_tensorCyl, cylEval_pairCyl]
            rw [hcoal, hmut, hsel]
            ring
          have hInt_term (R : Measure C(ℝ≥0, ProbabilityMeasure E)) [IsProbabilityMeasure R]
              {d : ℕ} (χ : C(Fin d → E, ℝ)) :
              Integrable (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
                Hpast (fun j => w (u j)) * cylEval χ (w v.toNNReal)) R :=
            (integrable_const (‖Hpast‖ * ‖χ‖)).mono'
              ((Hpast.continuous.comp (continuous_pi fun j =>
                continuous_eval_const (u j))).mul
                ((continuous_cylEval χ).comp
                  (continuous_eval_const v.toNNReal))).aestronglyMeasurable
              (Eventually.of_forall fun w => by
                rw [Real.norm_eq_abs, abs_mul]
                exact mul_le_mul
                    (by rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm _ _)
                  (abs_cylEval_le (norm_nonneg χ) (fun x => by
                    rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm χ x) _)
                  (abs_nonneg _) (norm_nonneg Hpast))
          have hlaw_exp (R : Measure C(ℝ≥0, ProbabilityMeasure E)) [IsProbabilityMeasure R] :
              (∫ w, Hpast (fun j => w (u j)) * fvGenerator θ ν₀ σ ψ (w v.toNNReal) ∂ R) =
                -(((n + 1 : ℝ) * n + θ * (n + 1 : ℝ)) / 2) *
                    (∫ w, Hpast (fun j => w (u j)) * cylEval ψ (w v.toNNReal) ∂ R) +
                  ((1 / 2 : ℝ) * ∑ j : Fin (n + 1),
                      ∑ i ∈ (Finset.univ.erase j).attach,
                        (∫ w, Hpast (fun j => w (u j)) *
                          cylEval (dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 ψ)
                            (w v.toNNReal) ∂ R) +
                    (θ / 2) * ∑ j : Fin (n + 1),
                        (∫ w, Hpast (fun j => w (u j)) *
                          cylEval (dropMutCoord ν₀ j ψ) (w v.toNNReal) ∂ R) +
                    ∑ j : Fin (n + 1),
                      ((∫ w, Hpast (fun j => w (u j)) *
                          cylEval (selAddCoord σ j ψ) (w v.toNNReal) ∂ R) -
                        (∫ w, Hpast (fun j => w (u j)) *
                          cylEval (tensorCyl ψ (pairCyl σ)) (w v.toNNReal) ∂ R))) := by
            have hfun : (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
                Hpast (fun j => w (u j)) * fvGenerator θ ν₀ σ ψ (w v.toNNReal)) =
                fun w =>
                  (Hpast (fun j => w (u j)) *
                    (-(((n + 1 : ℝ) * n + θ * (n + 1 : ℝ)) / 2) * cylEval ψ (w v.toNNReal))) +
                  (((Hpast (fun j => w (u j)) *
                      ((1 / 2 : ℝ) * ∑ j : Fin (n + 1), ∑ i ∈ (Finset.univ.erase j).attach,
                        cylEval (dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 ψ)
                          (w v.toNNReal))) +
                    (Hpast (fun j => w (u j)) *
                      ((θ / 2) * ∑ j : Fin (n + 1),
                        cylEval (dropMutCoord ν₀ j ψ) (w v.toNNReal)))) +
                   (∑ j : Fin (n + 1),
                     (Hpast (fun j => w (u j)) * cylEval (selAddCoord σ j ψ) (w v.toNNReal) -
                       Hpast (fun j => w (u j)) *
                         cylEval (tensorCyl ψ (pairCyl σ)) (w v.toNNReal)))) := by
              funext w
              rw [hgen_expand (w v.toNNReal)]
              have hs : Hpast (fun j => w (u j)) *
                  ∑ j : Fin (n + 1),
                    (cylEval (selAddCoord σ j ψ) (w v.toNNReal) -
                      cylEval (tensorCyl ψ (pairCyl σ)) (w v.toNNReal)) =
                  ∑ j : Fin (n + 1),
                    (Hpast (fun j => w (u j)) * cylEval (selAddCoord σ j ψ) (w v.toNNReal) -
                      Hpast (fun j => w (u j)) *
                        cylEval (tensorCyl ψ (pairCyl σ)) (w v.toNNReal)) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => mul_sub _ _ _
              rw [mul_add (Hpast fun j => w (u j)), mul_add (Hpast fun j => w (u j)),
                mul_add (Hpast fun j => w (u j)), hs]
            have hI1 : Integrable (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
                Hpast (fun j => w (u j)) *
                  (-(((n + 1 : ℝ) * n + θ * (n + 1 : ℝ)) / 2) * cylEval ψ (w v.toNNReal))) R := by
              have : (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
                  Hpast (fun j => w (u j)) *
                    (-(((n + 1 : ℝ) * n + θ * (n + 1 : ℝ)) / 2) * cylEval ψ (w v.toNNReal))) =
                  fun w => -(((n + 1 : ℝ) * n + θ * (n + 1 : ℝ)) / 2) *
                    (Hpast (fun j => w (u j)) * cylEval ψ (w v.toNNReal)) := by funext w; ring
              rw [this]; exact (hInt_term R ψ).const_mul _
            have hI2 : Integrable (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
                Hpast (fun j => w (u j)) *
                  ((1 / 2 : ℝ) * ∑ j : Fin (n + 1), ∑ i ∈ (Finset.univ.erase j).attach,
                    cylEval (dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 ψ)
                      (w v.toNNReal))) R := by
              have : (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
                  Hpast (fun j => w (u j)) *
                    ((1 / 2 : ℝ) * ∑ j : Fin (n + 1), ∑ i ∈ (Finset.univ.erase j).attach,
                      cylEval (dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 ψ)
                        (w v.toNNReal))) =
                  fun w => (1 / 2 : ℝ) * ∑ j : Fin (n + 1), ∑ i ∈ (Finset.univ.erase j).attach,
                    (Hpast (fun j => w (u j)) *
                      cylEval (dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 ψ)
                        (w v.toNNReal)) := by
                funext w; simp_rw [Finset.mul_sum]; ring
              rw [this]
              exact (integrable_finsetSum _ fun j _ =>
                integrable_finsetSum _ fun i _ => hInt_term R _).const_mul _
            have hI3 : Integrable (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
                Hpast (fun j => w (u j)) *
                  ((θ / 2) * ∑ j : Fin (n + 1),
                    cylEval (dropMutCoord ν₀ j ψ) (w v.toNNReal))) R := by
              have : (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
                  Hpast (fun j => w (u j)) *
                    ((θ / 2) * ∑ j : Fin (n + 1),
                      cylEval (dropMutCoord ν₀ j ψ) (w v.toNNReal))) =
                  fun w => (θ / 2) * ∑ j : Fin (n + 1),
                    (Hpast (fun j => w (u j)) *
                      cylEval (dropMutCoord ν₀ j ψ) (w v.toNNReal)) := by
                funext w; simp_rw [Finset.mul_sum]; ring
              rw [this]
              exact (integrable_finsetSum _ fun j _ => hInt_term R _).const_mul _
            have hI4j (j : Fin (n + 1)) : Integrable (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
                Hpast (fun j => w (u j)) * cylEval (selAddCoord σ j ψ) (w v.toNNReal) -
                  Hpast (fun j => w (u j)) *
                    cylEval (tensorCyl ψ (pairCyl σ)) (w v.toNNReal)) R :=
              (hInt_term R _).sub (hInt_term R _)
            have hI4 : Integrable (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
                ∑ j : Fin (n + 1),
                  (Hpast (fun j => w (u j)) * cylEval (selAddCoord σ j ψ) (w v.toNNReal) -
                    Hpast (fun j => w (u j)) *
                      cylEval (tensorCyl ψ (pairCyl σ)) (w v.toNNReal))) R :=
              integrable_finsetSum _ fun j _ => hI4j j
            have hI23 : Integrable (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
                (Hpast (fun j => w (u j)) *
                  ((1 / 2 : ℝ) * ∑ j : Fin (n + 1), ∑ i ∈ (Finset.univ.erase j).attach,
                    cylEval (dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 ψ)
                      (w v.toNNReal))) +
                (Hpast (fun j => w (u j)) *
                  ((θ / 2) * ∑ j : Fin (n + 1),
                    cylEval (dropMutCoord ν₀ j ψ) (w v.toNNReal)))) R := hI2.add hI3
            have hI234 : Integrable (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
                ((Hpast (fun j => w (u j)) *
                    ((1 / 2 : ℝ) * ∑ j : Fin (n + 1), ∑ i ∈ (Finset.univ.erase j).attach,
                      cylEval (dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 ψ)
                        (w v.toNNReal))) +
                  (Hpast (fun j => w (u j)) *
                    ((θ / 2) * ∑ j : Fin (n + 1),
                      cylEval (dropMutCoord ν₀ j ψ) (w v.toNNReal)))) +
                (∑ j : Fin (n + 1),
                  (Hpast (fun j => w (u j)) * cylEval (selAddCoord σ j ψ) (w v.toNNReal) -
                    Hpast (fun j => w (u j)) *
                      cylEval (tensorCyl ψ (pairCyl σ)) (w v.toNNReal)))) R := hI23.add hI4
            rw [hfun, integral_add hI1 hI234, integral_add hI23 hI4, integral_add hI2 hI3]
            congr 1
            · rw [← integral_const_mul]
              refine integral_congr_ae (Eventually.of_forall fun w => by ring)
            · congr 1
              · congr 1
                · have hrew2 : (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
                      Hpast (fun j => w (u j)) *
                        ((1 / 2 : ℝ) * ∑ j : Fin (n + 1), ∑ i ∈ (Finset.univ.erase j).attach,
                          cylEval (dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 ψ)
                            (w v.toNNReal))) =
                      fun w => (1 / 2 : ℝ) * ∑ j : Fin (n + 1), ∑ i ∈ (Finset.univ.erase j).attach,
                        (Hpast (fun j => w (u j)) *
                          cylEval (dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 ψ)
                            (w v.toNNReal)) := by funext w; simp_rw [Finset.mul_sum]; ring
                  rw [hrew2, integral_const_mul,
                    integral_finsetSum _ (fun j _ =>
                      integrable_finsetSum _ fun i _ => hInt_term R _)]
                  congr 1; refine Finset.sum_congr rfl fun j _ =>
                    integral_finsetSum _ (fun i _ => hInt_term R _)
                · have hrew3 : (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
                      Hpast (fun j => w (u j)) *
                        ((θ / 2) * ∑ j : Fin (n + 1),
                          cylEval (dropMutCoord ν₀ j ψ) (w v.toNNReal))) =
                      fun w => (θ / 2) * ∑ j : Fin (n + 1),
                        (Hpast (fun j => w (u j)) *
                          cylEval (dropMutCoord ν₀ j ψ) (w v.toNNReal)) := by
                    funext w; simp_rw [Finset.mul_sum]; ring
                  rw [hrew3, integral_const_mul,
                    integral_finsetSum _ (fun j _ => hInt_term R _)]
              · rw [integral_finsetSum _ (fun j _ => hI4j j)]
                refine Finset.sum_congr rfl fun j _ =>
                  integral_sub (hInt_term R _) (hInt_term R _)
          rw [hlaw_exp P, hlaw_exp Q]
          simp only [D, mul_sub, Finset.sum_sub_distrib]
          ring
        have hD_zero := fvMomentDiff_eq_zero hθ ν₀ σ (NNReal.coe_le_coe.mpr hs0_le)
          (mul_nonneg zero_le_two (norm_nonneg Hpast)) D hD_s0 hD_bd hD_cont hD_smul hD_eq0
          hD_eq_succ m (t_last : ℝ) φ ⟨NNReal.coe_le_coe.mpr hs0_le, le_rfl⟩
        simpa [D, Real.toNNReal_coe] using sub_eq_zero.mp hD_zero
      have hcomp : (fun w : C(ℝ≥0, ProbabilityMeasure E) => fun j : Fin (k + 1) => w (t j)) =
          eSnoc ∘ π := by
        funext w j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp [eSnoc, π, t_last, Fin.snoc_last]
        · simp [eSnoc, π, u, Fin.snoc_castSucc]
      calc (∫ w, H (fun j => w (t j)) ∂P)
          = ∫ p, H (eSnoc p) ∂(P.map π) := by
            rw [integral_map hπm.aemeasurable (f := fun p => H (eSnoc p))
              (H.continuous.comp heSnoc_cont).aestronglyMeasurable]
            exact integral_congr_ae (Eventually.of_forall fun w => congrArg H (congrFun hcomp w))
        _ = ∫ p, H (eSnoc p) ∂(Q.map π) := by rw [hπ_eq]
        _ = ∫ w, H (fun j => w (t j)) ∂Q := by
            rw [integral_map hπm.aemeasurable (f := fun p => H (eSnoc p))
              (H.continuous.comp heSnoc_cont).aestronglyMeasurable]
            exact integral_congr_ae
              (Eventually.of_forall fun w => congrArg H (congrFun hcomp w).symm)
  -- Step 2: deduce FDD equality for arbitrary (unsorted) finite time grids `t : Fin k → ℝ≥0`.
  refine ext_fvPathLaw_of_fdd fun k t H => ?_
  let σ_sort : Equiv.Perm (Fin k) := Tuple.sort t
  let t' : Fin k → ℝ≥0 := t ∘ σ_sort
  have ht'_mono : Monotone t' := Tuple.monotone_sort t
  let H' : C(Fin k → ProbabilityMeasure E, ℝ) :=
    ⟨fun z => H (fun j => z (σ_sort.symm j)),
      H.continuous.comp (continuous_pi fun j => continuous_apply (σ_sort.symm j))⟩
  have hrew (w : C(ℝ≥0, ProbabilityMeasure E)) :
      H (fun j => w (t j)) = H' (fun j => w (t' j)) := by
    simp only [H', ContinuousMap.coe_mk, t', Function.comp_apply, Equiv.apply_symm_apply]
  simp_rw [hrew]
  exact hfdd_mono k t' ht'_mono H'

end FVMartingaleProblem

open Rhone.MarkovChain Rhone.Diffusion Rhone.Analysis Rhone.Probability
open scoped BoundedContinuousFunction

/-! ## Compactness, finite-type discretization, and Moran empirical updates -/

section FVMoranExistence

variable {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Source: ethier_kurtz1986, ch. 3, sec. 7. -/
theorem exists_separating_unit_seq :
    ∃ g : ℕ → C(E, ℝ),
      (∀ q x, g q x ∈ Set.Icc (0 : ℝ) 1) ∧
      Function.Injective (fun μ : ProbabilityMeasure E =>
        fun q : ℕ => ∫ x, g q x ∂(μ : Measure E)) := by
  obtain ⟨seq, hseq⟩ := TopologicalSpace.exists_dense_seq C(E, ℝ)
  let g : ℕ → C(E, ℝ) := fun q =>
    ⟨fun x => (seq q x + ‖seq q‖) / (2 * (‖seq q‖ + 1)),
      ((seq q).continuous.add continuous_const).div_const _⟩
  refine ⟨g, fun q x => ?_, ?_⟩
  · have hden : 0 < 2 * (‖seq q‖ + 1) := by linarith [norm_nonneg (seq q)]
    have hbd : |seq q x| ≤ ‖seq q‖ := by
      rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm (seq q) x
    have hlo : -‖seq q‖ ≤ seq q x := neg_le_of_abs_le hbd
    have hhi : seq q x ≤ ‖seq q‖ := le_of_abs_le hbd
    refine ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩
  · intro μ ν hμν
    apply (ProbabilityMeasure.toFiniteMeasure_isEmbedding E).injective
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro f
    have hseq_eq (q : ℕ) :
        (∫ x, seq q x ∂(μ : Measure E)) = ∫ x, seq q x ∂(ν : Measure E) := by
      have hq : (∫ x, g q x ∂(μ : Measure E)) = ∫ x, g q x ∂(ν : Measure E) := congrFun hμν q
      have hden : 2 * (‖seq q‖ + 1) ≠ 0 := by linarith [norm_nonneg (seq q)]
      have hcalc (ρ : ProbabilityMeasure E) :
          (∫ x, g q x ∂(ρ : Measure E)) =
            ((∫ x, seq q x ∂(ρ : Measure E)) + ‖seq q‖) / (2 * (‖seq q‖ + 1)) := by
        have hI : Integrable (seq q) (ρ : Measure E) :=
          (seq q).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        change (∫ x, (seq q x + ‖seq q‖) / (2 * (‖seq q‖ + 1)) ∂(ρ : Measure E)) = _
        rw [integral_div, integral_add hI (integrable_const _)]
        simp
      rw [hcalc μ, hcalc ν] at hq
      have hnum := (div_left_inj' hden).mp hq
      linarith
    have hf_close : ∀ ε > 0,
        |(∫ x, f x ∂(μ : Measure E)) - ∫ x, f x ∂(ν : Measure E)| ≤ 2 * ε := by
      intro ε hε
      let fc : C(E, ℝ) := f.toContinuousMap
      have hmem : fc ∈ closure (Set.range seq) := by rw [hseq.closure_eq]; trivial
      rw [Metric.mem_closure_range_iff] at hmem
      obtain ⟨q, hq⟩ := hmem ε hε
      have hdist (x : E) : |f x - seq q x| ≤ ε := by
        have h1 : dist (fc x) (seq q x) ≤ dist fc (seq q) := ContinuousMap.dist_apply_le_dist x
        rw [Real.dist_eq] at h1
        exact h1.trans hq.le
      have hint (ρ : ProbabilityMeasure E) :
          |(∫ x, f x ∂(ρ : Measure E)) - ∫ x, seq q x ∂(ρ : Measure E)| ≤ ε := by
        have hf_i : Integrable f (ρ : Measure E) := f.integrable (μ := (ρ : Measure E))
        have hs_i : Integrable (seq q) (ρ : Measure E) :=
          (seq q).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [← integral_sub hf_i hs_i]
        calc |∫ x, (f x - seq q x) ∂(ρ : Measure E)|
            ≤ ∫ x, |f x - seq q x| ∂(ρ : Measure E) := abs_integral_le_integral_abs
          _ ≤ ∫ _, ε ∂(ρ : Measure E) :=
              integral_mono (hf_i.sub hs_i).abs (integrable_const ε) hdist
          _ = ε := by simp
      have h1 := hint μ
      have h2 := hint ν
      rw [abs_sub_comm] at h2
      calc |(∫ x, f x ∂(μ : Measure E)) - ∫ x, f x ∂(ν : Measure E)|
          = |((∫ x, f x ∂(μ : Measure E)) - ∫ x, seq q x ∂(μ : Measure E)) +
              ((∫ x, seq q x ∂(ν : Measure E)) - ∫ x, f x ∂(ν : Measure E))| := by
            rw [hseq_eq q]; ring_nf
        _ ≤ |(∫ x, f x ∂(μ : Measure E)) - ∫ x, seq q x ∂(μ : Measure E)| +
              |(∫ x, seq q x ∂(ν : Measure E)) - ∫ x, f x ∂(ν : Measure E)| := abs_add_le _ _
        _ ≤ ε + ε := add_le_add h1 h2
        _ = 2 * ε := by ring
    by_contra hne
    have hpos : 0 < |(∫ x, f x ∂(μ : Measure E)) - ∫ x, f x ∂(ν : Measure E)| :=
      abs_pos.mpr (sub_ne_zero.mpr hne)
    have := hf_close (|(∫ x, f x ∂(μ : Measure E)) - ∫ x, f x ∂(ν : Measure E)| / 4) (by linarith)
    linarith

/-- Source: ethier_kurtz1986, ch. 3, sec. 7. -/
theorem isCompact_preimage_unitModulusSet (g : ℕ → C(E, ℝ))
    (hinj : Function.Injective (fun μ : ProbabilityMeasure E =>
      fun q : ℕ => ∫ x, g q x ∂(μ : Measure E)))
    (δ : ℕ → ℕ → ℝ) (hδ : ∀ q j, 0 < δ q j) :
    IsCompact { w : C(ℝ≥0, ProbabilityMeasure E) |
      ∀ q : ℕ, (⟨fun t => ∫ x, g q x ∂(w t : Measure E),
        (continuous_integral_continuousMap (g q)).comp w.continuous⟩ : C(ℝ≥0, ℝ)) ∈
        unitModulusSet (δ q) } := by
  let Φ : ProbabilityMeasure E → (ℕ → ℝ) := fun μ q => ∫ x, g q x ∂(μ : Measure E)
  have hΦ_cont : Continuous Φ := continuous_pi fun q => continuous_integral_continuousMap (g q)
  let eΦ : ProbabilityMeasure E ≃ₜ Set.range Φ :=
    (Continuous.subtype_mk hΦ_cont (fun μ => Set.mem_range_self μ)).homeoOfEquivCompactToT2
      (f := Equiv.ofInjective Φ hinj)
  have hrange_closed : IsClosed (Set.range Φ) := (isCompact_range hΦ_cont).isClosed
  let S : Set (ℕ → C(ℝ≥0, ℝ)) := Set.univ.pi fun q => unitModulusSet (δ q)
  have hS_compact : IsCompact S :=
    isCompact_univ_pi fun q => isCompact_unitModulusSet (hδ q)
  let L : Set (ℕ → C(ℝ≥0, ℝ)) :=
    S ∩ ⋂ t : ℝ≥0, (fun u : ℕ → C(ℝ≥0, ℝ) => fun q => u q t) ⁻¹' Set.range Φ
  have hL_compact : IsCompact L :=
    hS_compact.inter_right (isClosed_iInter fun t =>
      hrange_closed.preimage (continuous_pi fun q =>
        (continuous_eval_const t).comp (continuous_apply q)))
  let Ψ : ↥L → C(ℝ≥0, ProbabilityMeasure E) := fun u =>
    ⟨fun t => eΦ.symm ⟨fun q => u.1 q t, Set.mem_iInter.mp u.2.2 t⟩,
      eΦ.symm.continuous.comp (Continuous.subtype_mk
        (continuous_pi fun q => (u.1 q).continuous) (fun t => Set.mem_iInter.mp u.2.2 t))⟩
  have hΨ_cont : Continuous Ψ := by
    refine ContinuousMap.continuous_of_continuous_uncurry Ψ ?_
    refine eΦ.symm.continuous.comp (Continuous.subtype_mk ?_
      (fun p => Set.mem_iInter.mp p.1.2.2 p.2))
    refine continuous_pi fun q => ?_
    exact continuous_eval.comp (((continuous_apply q).comp
      (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  have hrange_eq :
      Set.range Ψ = { w : C(ℝ≥0, ProbabilityMeasure E) |
        ∀ q : ℕ, (⟨fun t => ∫ x, g q x ∂(w t : Measure E),
          (continuous_integral_continuousMap (g q)).comp w.continuous⟩ : C(ℝ≥0, ℝ)) ∈
          unitModulusSet (δ q) } := by
    ext w
    constructor
    · rintro ⟨u, rfl⟩ q
      have hcoord : (⟨fun t => ∫ x, g q x ∂(Ψ u t : Measure E),
          (continuous_integral_continuousMap (g q)).comp (Ψ u).continuous⟩ :
            C(ℝ≥0, ℝ)) = u.1 q := by
        ext t
        have hΦeq : Φ (Ψ u t) = fun r => u.1 r t := by
          have := eΦ.apply_symm_apply ⟨fun r => u.1 r t, Set.mem_iInter.mp u.2.2 t⟩
          exact congrArg Subtype.val this
        exact congrFun hΦeq q
      rw [hcoord]
      exact u.2.1 q (Set.mem_univ q)
    · intro hw
      let u0 : ℕ → C(ℝ≥0, ℝ) := fun q =>
        ⟨fun t => ∫ x, g q x ∂(w t : Measure E),
          (continuous_integral_continuousMap (g q)).comp w.continuous⟩
      have hu0 : u0 ∈ L := ⟨fun q _ => hw q, Set.mem_iInter.mpr fun t => ⟨w t, rfl⟩⟩
      refine ⟨⟨u0, hu0⟩, ?_⟩
      refine ContinuousMap.ext fun t => ?_
      apply hinj
      have := eΦ.apply_symm_apply ⟨fun r => u0 r t, Set.mem_iInter.mp hu0.2 t⟩
      exact congrArg Subtype.val this
  rw [← hrange_eq]
  have : CompactSpace ↥L := isCompact_iff_compactSpace.mp hL_compact
  exact isCompact_range hΨ_cont

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem exists_measurable_metric_cover [Nonempty E] {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (_ : 0 < K) (z : Fin K → E) (cell : E → Fin K),
      Measurable cell ∧ ∀ x : E, dist x (z (cell x)) < ε := by
  classical
  have hcov : (Set.univ : Set E) ⊆ ⋃ x : E, Metric.ball x ε := fun x _ =>
    Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hε⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : E => Metric.ball x ε)
    (fun x => Metric.isOpen_ball) hcov
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty E›
    have hmem := hs (Set.mem_univ x₀)
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨y, hy, _⟩ := hmem
    exact ⟨y, hy⟩
  let K : ℕ := s.card
  have hK : 0 < K := hs_ne.card_pos
  let z : Fin K → E := fun r => (s.equivFin.symm r : E)
  have hcov_fin (x : E) : ∃ r : Fin K, x ∈ Metric.ball (z r) ε := by
    have hmem := hs (Set.mem_univ x)
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨y, hy, hxy⟩ := hmem
    refine ⟨s.equivFin ⟨y, hy⟩, ?_⟩
    simpa [z] using hxy
  let cell (x : E) : Fin K :=
    ⟨Nat.find (show ∃ n : ℕ, ∃ hn : n < K, x ∈ Metric.ball (z ⟨n, hn⟩) ε from
        let ⟨r, hr⟩ := hcov_fin x; ⟨r.1, r.2, hr⟩),
      (Nat.find_spec (show ∃ n : ℕ, ∃ hn : n < K, x ∈ Metric.ball (z ⟨n, hn⟩) ε from
        let ⟨r, hr⟩ := hcov_fin x; ⟨r.1, r.2, hr⟩)).1⟩
  have hcell_dist (x : E) : dist x (z (cell x)) < ε :=
    Metric.mem_ball.mp (Nat.find_spec
      (show ∃ n : ℕ, ∃ hn : n < K, x ∈ Metric.ball (z ⟨n, hn⟩) ε from
        let ⟨r, hr⟩ := hcov_fin x; ⟨r.1, r.2, hr⟩)).2
  have hcell_char (x : E) (r : Fin K) :
      cell x = r ↔ x ∈ Metric.ball (z r) ε ∧ ∀ j : Fin K, j < r → x ∉ Metric.ball (z j) ε := by
    constructor
    · rintro rfl
      refine ⟨Metric.mem_ball.mpr (hcell_dist x), fun j hj hjmem => ?_⟩
      exact Nat.find_min _ hj ⟨j.2, hjmem⟩
    · rintro ⟨hmem, hmin⟩
      have hle : (cell x).1 ≤ r.1 := Nat.find_min' _ ⟨r.2, hmem⟩
      have hge : r.1 ≤ (cell x).1 := by
        by_contra hlt
        push Not at hlt
        exact hmin (cell x) hlt (Metric.mem_ball.mpr (hcell_dist x))
      exact Fin.ext (le_antisymm hle hge)
  have hcell_m : Measurable cell := by
    intro t _
    rw [← Set.biUnion_of_singleton t, Set.preimage_iUnion₂]
    refine MeasurableSet.biUnion (Set.to_countable t) fun r _ => ?_
    have hpre : cell ⁻¹' {r} =
        Metric.ball (z r) ε ∩ ⋂ (j : Fin K) (_ : j < r), (Metric.ball (z j) ε)ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_compl_iff]
      exact hcell_char x r
    rw [hpre]
    exact Metric.isOpen_ball.measurableSet.inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        Metric.isOpen_ball.measurableSet.compl)
  exact ⟨K, hK, z, cell, hcell_m, hcell_dist⟩

omit [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E] in
/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem exists_roundInitialState {K N : ℕ} (hK : 0 < K) (hN : K ≤ N) (p : Fin K → ℝ)
    (hp0 : ∀ r, 0 ≤ p r) (hp1 : ∑ r, p r = 1) :
    ∃ x₀ : Fin N → Fin K,
      ∀ (f : Fin K → ℝ) (B : ℝ), (∀ r, |f r| ≤ B) →
        |(N : ℝ)⁻¹ * ∑ a : Fin N, f (x₀ a) - ∑ r : Fin K, p r * f r| ≤
          (2 * (K : ℝ) / (N : ℝ)) * B := by
  classical
  have hNpos : 0 < N := lt_of_lt_of_le hK hN
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  let r₀ : Fin K := ⟨0, hK⟩
  let c : Fin K → ℕ := fun r =>
    if r = r₀ then N - ∑ s ∈ Finset.univ.erase r₀, Nat.floor ((N : ℝ) * p s)
    else Nat.floor ((N : ℝ) * p r)
  have hsum_le : ∑ s ∈ Finset.univ.erase r₀, Nat.floor ((N : ℝ) * p s) ≤ N := by
    have hreal : ((∑ s ∈ Finset.univ.erase r₀, Nat.floor ((N : ℝ) * p s) : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      calc ∑ s ∈ Finset.univ.erase r₀, (Nat.floor ((N : ℝ) * p s) : ℝ)
          ≤ ∑ s ∈ Finset.univ.erase r₀, (N : ℝ) * p s :=
            Finset.sum_le_sum fun s _ => Nat.floor_le (mul_nonneg hNreal.le (hp0 s))
        _ ≤ ∑ s : Fin K, (N : ℝ) * p s :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset r₀ _)
              (fun s _ _ => mul_nonneg hNreal.le (hp0 s))
        _ = (N : ℝ) := by rw [← Finset.mul_sum, hp1, mul_one]
    exact_mod_cast hreal
  have hsum_c : ∑ r : Fin K, c r = N := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
    have hrest : ∑ s ∈ Finset.univ.erase r₀, c s =
        ∑ s ∈ Finset.univ.erase r₀, Nat.floor ((N : ℝ) * p s) :=
      Finset.sum_congr rfl fun s hs => by simp [c, (Finset.mem_erase.mp hs).1]
    simp only [c, ↓reduceIte, hrest]
    exact Nat.sub_add_cancel hsum_le
  have hcard : Fintype.card (Fin N) = Fintype.card (Σ r : Fin K, Fin (c r)) := by
    simp [Fintype.card_sigma, hsum_c]
  let e : Fin N ≃ Σ r : Fin K, Fin (c r) := Fintype.equivOfCardEq hcard
  let x₀ : Fin N → Fin K := fun a => (e a).1
  refine ⟨x₀, fun f B hfB => ?_⟩
  have hB0 : 0 ≤ B := (abs_nonneg (f r₀)).trans (hfB r₀)
  have hsum_x : (∑ a : Fin N, f (x₀ a)) = ∑ r : Fin K, (c r : ℝ) * f r := by
    have h1 := Fintype.sum_equiv e (fun a => f (x₀ a)) (fun q => f q.1) (fun _ => rfl)
    rw [h1, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => by simp [Finset.sum_const, nsmul_eq_mul]
  have hdiff_ne (r : Fin K) (hr : r ≠ r₀) : |(c r : ℝ) / N - p r| ≤ (N : ℝ)⁻¹ := by
    have hcr : (c r : ℝ) = (Nat.floor ((N : ℝ) * p r) : ℝ) := by simp [c, hr]
    rw [hcr]
    have h1 : (Nat.floor ((N : ℝ) * p r) : ℝ) ≤ (N : ℝ) * p r :=
      Nat.floor_le (mul_nonneg hNreal.le (hp0 r))
    have h2 : (N : ℝ) * p r - 1 < (Nat.floor ((N : ℝ) * p r) : ℝ) := by
      linarith [Nat.lt_floor_add_one ((N : ℝ) * p r)]
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, div_eq_mul_inv]
      have : ((N : ℝ) * p r - 1) * (N : ℝ)⁻¹ = p r - (N : ℝ)⁻¹ := by
        rw [sub_mul, mul_assoc, mul_comm (p r), ← mul_assoc, mul_inv_cancel₀ hNreal.ne',
          one_mul, one_mul]
      nlinarith [mul_le_mul_of_nonneg_right h2.le (inv_nonneg.mpr hNreal.le)]
    · have : (Nat.floor ((N : ℝ) * p r) : ℝ) / N ≤ p r := by
        rw [div_le_iff₀ hNreal]; linarith
      linarith [inv_nonneg.mpr hNreal.le]
  have hdiff_r0 : |(c r₀ : ℝ) / N - p r₀| ≤ ((K : ℝ) / N) := by
    have hsum_diff : (c r₀ : ℝ) / N - p r₀ =
        -(∑ s ∈ Finset.univ.erase r₀, ((c s : ℝ) / N - p s)) := by
      have htot : ∑ r : Fin K, ((c r : ℝ) / N - p r) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, hp1]
        have hc_real : (∑ r : Fin K, (c r : ℝ)) = (N : ℝ) := by exact_mod_cast hsum_c
        rw [hc_real, div_self hNreal.ne', sub_self]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)] at htot
      linarith
    rw [hsum_diff, abs_neg]
    calc |∑ s ∈ Finset.univ.erase r₀, ((c s : ℝ) / N - p s)|
        ≤ ∑ s ∈ Finset.univ.erase r₀, |(c s : ℝ) / N - p s| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ Finset.univ.erase r₀, (N : ℝ)⁻¹ :=
          Finset.sum_le_sum fun s hs => hdiff_ne s (Finset.mem_erase.mp hs).1
      _ ≤ ∑ _s : Fin K, (N : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset r₀ _)
            (fun _ _ _ => inv_nonneg.mpr hNreal.le)
      _ = (K : ℝ) / N := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have htv : ∑ r : Fin K, |(c r : ℝ) / N - p r| ≤ 2 * (K : ℝ) / N := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
    have hrest : ∑ s ∈ Finset.univ.erase r₀, |(c s : ℝ) / N - p s| ≤ (K : ℝ) / N := by
      calc ∑ s ∈ Finset.univ.erase r₀, |(c s : ℝ) / N - p s|
          ≤ ∑ _s ∈ Finset.univ.erase r₀, (N : ℝ)⁻¹ :=
            Finset.sum_le_sum fun s hs => hdiff_ne s (Finset.mem_erase.mp hs).1
        _ ≤ ∑ _s : Fin K, (N : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset r₀ _)
              (fun _ _ _ => inv_nonneg.mpr hNreal.le)
        _ = (K : ℝ) / N := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    calc |(c r₀ : ℝ) / N - p r₀| + ∑ s ∈ Finset.univ.erase r₀, |(c s : ℝ) / N - p s|
        ≤ (K : ℝ) / N + (K : ℝ) / N := add_le_add hdiff_r0 hrest
      _ = 2 * (K : ℝ) / N := by ring
  rw [hsum_x, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm (r : Fin K) : (N : ℝ)⁻¹ * ((c r : ℝ) * f r) - p r * f r =
      ((c r : ℝ) / N - p r) * f r := by rw [div_eq_mul_inv]; ring
  simp_rw [hterm]
  calc |∑ r : Fin K, ((c r : ℝ) / N - p r) * f r|
      ≤ ∑ r : Fin K, |((c r : ℝ) / N - p r) * f r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin K, |(c r : ℝ) / N - p r| * B := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hfB r) (abs_nonneg _)
    _ = (∑ r : Fin K, |(c r : ℝ) / N - p r|) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ (2 * (K : ℝ) / N) * B := mul_le_mul_of_nonneg_right htv hB0

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
noncomputable def empProb {N K : ℕ} (hN : 0 < N) (z : Fin K → E) (x : Fin N → Fin K) :
    ProbabilityMeasure E :=
  ⟨((N : ℝ≥0∞)⁻¹) • ∑ a : Fin N, Measure.dirac (z (x a)), by
    refine ⟨?_⟩
    simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N)⟩

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem integral_empProb {N K : ℕ} (hN : 0 < N) (z : Fin K → E) (x : Fin N → Fin K)
    {f : E → ℝ} (hf : Measurable f) :
    (∫ y, f y ∂(empProb hN z x : Measure E)) = (N : ℝ)⁻¹ * ∑ a : Fin N, f (z (x a)) := by
  have h1 : (empProb hN z x : Measure E) =
      ((N : ℝ≥0∞)⁻¹) • ∑ a : Fin N, Measure.dirac (z (x a)) := rfl
  rw [h1, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_finsetSum_measure (fun a _ => integrable_dirac (by simp))]
  congr 1
  refine Finset.sum_congr rfl fun a _ => integral_dirac' f (z (x a)) hf.stronglyMeasurable

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem cylEval_empProb {N K : ℕ} (hN : 0 < N) (z : Fin K → E) (x : Fin N → Fin K)
    {m : ℕ} (φ : C(Fin m → E, ℝ)) :
    cylEval φ (empProb hN z x) =
      ((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N, φ (fun j => z (x (u j))) := by
  induction m with
  | zero =>
    have hconst (y : Fin 0 → E) : φ y = φ (fun j => z (x (Fin.elim0 j))) :=
      congrArg φ (Subsingleton.elim _ _)
    simp [cylEval, hconst]
  | succ m ih =>
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) => (empProb hN z x : Measure E)) (0 : Fin (m + 1))
    have hInt : Integrable (fun p : E × (Fin m → E) => φ (Fin.cons p.1 p.2))
        ((empProb hN z x : Measure E).prod
          (Measure.pi fun _ : Fin m => (empProb hN z x : Measure E))) :=
      (integrable_const ‖φ‖).mono'
        (φ.continuous.comp (continuous_pi fun k => by
          refine Fin.cases ?_ (fun r => ?_) k
          · exact continuous_fst
          · exact (continuous_apply r).comp continuous_snd)).aestronglyMeasurable
        (Eventually.of_forall fun p => ContinuousMap.norm_coe_le_norm φ _)
    have h1 : cylEval φ (empProb hN z x) =
        ∫ y₀, cylEval (⟨fun y : Fin m → E => φ (Fin.cons y₀ y),
          φ.continuous.comp (continuous_pi fun k => by
            refine Fin.cases ?_ (fun r => ?_) k
            · exact continuous_const
            · exact continuous_apply r)⟩ : C(Fin m → E, ℝ)) (empProb hN z x)
          ∂(empProb hN z x : Measure E) := by
      have hphi : (fun y : Fin (m + 1) → E => φ y) =
          fun y => φ (Fin.cons (y 0) (Fin.tail y)) := by funext y; simp
      unfold cylEval
      rw [hphi]
      change (∫ y, (fun p : E × (Fin m → E) => φ (Fin.cons p.1 p.2))
        (MeasurableEquiv.piFinSuccAbove (fun _ => E) 0 y)
        ∂(Measure.pi fun _ : Fin (m + 1) => (empProb hN z x : Measure E))) = _
      rw [hmp.integral_comp' (g := fun p : E × (Fin m → E) => φ (Fin.cons p.1 p.2)),
        integral_prod _ hInt]
      rfl
    rw [h1]
    simp_rw [ih]
    simp only [ContinuousMap.coe_mk]
    have hm_meas : Measurable (fun y₀ : E =>
        ((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N, φ (Fin.cons y₀ (fun j => z (x (u j))))) :=
      measurable_const.mul (Finset.measurable_sum _ fun u _ =>
        φ.continuous.measurable.comp (Measurable.of_eval fun k => by
          refine Fin.cases ?_ (fun r => ?_) k
          · exact measurable_id
          · exact measurable_const))
    rw [integral_empProb hN z x hm_meas, ← Finset.mul_sum, ← mul_assoc, pow_succ', mul_inv]
    congr 1
    let eCons : (Fin N × (Fin m → Fin N)) ≃ (Fin (m + 1) → Fin N) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun u => (u 0, Fin.tail u)
        left_inv := fun ⟨a, u⟩ => by ext <;> simp
        right_inv := fun u => by
          funext k
          refine Fin.cases ?_ (fun r => ?_) k <;> simp [Fin.tail] }
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv eCons _ _ fun ⟨a, u⟩ => ?_
    congr 1; funext k
    refine Fin.cases ?_ (fun r => ?_) k <;> simp [eCons]

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
noncomputable def substCoord {m : ℕ} (j : Fin m) (y : E) (φ : C(Fin m → E, ℝ)) :
    C(Fin m → E, ℝ) :=
  ⟨fun x => φ (Function.update x j y),
    φ.continuous.comp (continuous_id.update j continuous_const)⟩

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
noncomputable def substTwo {m : ℕ} (i j : Fin m) (y₁ y₂ : E) (φ : C(Fin m → E, ℝ)) :
    C(Fin m → E, ℝ) :=
  ⟨fun x => φ (Function.update (Function.update x i y₁) j y₂),
    φ.continuous.comp ((continuous_id.update i continuous_const).update j continuous_const)⟩

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem abs_cylEval_convexCombProb_empUpdate_le {N K : ℕ} (hN : 0 < N) (z : Fin K → E)
    (x : Fin N → Fin K) (a : Fin N) (r : Fin K) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {m : ℕ} (φ : C(Fin m → E, ℝ)) :
    |cylEval φ (convexCombProb α (empProb hN z (Function.update x a r)) (empProb hN z x)) -
      cylEval φ (empProb hN z x)| ≤ (2 * (m : ℝ) / (N : ℝ)) * ‖φ‖ := by
  let μ₁ := empProb hN z (Function.update x a r)
  let μ₂ := empProb hN z x
  let μ := convexCombProb α μ₁ μ₂
  have h1d (f : E → ℝ) (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B) :
      |(∫ y, f y ∂(μ : Measure E)) - ∫ y, f y ∂(μ₂ : Measure E)| ≤ (2 / (N : ℝ)) * B := by
    have hμ_eq : (μ : Measure E) =
        ENNReal.ofReal α • (μ₁ : Measure E) + ENNReal.ofReal (1 - α) • (μ₂ : Measure E) := by
      simp [μ, convexCombProb, clampUnit_of_mem hα]
    have hf1 : Integrable f (μ₁ : Measure E) :=
      (integrable_const B).mono' hf.aestronglyMeasurable
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hB y)
    have hf2 : Integrable f (μ₂ : Measure E) :=
      (integrable_const B).mono' hf.aestronglyMeasurable
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hB y)
    have hInt : (∫ y, f y ∂(μ : Measure E)) =
        α * (∫ y, f y ∂(μ₁ : Measure E)) + (1 - α) * (∫ y, f y ∂(μ₂ : Measure E)) := by
      rw [hμ_eq, integral_add_measure (hf1.smul_measure ENNReal.ofReal_ne_top)
        (hf2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
        smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal hα.1,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hα.2)]
    rw [hInt]
    have hdiff : α * (∫ y, f y ∂(μ₁ : Measure E)) + (1 - α) * (∫ y, f y ∂(μ₂ : Measure E)) -
        ∫ y, f y ∂(μ₂ : Measure E) =
        α * ((∫ y, f y ∂(μ₁ : Measure E)) - ∫ y, f y ∂(μ₂ : Measure E)) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg hα.1]
    have h12 : |(∫ y, f y ∂(μ₁ : Measure E)) - ∫ y, f y ∂(μ₂ : Measure E)| ≤ (2 / (N : ℝ)) * B := by
      rw [integral_empProb hN z _ hf, integral_empProb hN z _ hf, ← mul_sub,
        ← Finset.sum_sub_distrib, Finset.sum_eq_single a]
      · simp only [Function.update_self, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ)))]
        have hsub : |f (z r) - f (z (x a))| ≤ 2 * B :=
          (abs_sub _ _).trans (by linarith [hB (z r), hB (z (x a))])
        calc (N : ℝ)⁻¹ * |f (z r) - f (z (x a))|
            ≤ (N : ℝ)⁻¹ * (2 * B) :=
              mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr (Nat.cast_nonneg N))
          _ = (2 / (N : ℝ)) * B := by rw [div_eq_mul_inv]; ring
      · intro b _ hba; simp [Function.update_of_ne hba]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hB0 : 0 ≤ B := (abs_nonneg (f (z r))).trans (hB (z r))
    calc α * |(∫ y, f y ∂(μ₁ : Measure E)) - ∫ y, f y ∂(μ₂ : Measure E)|
        ≤ 1 * ((2 / (N : ℝ)) * B) :=
          mul_le_mul hα.2 h12 (abs_nonneg _) zero_le_one
      _ = (2 / (N : ℝ)) * B := one_mul _
  -- Induction on `m` by telescoping one coordinate at a time.
  induction m with
  | zero =>
    have hconst (y : Fin 0 → E) : φ y = φ Fin.elim0 := congrArg φ (Subsingleton.elim _ _)
    simp [cylEval, hconst]
  | succ m ih =>
    let ψ (y₀ : E) : C(Fin m → E, ℝ) :=
      ⟨fun v => φ (Fin.cons y₀ v),
        φ.continuous.comp (continuous_pi fun k => by
          refine Fin.cases ?_ (fun i => ?_) k
          · exact continuous_const
          · exact continuous_apply i)⟩
    have hnorm_ψ (y₀ : E) : ‖ψ y₀‖ ≤ ‖φ‖ := by
      rw [ContinuousMap.norm_le _ (norm_nonneg φ)]
      intro v; exact ContinuousMap.norm_coe_le_norm φ _
    have hsplit (ρ : ProbabilityMeasure E) :
        cylEval φ ρ = ∫ y₀, cylEval (ψ y₀) ρ ∂(ρ : Measure E) := by
      have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) => (ρ : Measure E)) (0 : Fin (m + 1))
      have hInt : Integrable (fun p : E × (Fin m → E) => φ (Fin.cons p.1 p.2))
          ((ρ : Measure E).prod (Measure.pi fun _ : Fin m => (ρ : Measure E))) :=
        (integrable_const ‖φ‖).mono'
          (φ.continuous.comp (continuous_pi fun k => by
            refine Fin.cases ?_ (fun i => ?_) k
            · exact continuous_fst
            · exact (continuous_apply i).comp continuous_snd)).aestronglyMeasurable
          (Eventually.of_forall fun p => ContinuousMap.norm_coe_le_norm φ _)
      have hphi : (fun y : Fin (m + 1) → E => φ y) =
          fun y => φ (Fin.cons (y 0) (Fin.tail y)) := by funext y; simp
      unfold cylEval
      rw [hphi]
      change (∫ y, (fun p : E × (Fin m → E) => φ (Fin.cons p.1 p.2))
        (MeasurableEquiv.piFinSuccAbove (fun _ => E) 0 y)
        ∂(Measure.pi fun _ : Fin (m + 1) => (ρ : Measure E))) = _
      rw [hmp.integral_comp' (g := fun p : E × (Fin m → E) => φ (Fin.cons p.1 p.2)),
        integral_prod _ hInt]
      rfl
    rw [hsplit μ, hsplit μ₂]
    have hcont_eval (ρ : ProbabilityMeasure E) : Continuous (fun y₀ : E => cylEval (ψ y₀) ρ) := by
      refine continuous_of_dominated (bound := fun _ : Fin m → E => ‖φ‖) ?_ ?_
        (integrable_const _) ?_
      · intro y₀; exact (ψ y₀).continuous.aestronglyMeasurable
      · intro y₀; exact Eventually.of_forall fun v => ContinuousMap.norm_coe_le_norm φ _
      · exact Eventually.of_forall fun v => φ.continuous.comp (continuous_pi fun k => by
          refine Fin.cases ?_ (fun i => ?_) k
          · exact continuous_id
          · exact continuous_const)
    have hInt1 : Integrable (fun y₀ : E => cylEval (ψ y₀) μ) (μ : Measure E) :=
      (hcont_eval μ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hInt2 : Integrable (fun y₀ : E => cylEval (ψ y₀) μ₂) (μ : Measure E) :=
      (hcont_eval μ₂).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hterm1 :
        |(∫ y₀, cylEval (ψ y₀) μ ∂(μ : Measure E)) - ∫ y₀, cylEval (ψ y₀) μ₂ ∂(μ : Measure E)| ≤
          (2 * (m : ℝ) / (N : ℝ)) * ‖φ‖ := by
      rw [← integral_sub hInt1 hInt2]
      calc |∫ y₀, (cylEval (ψ y₀) μ - cylEval (ψ y₀) μ₂) ∂(μ : Measure E)|
          ≤ ∫ y₀, |cylEval (ψ y₀) μ - cylEval (ψ y₀) μ₂| ∂(μ : Measure E) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _, (2 * (m : ℝ) / (N : ℝ)) * ‖φ‖ ∂(μ : Measure E) :=
            integral_mono (hInt1.sub hInt2).abs (integrable_const _) fun y₀ =>
              (ih (ψ y₀)).trans (mul_le_mul_of_nonneg_left (hnorm_ψ y₀)
                (div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg m)) (Nat.cast_nonneg N)))
        _ = (2 * (m : ℝ) / (N : ℝ)) * ‖φ‖ := by simp
    have hterm2 :
        |(∫ y₀, cylEval (ψ y₀) μ₂ ∂(μ : Measure E)) - ∫ y₀, cylEval (ψ y₀) μ₂ ∂(μ₂ : Measure E)| ≤
          (2 / (N : ℝ)) * ‖φ‖ :=
      h1d (fun y₀ => cylEval (ψ y₀) μ₂) (hcont_eval μ₂).measurable fun y₀ =>
        (abs_cylEval_le (norm_nonneg _) (fun v => by
          rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm _ v) μ₂).trans (hnorm_ψ y₀)
    calc |(∫ y₀, cylEval (ψ y₀) μ ∂(μ : Measure E)) - ∫ y₀, cylEval (ψ y₀) μ₂ ∂(μ₂ : Measure E)|
        = |((∫ y₀, cylEval (ψ y₀) μ ∂(μ : Measure E)) - ∫ y₀, cylEval (ψ y₀) μ₂ ∂(μ : Measure E)) +
            ((∫ y₀, cylEval (ψ y₀) μ₂ ∂(μ : Measure E)) -
              ∫ y₀, cylEval (ψ y₀) μ₂ ∂(μ₂ : Measure E))| := by ring_nf
      _ ≤ |(∫ y₀, cylEval (ψ y₀) μ ∂(μ : Measure E)) - ∫ y₀, cylEval (ψ y₀) μ₂ ∂(μ : Measure E)| +
            |(∫ y₀, cylEval (ψ y₀) μ₂ ∂(μ : Measure E)) -
              ∫ y₀, cylEval (ψ y₀) μ₂ ∂(μ₂ : Measure E)| := abs_add_le _ _
      _ ≤ (2 * (m : ℝ) / (N : ℝ)) * ‖φ‖ + (2 / (N : ℝ)) * ‖φ‖ := add_le_add hterm1 hterm2
      _ = (2 * ((m + 1 : ℕ) : ℝ) / (N : ℝ)) * ‖φ‖ := by push_cast; ring

omit [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E] in
/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem card_filter_hit_ge_two {m N : ℕ} (a : Fin N) :
    ((Finset.univ.filter fun u : Fin m → Fin N =>
        2 ≤ (Finset.univ.filter fun j : Fin m => u j = a).card).card : ℝ) ≤
      (m : ℝ) ^ 2 * (N : ℝ) ^ (m - 2) := by
  classical
  cases m with
  | zero => simp
  | succ m1 =>
    cases m1 with
    | zero =>
      have hempty : (Finset.univ.filter fun u : Fin 1 → Fin N =>
          2 ≤ (Finset.univ.filter fun j : Fin 1 => u j = a).card) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_le]
        calc (Finset.univ.filter fun j : Fin 1 => u j = a).card
            ≤ (Finset.univ : Finset (Fin 1)).card := Finset.card_filter_le _ _
          _ = 1 := by simp
          _ < 2 := by omega
      rw [hempty]; simp
    | succ m2 =>
      let m := m2 + 2
      have hsub :
          (Finset.univ.filter fun u : Fin m → Fin N =>
            2 ≤ (Finset.univ.filter fun j : Fin m => u j = a).card) ⊆
          (Finset.univ : Finset (Fin m)).biUnion fun j =>
            (Finset.univ.erase j).biUnion fun i =>
              Finset.univ.filter fun u : Fin m → Fin N => u i = a ∧ u j = a := by
        intro u hu
        have h2 : 1 < (Finset.univ.filter fun j : Fin m => u j = a).card := by
          have := (Finset.mem_filter.mp hu).2; omega
        rw [Finset.one_lt_card] at h2
        obtain ⟨i, hi, j, hj, hij⟩ := h2
        rw [Finset.mem_biUnion]
        refine ⟨j, Finset.mem_univ j, ?_⟩
        rw [Finset.mem_biUnion]
        exact ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ u,
            (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩⟩
      have hpair_card (i j : Fin m) (hij : i ≠ j) :
          (Finset.univ.filter fun u : Fin m → Fin N => u i = a ∧ u j = a).card = N ^ m2 := by
        let s : Finset (Fin m) := ({i, j} : Finset (Fin m))ᶜ
        have hs_card : s.card = m2 := by
          have hpair : ({i, j} : Finset (Fin m)).card = 2 := Finset.card_pair hij
          rw [show s.card = Fintype.card (Fin m) - ({i, j} : Finset (Fin m)).card from
            Finset.card_compl _, hpair, Fintype.card_fin]
          omega
        let e : { u : Fin m → Fin N // u i = a ∧ u j = a } ≃ (↥s → Fin N) :=
          { toFun := fun u k => u.1 k.1
            invFun := fun v =>
              ⟨fun k => if hk : k ∈ s then v ⟨k, hk⟩ else a, by
                have hi : i ∉ s := by simp [s]
                have hj : j ∉ s := by simp [s]
                exact ⟨by simp [hi], by simp [hj]⟩⟩
            left_inv := fun ⟨u, hui, huj⟩ => by
              ext k
              by_cases hk : k ∈ s
              · simp [hk]
              · have hmem : k ∈ ({i, j} : Finset (Fin m)) := by
                  rwa [Finset.mem_compl, not_not] at hk
                rcases Finset.mem_insert.mp hmem with rfl | hk2
                · simp [hk, hui]
                · rw [Finset.mem_singleton.mp hk2]; simp [huj]
            right_inv := fun v => by funext k; simp [k.2] }
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe,
          Fintype.card_fin, hs_card]
      have hnat :
          (Finset.univ.filter fun u : Fin m → Fin N =>
            2 ≤ (Finset.univ.filter fun j : Fin m => u j = a).card).card ≤
            m ^ 2 * N ^ m2 := by
        calc (Finset.univ.filter fun u : Fin m → Fin N =>
                2 ≤ (Finset.univ.filter fun j : Fin m => u j = a).card).card
            ≤ ((Finset.univ : Finset (Fin m)).biUnion fun j =>
                (Finset.univ.erase j).biUnion fun i =>
                  Finset.univ.filter fun u : Fin m → Fin N => u i = a ∧ u j = a).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ j : Fin m, ((Finset.univ.erase j).biUnion fun i =>
                Finset.univ.filter fun u : Fin m → Fin N => u i = a ∧ u j = a).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ j : Fin m, ∑ i ∈ Finset.univ.erase j,
                (Finset.univ.filter fun u : Fin m → Fin N => u i = a ∧ u j = a).card :=
              Finset.sum_le_sum fun j _ => Finset.card_biUnion_le
          _ = ∑ j : Fin m, ∑ _i ∈ Finset.univ.erase j, N ^ m2 :=
              Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi =>
                hpair_card i j (Finset.mem_erase.mp hi).1
          _ ≤ ∑ _j : Fin m, ∑ _i : Fin m, N ^ m2 :=
              Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset (Finset.erase_subset j _)
          _ = m ^ 2 * N ^ m2 := by simp [Finset.sum_const, sq, mul_assoc]
      have hcast : ((Finset.univ.filter fun u : Fin m → Fin N =>
          2 ≤ (Finset.univ.filter fun j : Fin m => u j = a).card).card : ℝ) ≤
          ((m ^ 2 * N ^ m2 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      push_cast [m] at hcast
      convert hcast using 1
      have hsub2 : m2 + 1 + 1 - 2 = m2 := by omega
      rw [hsub2]
      push_cast
      ring

omit [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E] in
/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem card_filter_hit_ge_three {m N : ℕ} (a : Fin N) :
    ((Finset.univ.filter fun u : Fin m → Fin N =>
        3 ≤ (Finset.univ.filter fun j : Fin m => u j = a).card).card : ℝ) ≤
      (m : ℝ) ^ 3 * (N : ℝ) ^ (m - 3) := by
  classical
  by_cases hm3 : m < 3
  · have hempty : (Finset.univ.filter fun u : Fin m → Fin N =>
        3 ≤ (Finset.univ.filter fun j : Fin m => u j = a).card) = ∅ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_le]
      calc (Finset.univ.filter fun j : Fin m => u j = a).card
          ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
        _ = m := by simp
        _ < 3 := hm3
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (pow_nonneg (Nat.cast_nonneg m) 3) (pow_nonneg (Nat.cast_nonneg N) _)
  · push Not at hm3
    obtain ⟨m3, rfl⟩ := Nat.exists_eq_add_of_le' hm3
    let m := m3 + 3
    have hsub :
        (Finset.univ.filter fun u : Fin m → Fin N =>
          3 ≤ (Finset.univ.filter fun j : Fin m => u j = a).card) ⊆
        (Finset.univ : Finset (Fin m)).biUnion fun i =>
          (Finset.univ.erase i).biUnion fun j =>
            ((Finset.univ.erase i).erase j).biUnion fun k =>
              Finset.univ.filter fun u : Fin m → Fin N => u i = a ∧ u j = a ∧ u k = a := by
      intro u hu
      let A := Finset.univ.filter fun j : Fin m => u j = a
      have h3 : 3 ≤ A.card := (Finset.mem_filter.mp hu).2
      have hA1 : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i, hiA⟩ := hA1
      have hA2 : (A.erase i).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hiA]; omega)
      obtain ⟨j, hjA⟩ := hA2
      have hA3 : ((A.erase i).erase j).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hjA, Finset.card_erase_of_mem hiA]; omega)
      obtain ⟨k, hkA⟩ := hA3
      rw [Finset.mem_biUnion]; refine ⟨i, Finset.mem_univ i, ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨j, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hjA).1, Finset.mem_univ j⟩, ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨k, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hkA).1,
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hkA).2).1,
          Finset.mem_univ k⟩⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u,
        (Finset.mem_filter.mp hiA).2,
        (Finset.mem_filter.mp (Finset.mem_erase.mp hjA).2).2,
        (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hkA).2).2).2⟩
    have htriple_card (i j k : Fin m) (hji : j ≠ i) (hkj : k ≠ j) (hki : k ≠ i) :
        (Finset.univ.filter fun u : Fin m → Fin N =>
          u i = a ∧ u j = a ∧ u k = a).card = N ^ m3 := by
      let T : Finset (Fin m) := {i, j, k}
      have hT : T.card = 3 := by
        have h1 : i ∉ ({j, k} : Finset (Fin m)) := by simp [hji.symm, hki.symm]
        rw [show T = insert i {j, k} from rfl, Finset.card_insert_of_notMem h1,
          Finset.card_pair hkj.symm]
      let s : Finset (Fin m) := Tᶜ
      have hs_card : s.card = m3 := by simp [s, Finset.card_compl, hT, m]
      let e : { u : Fin m → Fin N // u i = a ∧ u j = a ∧ u k = a } ≃ (↥s → Fin N) :=
        { toFun := fun u r => u.1 r.1
          invFun := fun v =>
            ⟨fun r => if hr : r ∈ s then v ⟨r, hr⟩ else a, by
              have hi : i ∉ s := by simp [s, T]
              have hj : j ∉ s := by simp [s, T]
              have hk : k ∉ s := by simp [s, T]
              exact ⟨by simp [hi], by simp [hj], by simp [hk]⟩⟩
          left_inv := fun ⟨u, hui, huj, huk⟩ => by
            ext r
            by_cases hr : r ∈ s
            · simp [hr]
            · have hmem : r ∈ T := by simpa [s] using hr
              simp only [T, Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with rfl | rfl | rfl <;> simp [hr, hui, huj, huk]
          right_inv := fun v => by funext r; simp [r.2] }
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe,
        Fintype.card_fin, hs_card]
    have hnat :
        (Finset.univ.filter fun u : Fin m → Fin N =>
          3 ≤ (Finset.univ.filter fun j : Fin m => u j = a).card).card ≤ m ^ 3 * N ^ m3 := by
      calc (Finset.univ.filter fun u : Fin m → Fin N =>
              3 ≤ (Finset.univ.filter fun j : Fin m => u j = a).card).card
          ≤ ((Finset.univ : Finset (Fin m)).biUnion fun i =>
              (Finset.univ.erase i).biUnion fun j =>
                ((Finset.univ.erase i).erase j).biUnion fun k =>
                  Finset.univ.filter fun u : Fin m → Fin N =>
                    u i = a ∧ u j = a ∧ u k = a).card := Finset.card_le_card hsub
        _ ≤ ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
              (Finset.univ.filter fun u : Fin m → Fin N => u i = a ∧ u j = a ∧ u k = a).card :=
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ =>
              Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => Finset.card_biUnion_le))
        _ = ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, ∑ _k ∈ (Finset.univ.erase i).erase j, N ^ m3 :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
              Finset.sum_congr rfl fun k hk =>
                htriple_card i j k (Finset.mem_erase.mp hj).1 (Finset.mem_erase.mp hk).1
                  (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, ∑ _k : Fin m, N ^ m3 :=
            Finset.sum_le_sum fun i _ =>
              (Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset
                ((Finset.erase_subset j _).trans (Finset.erase_subset i _))).trans
              (Finset.sum_le_sum_of_subset (Finset.erase_subset i _))
        _ = m ^ 3 * N ^ m3 := by simp [Finset.sum_const, pow_succ, mul_assoc]
    have hcast : ((Finset.univ.filter fun u : Fin m → Fin N =>
        3 ≤ (Finset.univ.filter fun j : Fin m => u j = a).card).card : ℝ) ≤
        ((m ^ 3 * N ^ m3 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    simpa [m] using hcast

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem abs_cylEval_empProb_update_firstOrder {N K : ℕ} (hN : 0 < N) (z : Fin K → E)
    (x : Fin N → Fin K) (a : Fin N) (r : Fin K) {m : ℕ} (φ : C(Fin m → E, ℝ)) :
    |(cylEval φ (empProb hN z (Function.update x a r)) - cylEval φ (empProb hN z x)) -
      (N : ℝ)⁻¹ * ∑ j : Fin m, (cylEval (substCoord j (z r) φ) (empProb hN z x) -
        cylEval (substCoord j (z (x a)) φ) (empProb hN z x))| ≤
      (2 * (1 + (m : ℝ)) * (m : ℝ) ^ 2 / (N : ℝ) ^ 2) * ‖φ‖ := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [cylEval_empProb, cylEval_empProb]
  simp_rw [cylEval_empProb]
  let A (u : Fin m → Fin N) : Finset (Fin m) := Finset.univ.filter fun j => u j = a
  let T1 (j : Fin m) (u : Fin m → Fin N) : ℝ :=
    φ (Function.update (fun k => z (x (u k))) j (z r)) -
      φ (Function.update (fun k => z (x (u k))) j (z (x a)))
  have hT1_sum (j : Fin m) :
      ((N : ℝ) ^ m)⁻¹ * (∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin N => u j = a), T1 j u) =
        (N : ℝ)⁻¹ * (((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
          substCoord j (z r) φ (fun k => z (x (u k))) -
        ((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
          substCoord j (z (x a)) φ (fun k => z (x (u k)))) := by
    have hsum_full :
        (∑ u : Fin m → Fin N, T1 j u) =
          (N : ℝ) * ∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin N => u j = a), T1 j u := by
      have hindep (u : Fin m → Fin N) (b : Fin N) :
          T1 j (Function.update u j b) = T1 j u := by
        simp only [T1]
        have hupd (y : E) :
            Function.update (fun k => z (x (Function.update u j b k))) j y =
              Function.update (fun k => z (x (u k))) j y := by
          funext k
          by_cases hkj : k = j
          · subst hkj; simp
          · simp [hkj]
        rw [hupd (z r), hupd (z (x a))]
      let F : Fin N × { u : Fin m → Fin N // u j = a } ≃ (Fin m → Fin N) :=
        { toFun := fun p => Function.update p.2.1 j p.1
          invFun := fun u => (u j, ⟨Function.update u j a, by simp⟩)
          left_inv := fun ⟨b, ⟨u, hua⟩⟩ => by
            ext
            · simp
            · rename_i k
              by_cases hkj : k = j
              · subst hkj; simp [hua]
              · simp [hkj]
          right_inv := fun u => by
            funext k
            by_cases hkj : k = j
            · subst hkj; simp
            · simp [hkj] }
      rw [← Fintype.sum_equiv F _ _ (fun _ => rfl), Fintype.sum_prod_type]
      simp_rw [F, Equiv.coe_fn_mk, hindep]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.sum_subtype (Finset.univ.filter fun u : Fin m → Fin N => u j = a)
          (fun _ => by simp) (fun u => T1 j u)]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    change _ = (N : ℝ)⁻¹ * (((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N, T1 j u)
    rw [hsum_full]
    have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
    field_simp [hNne]
  have hlin_sum :
      (N : ℝ)⁻¹ * ∑ j : Fin m,
          (((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N, substCoord j (z r) φ (fun k => z (x (u k))) -
           ((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N, substCoord j (z (x a)) φ (fun k => z (x (u k)))) =
        ((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N, ∑ j ∈ A u, T1 j u := by
    rw [Finset.mul_sum]
    simp_rw [← hT1_sum, ← Finset.mul_sum]
    congr 1
    simp_rw [A, Finset.sum_filter]
    exact Finset.sum_comm
  rw [hlin_sum, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hNpos.le m))]
  -- For every `u` with `(A u).card ≤ 1`, the summand vanishes identically!
  have hvanish (u : Fin m → Fin N) (hAu : (A u).card < 2) :
      φ (fun k => z (Function.update x a r (u k))) - φ (fun k => z (x (u k))) -
        ∑ j ∈ A u, T1 j u = 0 := by
    by_cases h0 : A u = ∅
    · rw [h0, Finset.sum_empty, sub_zero, sub_eq_zero]
      congr 1; funext k
      have hne : u k ≠ a := fun hk => by
        have : k ∈ A u := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
        rw [h0] at this; exact Finset.notMem_empty k this
      simp [Function.update_of_ne hne]
    · have hcard1 : (A u).card = 1 := by
        have hpos : 0 < (A u).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
        omega
      obtain ⟨j, hjA⟩ := Finset.card_eq_one.mp hcard1
      rw [hjA, Finset.sum_singleton]
      have hj_mem : j ∈ A u := by rw [hjA]; exact Finset.mem_singleton_self j
      have huj : u j = a := (Finset.mem_filter.mp hj_mem).2
      have h1 : (fun k => z (Function.update x a r (u k))) =
          Function.update (fun k => z (x (u k))) j (z r) := by
        funext k
        by_cases hkj : k = j
        · subst hkj; simp [huj]
        · have hne : u k ≠ a := fun hk => by
            have : k ∈ A u := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
            rw [hjA, Finset.mem_singleton] at this; exact hkj this
          simp [hkj, hne]
      have h2 : (fun k => z (x (u k))) = Function.update (fun k => z (x (u k))) j (z (x a)) := by
        funext k
        by_cases hkj : k = j
        · subst hkj; simp [huj]
        · simp [hkj]
      simp only [T1, h1, ← h2, sub_self]
  let Bad := Finset.univ.filter fun u : Fin m → Fin N => 2 ≤ (A u).card
  have hrestrict :
      (∑ u : Fin m → Fin N,
          (φ (fun k => z (Function.update x a r (u k))) - φ (fun k => z (x (u k))) -
            ∑ j ∈ A u, T1 j u)) =
        ∑ u ∈ Bad,
          (φ (fun k => z (Function.update x a r (u k))) - φ (fun k => z (x (u k))) -
            ∑ j ∈ A u, T1 j u) := by
    rw [← Finset.sum_subset (Finset.subset_univ Bad)]
    intro u _ hu
    exact hvanish u (by simpa [Bad] using hu)
  rw [hrestrict]
  have hterm_bd (u : Fin m → Fin N) :
      |φ (fun k => z (Function.update x a r (u k))) - φ (fun k => z (x (u k))) -
        ∑ j ∈ A u, T1 j u| ≤ 2 * (1 + (m : ℝ)) * ‖φ‖ := by
    have hφu (w : Fin m → E) : |φ w| ≤ ‖φ‖ := by
      rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm φ w
    have hT1_bd (j : Fin m) : |T1 j u| ≤ 2 * ‖φ‖ :=
      (abs_sub _ _).trans (by rw [two_mul]; exact add_le_add (hφu _) (hφu _))
    have hsum_bd : |∑ j ∈ A u, T1 j u| ≤ 2 * (m : ℝ) * ‖φ‖ := by
      calc |∑ j ∈ A u, T1 j u|
          ≤ ∑ j ∈ A u, |T1 j u| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ A u, (2 * ‖φ‖) := Finset.sum_le_sum fun j _ => hT1_bd j
        _ ≤ ∑ _j : Fin m, (2 * ‖φ‖) := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) (fun _ _ _ => mul_nonneg zero_le_two (norm_nonneg φ))
        _ = 2 * (m : ℝ) * ‖φ‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    calc |φ (fun k => z (Function.update x a r (u k))) - φ (fun k => z (x (u k))) -
            ∑ j ∈ A u, T1 j u|
        ≤ |φ (fun k => z (Function.update x a r (u k))) - φ (fun k => z (x (u k)))| +
            |∑ j ∈ A u, T1 j u| := abs_sub _ _
      _ ≤ 2 * ‖φ‖ + 2 * (m : ℝ) * ‖φ‖ :=
          add_le_add ((abs_sub _ _).trans (by rw [two_mul]; exact add_le_add (hφu _) (hφu _)))
            hsum_bd
      _ = 2 * (1 + (m : ℝ)) * ‖φ‖ := by ring
  by_cases hm2 : 2 ≤ m
  · calc ((N : ℝ) ^ m)⁻¹ * |∑ u ∈ Bad,
            (φ (fun k => z (Function.update x a r (u k))) - φ (fun k => z (x (u k))) -
              ∑ j ∈ A u, T1 j u)|
        ≤ ((N : ℝ) ^ m)⁻¹ * ∑ u ∈ Bad,
            |φ (fun k => z (Function.update x a r (u k))) - φ (fun k => z (x (u k))) -
              ∑ j ∈ A u, T1 j u| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (inv_nonneg.mpr (pow_nonneg hNpos.le m))
      _ ≤ ((N : ℝ) ^ m)⁻¹ * ∑ _u ∈ Bad, (2 * (1 + (m : ℝ)) * ‖φ‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hterm_bd u)
            (inv_nonneg.mpr (pow_nonneg hNpos.le m))
      _ = ((N : ℝ) ^ m)⁻¹ * ((Bad.card : ℝ) * (2 * (1 + (m : ℝ)) * ‖φ‖)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ) ^ m)⁻¹ * (((m : ℝ) ^ 2 * (N : ℝ) ^ (m - 2)) * (2 * (1 + (m : ℝ)) * ‖φ‖)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (card_filter_hit_ge_two a)
            (mul_nonneg (mul_nonneg zero_le_two (by positivity)) (norm_nonneg φ)))
            (inv_nonneg.mpr (pow_nonneg hNpos.le m))
      _ = (2 * (1 + (m : ℝ)) * (m : ℝ) ^ 2 / (N : ℝ) ^ 2) * ‖φ‖ := by
          have hpow : (N : ℝ) ^ m = (N : ℝ) ^ (m - 2) * (N : ℝ) ^ 2 := by
            rw [← pow_add, Nat.sub_add_cancel hm2]
          rw [hpow, mul_inv]
          have hne : (N : ℝ) ^ (m - 2) ≠ 0 := pow_ne_zero _ hNpos.ne'
          field_simp [hne, hNpos.ne']
  · have hBad_empty : Bad = ∅ := by
      ext u
      simp only [Bad, A, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_le]
      calc (Finset.univ.filter fun j : Fin m => u j = a).card
          ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
        _ = m := by simp
        _ < 2 := by omega
    rw [hBad_empty, Finset.sum_empty, abs_zero, mul_zero]
    positivity

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem abs_cylEval_empProb_update_secondOrder {N K : ℕ} (hN : 0 < N) (z : Fin K → E)
    (x : Fin N → Fin K) (a : Fin N) (r : Fin K) {m : ℕ} (φ : C(Fin m → E, ℝ)) :
    |(cylEval φ (empProb hN z (Function.update x a r)) - cylEval φ (empProb hN z x)) -
      ((N : ℝ)⁻¹ * ∑ j : Fin m, (cylEval (substCoord j (z r) φ) (empProb hN z x) -
          cylEval (substCoord j (z (x a)) φ) (empProb hN z x)) +
        (1 / 2 : ℝ) * ((N : ℝ) ^ 2)⁻¹ * ∑ j : Fin m, ∑ i ∈ Finset.univ.erase j,
          (cylEval (substTwo i j (z r) (z r) φ) (empProb hN z x) -
           cylEval (substTwo i j (z r) (z (x a)) φ) (empProb hN z x) -
           cylEval (substTwo i j (z (x a)) (z r) φ) (empProb hN z x) +
           cylEval (substTwo i j (z (x a)) (z (x a)) φ) (empProb hN z x)))| ≤
      ((2 + 2 * (m : ℝ) + 2 * (m : ℝ) ^ 2) * (m : ℝ) ^ 3 / (N : ℝ) ^ 3) * ‖φ‖ := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [cylEval_empProb, cylEval_empProb]
  simp_rw [cylEval_empProb]
  let A (u : Fin m → Fin N) : Finset (Fin m) := Finset.univ.filter fun j => u j = a
  let T1 (j : Fin m) (u : Fin m → Fin N) : ℝ :=
    φ (Function.update (fun k => z (x (u k))) j (z r)) -
      φ (Function.update (fun k => z (x (u k))) j (z (x a)))
  let T2 (i j : Fin m) (u : Fin m → Fin N) : ℝ :=
    φ (Function.update (Function.update (fun k => z (x (u k))) i (z r)) j (z r)) -
      φ (Function.update (Function.update (fun k => z (x (u k))) i (z r)) j (z (x a))) -
      φ (Function.update (Function.update (fun k => z (x (u k))) i (z (x a))) j (z r)) +
      φ (Function.update (Function.update (fun k => z (x (u k))) i (z (x a))) j (z (x a)))
  have hT1_sum (j : Fin m) :
      ((N : ℝ) ^ m)⁻¹ * (∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin N => u j = a), T1 j u) =
        (N : ℝ)⁻¹ * (((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
          substCoord j (z r) φ (fun k => z (x (u k))) -
        ((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
          substCoord j (z (x a)) φ (fun k => z (x (u k)))) := by
    have hsum_full :
        (∑ u : Fin m → Fin N, T1 j u) =
          (N : ℝ) * ∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin N => u j = a), T1 j u := by
      have hindep (u : Fin m → Fin N) (b : Fin N) : T1 j (Function.update u j b) = T1 j u := by
        simp only [T1]
        have hupd (y : E) :
            Function.update (fun k => z (x (Function.update u j b k))) j y =
              Function.update (fun k => z (x (u k))) j y := by
          funext k
          by_cases hkj : k = j
          · subst hkj; simp
          · simp [hkj]
        rw [hupd (z r), hupd (z (x a))]
      let F : Fin N × { u : Fin m → Fin N // u j = a } ≃ (Fin m → Fin N) :=
        { toFun := fun p => Function.update p.2.1 j p.1
          invFun := fun u => (u j, ⟨Function.update u j a, by simp⟩)
          left_inv := fun ⟨b, ⟨u, hua⟩⟩ => by
            ext
            · simp
            · rename_i k
              by_cases hkj : k = j
              · subst hkj; simp [hua]
              · simp [hkj]
          right_inv := fun u => by
            funext k
            by_cases hkj : k = j
            · subst hkj; simp
            · simp [hkj] }
      rw [← Fintype.sum_equiv F _ _ (fun _ => rfl), Fintype.sum_prod_type]
      simp_rw [F, Equiv.coe_fn_mk, hindep]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.sum_subtype (Finset.univ.filter fun u : Fin m → Fin N => u j = a)
          (fun _ => by simp) (fun u => T1 j u)]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    change _ = (N : ℝ)⁻¹ * (((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N, T1 j u)
    rw [hsum_full]
    field_simp [hNpos.ne']
  have hT2_sum (j : Fin m) (i : Fin m) (hij : i ≠ j) :
      ((N : ℝ) ^ m)⁻¹ *
          (∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin N => u i = a ∧ u j = a), T2 i j u) =
        ((N : ℝ) ^ 2)⁻¹ *
          (((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
              substTwo i j (z r) (z r) φ (fun k => z (x (u k))) -
           ((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
              substTwo i j (z r) (z (x a)) φ (fun k => z (x (u k))) -
           ((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
              substTwo i j (z (x a)) (z r) φ (fun k => z (x (u k))) +
           ((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
              substTwo i j (z (x a)) (z (x a)) φ (fun k => z (x (u k)))) := by
    have hsum_full :
        (∑ u : Fin m → Fin N, T2 i j u) =
          (N : ℝ) ^ 2 *
            ∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin N => u i = a ∧ u j = a), T2 i j u := by
      have hindep (u : Fin m → Fin N) (b c : Fin N) :
          T2 i j (Function.update (Function.update u i b) j c) = T2 i j u := by
        simp only [T2]
        have hupd (y₁ y₂ : E) :
            Function.update (Function.update
              (fun k => z (x (Function.update (Function.update u i b) j c k))) i y₁) j y₂ =
              Function.update (Function.update (fun k => z (x (u k))) i y₁) j y₂ := by
          funext k
          by_cases hkj : k = j
          · subst hkj; simp
          · by_cases hki : k = i
            · subst hki; simp [hkj]
            · simp [hkj, hki]
        rw [hupd (z r) (z r), hupd (z r) (z (x a)), hupd (z (x a)) (z r),
          hupd (z (x a)) (z (x a))]
      let F : (Fin N × Fin N) × { u : Fin m → Fin N // u i = a ∧ u j = a } ≃ (Fin m → Fin N) :=
        { toFun := fun p => Function.update (Function.update p.2.1 i p.1.1) j p.1.2
          invFun := fun u =>
            ((u i, u j), ⟨Function.update (Function.update u i a) j a, by simp [hij]⟩)
          left_inv := fun ⟨⟨b, c⟩, ⟨u, hui, huj⟩⟩ => by
            ext
            · simp [hij]
            · simp
            · rename_i k
              by_cases hkj : k = j
              · subst hkj; simp [huj]
              · by_cases hki : k = i
                · subst hki; simp [hkj, hui]
                · simp [hkj, hki]
          right_inv := fun u => by
            funext k
            by_cases hkj : k = j
            · subst hkj; simp
            · by_cases hki : k = i
              · subst hki; simp [hkj]
              · simp [hkj, hki] }
      rw [← Fintype.sum_equiv F _ _ (fun _ => rfl), Fintype.sum_prod_type]
      simp_rw [F, Equiv.coe_fn_mk, hindep]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul, ← sq,
        ← Finset.sum_subtype (Finset.univ.filter fun u : Fin m → Fin N => u i = a ∧ u j = a)
          (fun _ => by simp) (fun u => T2 i j u)]
    have hcomb :
        (((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
            substTwo i j (z r) (z r) φ (fun k => z (x (u k))) -
         ((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
            substTwo i j (z r) (z (x a)) φ (fun k => z (x (u k))) -
         ((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
            substTwo i j (z (x a)) (z r) φ (fun k => z (x (u k))) +
         ((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
            substTwo i j (z (x a)) (z (x a)) φ (fun k => z (x (u k)))) =
        ((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N, T2 i j u := by
      simp_rw [← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      rfl
    rw [hcomb, hsum_full]
    field_simp [hNpos.ne']
  have hlin_sum :
      (N : ℝ)⁻¹ * ∑ j : Fin m,
          (((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N, substCoord j (z r) φ (fun k => z (x (u k))) -
           ((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N, substCoord j (z (x a)) φ (fun k => z (x (u k)))) =
        ((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N, ∑ j ∈ A u, T1 j u := by
    rw [Finset.mul_sum]; simp_rw [← hT1_sum, ← Finset.mul_sum]
    congr 1; simp_rw [A, Finset.sum_filter]; exact Finset.sum_comm
  have hquad_sum :
      (1 / 2 : ℝ) * ((N : ℝ) ^ 2)⁻¹ * ∑ j : Fin m, ∑ i ∈ Finset.univ.erase j,
          (((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
              substTwo i j (z r) (z r) φ (fun k => z (x (u k))) -
           ((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
              substTwo i j (z r) (z (x a)) φ (fun k => z (x (u k))) -
           ((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
              substTwo i j (z (x a)) (z r) φ (fun k => z (x (u k))) +
           ((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
              substTwo i j (z (x a)) (z (x a)) φ (fun k => z (x (u k)))) =
        ((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
          (1 / 2 : ℝ) * ∑ j ∈ A u, ∑ i ∈ (A u).erase j, T2 i j u := by
    rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
    have hinner (j : Fin m) :
        ((N : ℝ) ^ 2)⁻¹ * ∑ i ∈ Finset.univ.erase j,
          (((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
              substTwo i j (z r) (z r) φ (fun k => z (x (u k))) -
           ((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
              substTwo i j (z r) (z (x a)) φ (fun k => z (x (u k))) -
           ((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
              substTwo i j (z (x a)) (z r) φ (fun k => z (x (u k))) +
           ((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
              substTwo i j (z (x a)) (z (x a)) φ (fun k => z (x (u k)))) =
        ((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
          if u j = a then ∑ i ∈ (A u).erase j, T2 i j u else 0 := by
      rw [Finset.mul_sum]
      have hterm (i : Fin m) (hi : i ∈ Finset.univ.erase j) :
          ((N : ℝ) ^ 2)⁻¹ *
            (((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
                substTwo i j (z r) (z r) φ (fun k => z (x (u k))) -
             ((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
                substTwo i j (z r) (z (x a)) φ (fun k => z (x (u k))) -
             ((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
                substTwo i j (z (x a)) (z r) φ (fun k => z (x (u k))) +
             ((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
                substTwo i j (z (x a)) (z (x a)) φ (fun k => z (x (u k)))) =
          ((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N, if u i = a ∧ u j = a then T2 i j u else 0 := by
        rw [← hT2_sum j i (Finset.mem_erase.mp hi).1, Finset.sum_filter]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun u _ => ?_
      by_cases huj : u j = a
      · simp only [huj, and_true, ↓reduceIte, A]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext i; simp [Finset.mem_erase, Finset.mem_filter]
      · simp [huj]
    simp_rw [hinner, ← Finset.mul_sum, ← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc]
    congr 1
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => by simp [A, Finset.sum_filter]
  rw [hlin_sum, hquad_sum, ← mul_add, ← mul_sub, ← mul_sub, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hNpos.le m))]
  -- For every `u` with `(A u).card ≤ 2`, the summand vanishes identically!
  have hvanish (u : Fin m → Fin N) (hAu : (A u).card < 3) :
      φ (fun k => z (Function.update x a r (u k))) - φ (fun k => z (x (u k))) -
        (∑ j ∈ A u, T1 j u + (1 / 2 : ℝ) * ∑ j ∈ A u, ∑ i ∈ (A u).erase j, T2 i j u) = 0 := by
    by_cases h0 : A u = ∅
    · rw [h0, Finset.sum_empty, Finset.sum_empty, mul_zero, add_zero, sub_zero, sub_eq_zero]
      congr 1; funext k
      have hne : u k ≠ a := fun hk => by
        have : k ∈ A u := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
        rw [h0] at this; exact Finset.notMem_empty k this
      simp [Function.update_of_ne hne]
    · by_cases h1 : (A u).card = 1
      · obtain ⟨j, hjA⟩ := Finset.card_eq_one.mp h1
        rw [hjA, Finset.sum_singleton, Finset.sum_singleton, Finset.erase_singleton,
          Finset.sum_empty, mul_zero, add_zero]
        have hj_mem : j ∈ A u := by rw [hjA]; exact Finset.mem_singleton_self j
        have huj : u j = a := (Finset.mem_filter.mp hj_mem).2
        have heq1 : (fun k => z (Function.update x a r (u k))) =
            Function.update (fun k => z (x (u k))) j (z r) := by
          funext k
          by_cases hkj : k = j
          · subst hkj; simp [huj]
          · have hne : u k ≠ a := fun hk => by
              have : k ∈ A u := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
              rw [hjA, Finset.mem_singleton] at this; exact hkj this
            simp [hkj, hne]
        have heq2 : (fun k => z (x (u k))) =
            Function.update (fun k => z (x (u k))) j (z (x a)) := by
          funext k
          by_cases hkj : k = j
          · subst hkj; simp [huj]
          · simp [hkj]
        simp only [T1, heq1, ← heq2, sub_self]
      · have h2 : (A u).card = 2 := by
          have hpos : 0 < (A u).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
          omega
        obtain ⟨i, j, hij, hAij⟩ := Finset.card_eq_two.mp h2
        have hi_mem : i ∈ A u := by rw [hAij]; exact Finset.mem_insert_self i {j}
        have hj_mem : j ∈ A u := by
          rw [hAij]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
        have hui : u i = a := (Finset.mem_filter.mp hi_mem).2
        have huj : u j = a := (Finset.mem_filter.mp hj_mem).2
        have hupd_comm (y₁ y₂ : E) :
            Function.update (Function.update (fun k => z (x (u k))) i y₁) j y₂ =
              Function.update (Function.update (fun k => z (x (u k))) j y₂) i y₁ :=
          Function.update_comm hij y₁ y₂ (fun k => z (x (u k)))
        have heq_rr : (fun k => z (Function.update x a r (u k))) =
            Function.update (Function.update (fun k => z (x (u k))) i (z r)) j (z r) := by
          funext k
          by_cases hkj : k = j
          · subst hkj; simp [huj]
          · by_cases hki : k = i
            · subst hki; simp [hkj, hui]
            · have hne : u k ≠ a := fun hk => by
                have : k ∈ A u := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
                rw [hAij, Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl <;> contradiction
              simp [hkj, hki, hne]
        have heq_ra : Function.update (fun k => z (x (u k))) i (z r) =
            Function.update (Function.update (fun k => z (x (u k))) i (z r)) j (z (x a)) := by
          funext k
          by_cases hkj : k = j
          · subst hkj; simp [huj, hij.symm]
          · simp [hkj]
        have heq_ar : Function.update (fun k => z (x (u k))) j (z r) =
            Function.update (Function.update (fun k => z (x (u k))) i (z (x a))) j (z r) := by
          funext k
          by_cases hkj : k = j
          · subst hkj; simp
          · by_cases hki : k = i
            · subst hki; simp [hkj, hui]
            · simp [hkj, hki]
        have hT2_symm : T2 j i u = T2 i j u := by
          simp only [T2]
          rw [hupd_comm (z r) (z r), hupd_comm (z r) (z (x a)), hupd_comm (z (x a)) (z r),
            hupd_comm (z (x a)) (z (x a))]
          ring
        have hsum1 : ∑ k ∈ A u, T1 k u = T1 i u + T1 j u := by
          rw [hAij, Finset.sum_pair hij]
        have hsum2 : ∑ k ∈ A u, ∑ l ∈ (A u).erase k, T2 l k u = T2 j i u + T2 i j u := by
          rw [hAij, Finset.sum_pair hij]
          have he1 : ({i, j} : Finset (Fin m)).erase i = {j} := by
            ext k; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨hne, hk⟩ => hk.resolve_left hne, fun hk => ⟨hk ▸ hij.symm, Or.inr hk⟩⟩
          have he2 : ({i, j} : Finset (Fin m)).erase j = {i} := by
            ext k; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨hne, hk⟩ => hk.resolve_right hne, fun hk => ⟨hk ▸ hij, Or.inl hk⟩⟩
          rw [he1, he2, Finset.sum_singleton, Finset.sum_singleton]
        rw [hsum1, hsum2, hT2_symm]
        simp only [T1, T2]
        rw [heq_rr, ← heq_ra, ← heq_ar]
        have h_i : Function.update (fun k => z (x (u k))) i (z (x a)) = fun k => z (x (u k)) := by
          funext k; by_cases hki : k = i
          · subst hki; simp [hui]
          · simp [hki]
        have h_j : Function.update (fun k => z (x (u k))) j (z (x a)) = fun k => z (x (u k)) := by
          funext k; by_cases hkj : k = j
          · subst hkj; simp [huj]
          · simp [hkj]
        rw [h_i, h_j]
        ring
  let Bad := Finset.univ.filter fun u : Fin m → Fin N => 3 ≤ (A u).card
  have hrestrict :
      (∑ u : Fin m → Fin N,
          (φ (fun k => z (Function.update x a r (u k))) - φ (fun k => z (x (u k))) -
            (∑ j ∈ A u, T1 j u + (1 / 2 : ℝ) * ∑ j ∈ A u, ∑ i ∈ (A u).erase j, T2 i j u))) =
        ∑ u ∈ Bad,
          (φ (fun k => z (Function.update x a r (u k))) - φ (fun k => z (x (u k))) -
            (∑ j ∈ A u, T1 j u + (1 / 2 : ℝ) * ∑ j ∈ A u, ∑ i ∈ (A u).erase j, T2 i j u)) := by
    rw [← Finset.sum_subset (Finset.subset_univ Bad)]
    intro u _ hu
    exact hvanish u (by simpa [Bad] using hu)
  rw [hrestrict]
  have hterm_bd (u : Fin m → Fin N) :
      |φ (fun k => z (Function.update x a r (u k))) - φ (fun k => z (x (u k))) -
        (∑ j ∈ A u, T1 j u + (1 / 2 : ℝ) * ∑ j ∈ A u, ∑ i ∈ (A u).erase j, T2 i j u)| ≤
        (2 + 2 * (m : ℝ) + 2 * (m : ℝ) ^ 2) * ‖φ‖ := by
    have hφu (w : Fin m → E) : |φ w| ≤ ‖φ‖ := by
      rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm φ w
    have h1 : |∑ j ∈ A u, T1 j u| ≤ 2 * (m : ℝ) * ‖φ‖ := by
      calc |∑ j ∈ A u, T1 j u|
          ≤ ∑ j ∈ A u, |T1 j u| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ A u, (2 * ‖φ‖) := Finset.sum_le_sum fun j _ =>
            (abs_sub _ _).trans (by rw [two_mul]; exact add_le_add (hφu _) (hφu _))
        _ ≤ ∑ _j : Fin m, (2 * ‖φ‖) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => mul_nonneg zero_le_two (norm_nonneg φ))
        _ = 2 * (m : ℝ) * ‖φ‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have h2 : |(1 / 2 : ℝ) * ∑ j ∈ A u, ∑ i ∈ (A u).erase j, T2 i j u| ≤
        2 * (m : ℝ) ^ 2 * ‖φ‖ := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      calc (1 / 2 : ℝ) * |∑ j ∈ A u, ∑ i ∈ (A u).erase j, T2 i j u|
          ≤ (1 / 2 : ℝ) * ∑ j ∈ A u, ∑ i ∈ (A u).erase j, |T2 i j u| := by
            gcongr
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ (1 / 2 : ℝ) * ∑ j ∈ A u, ∑ _i ∈ (A u).erase j, (4 * ‖φ‖) := by
            gcongr with j _ i _
            have hT2 : |T2 i j u| ≤ 4 * ‖φ‖ := by
              unfold T2
              calc |φ _ - φ _ - φ _ + φ _|
                  ≤ |φ _ - φ _ - φ _| + |φ _| := abs_add_le _ _
                _ ≤ |φ _ - φ _| + |φ _| + |φ _| := add_le_add (abs_sub _ _) le_rfl
                _ ≤ |φ _| + |φ _| + |φ _| + |φ _| :=
                    add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
                _ ≤ 4 * ‖φ‖ := by
                    have h4 : 4 * ‖φ‖ = ‖φ‖ + ‖φ‖ + ‖φ‖ + ‖φ‖ := by ring
                    rw [h4]
                    exact add_le_add (add_le_add (add_le_add (hφu _) (hφu _)) (hφu _)) (hφu _)
            exact hT2
        _ ≤ (1 / 2 : ℝ) * ∑ _j : Fin m, ∑ _i : Fin m, (4 * ‖φ‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _)
              (fun _ _ _ => mul_nonneg (by norm_num) (norm_nonneg φ))).trans ?_
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (norm_nonneg φ))
        _ = 2 * (m : ℝ) ^ 2 * ‖φ‖ := by simp [Finset.sum_const, nsmul_eq_mul, sq]; ring
    calc |φ (fun k => z (Function.update x a r (u k))) - φ (fun k => z (x (u k))) -
            (∑ j ∈ A u, T1 j u + (1 / 2 : ℝ) * ∑ j ∈ A u, ∑ i ∈ (A u).erase j, T2 i j u)|
        ≤ |φ (fun k => z (Function.update x a r (u k))) - φ (fun k => z (x (u k)))| +
          (|∑ j ∈ A u, T1 j u| + |(1 / 2 : ℝ) * ∑ j ∈ A u, ∑ i ∈ (A u).erase j, T2 i j u|) :=
          (abs_sub _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ 2 * ‖φ‖ + (2 * (m : ℝ) * ‖φ‖ + 2 * (m : ℝ) ^ 2 * ‖φ‖) :=
          add_le_add ((abs_sub _ _).trans (by rw [two_mul]; exact add_le_add (hφu _) (hφu _)))
            (add_le_add h1 h2)
      _ = (2 + 2 * (m : ℝ) + 2 * (m : ℝ) ^ 2) * ‖φ‖ := by ring
  by_cases hm3 : 3 ≤ m
  · calc ((N : ℝ) ^ m)⁻¹ * |∑ u ∈ Bad,
            (φ (fun k => z (Function.update x a r (u k))) - φ (fun k => z (x (u k))) -
              (∑ j ∈ A u, T1 j u + (1 / 2 : ℝ) * ∑ j ∈ A u, ∑ i ∈ (A u).erase j, T2 i j u))|
        ≤ ((N : ℝ) ^ m)⁻¹ * ∑ _u ∈ Bad, ((2 + 2 * (m : ℝ) + 2 * (m : ℝ) ^ 2) * ‖φ‖) :=
          mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => hterm_bd u))
            (inv_nonneg.mpr (pow_nonneg hNpos.le m))
      _ = ((N : ℝ) ^ m)⁻¹ * ((Bad.card : ℝ) * ((2 + 2 * (m : ℝ) + 2 * (m : ℝ) ^ 2) * ‖φ‖)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ) ^ m)⁻¹ *
            (((m : ℝ) ^ 3 * (N : ℝ) ^ (m - 3)) * ((2 + 2 * (m : ℝ) + 2 * (m : ℝ) ^ 2) * ‖φ‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (card_filter_hit_ge_three a)
            (mul_nonneg (by positivity) (norm_nonneg φ))) (inv_nonneg.mpr (pow_nonneg hNpos.le m))
      _ = ((2 + 2 * (m : ℝ) + 2 * (m : ℝ) ^ 2) * (m : ℝ) ^ 3 / (N : ℝ) ^ 3) * ‖φ‖ := by
          have hpow : (N : ℝ) ^ m = (N : ℝ) ^ (m - 3) * (N : ℝ) ^ 3 := by
            rw [← pow_add, Nat.sub_add_cancel hm3]
          rw [hpow, mul_inv]
          have hne : (N : ℝ) ^ (m - 3) ≠ 0 := pow_ne_zero _ hNpos.ne'
          field_simp [hne, hNpos.ne']
  · have hBad_empty : Bad = ∅ := by
      ext u
      simp only [Bad, A, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_le]
      calc (Finset.univ.filter fun j : Fin m => u j = a).card
          ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
        _ = m := by simp
        _ < 3 := by omega
    rw [hBad_empty, Finset.sum_empty, abs_zero, mul_zero]
    positivity

/-- Source: ethier_kurtz1986, ch. 10, sec. 4; ruggiero_walker2009_fertility, sec. 1, p. 708. -/
noncomputable def moranChain {N K : ℕ} (hN : 0 < N) (z : Fin K → E) (q : Fin K → ℝ)
    (hq0 : ∀ r, 0 ≤ q r) (hq1 : ∑ r, q r = 1) (θ : ℝ) (hθ : 0 ≤ θ)
    (σ : C(E × E, ℝ)) (hσ : ∀ p, 0 ≤ σ p)
    (hprob : (θ + 2 * (‖σ‖ + 1)) / (N : ℝ) ≤ 1) :
    FinChain (Fin N → Fin K) := by
  classical
  let M : ℝ := ‖σ‖ + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg σ) one_pos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let p_mut : ℝ := θ / (N : ℝ)
  let p_sel : ℝ := 2 * M / (N : ℝ)
  let p_coal : ℝ := 1 - (θ + 2 * M) / (N : ℝ)
  have hp_mut : 0 ≤ p_mut := div_nonneg hθ hNpos.le
  have hp_sel : 0 ≤ p_sel := div_nonneg (mul_nonneg zero_le_two hM.le) hNpos.le
  have hp_coal : 0 ≤ p_coal := sub_nonneg.mpr hprob
  have hσ_le (p : E × E) : σ p / M ≤ 1 := by
    rw [div_le_one hM]
    have : |σ p| ≤ ‖σ‖ := by rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm σ p
    linarith [le_abs_self (σ p)]
  have hσ_nn (p : E × E) : 0 ≤ σ p / M := div_nonneg (hσ p) hM.le
  let K_coal (x y : Fin N → Fin K) : ℝ :=
    ((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, if Function.update x a (x b) = y then 1 else 0
  let K_mut (x y : Fin N → Fin K) : ℝ :=
    (N : ℝ)⁻¹ * ∑ a : Fin N, ∑ r : Fin K, if Function.update x a r = y then q r else 0
  let K_sel (x y : Fin N → Fin K) : ℝ :=
    ((N : ℝ) ^ 3)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
      ((if Function.update x a (x b) = y then σ (z (x b), z (x c)) / M else 0) +
       (if x = y then 1 - σ (z (x b), z (x c)) / M else 0))
  refine ⟨fun x y => p_coal * K_coal x y + p_mut * K_mut x y + p_sel * K_sel x y, ?_, ?_⟩
  · intro x y
    have hc : 0 ≤ K_coal x y := mul_nonneg (inv_nonneg.mpr (pow_nonneg hNpos.le 2))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    have hm : 0 ≤ K_mut x y := mul_nonneg (inv_nonneg.mpr hNpos.le)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun r _ => by
        split_ifs
        · exact hq0 r
        · exact le_rfl)
    have hs : 0 ≤ K_sel x y := mul_nonneg (inv_nonneg.mpr (pow_nonneg hNpos.le 3))
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
        add_nonneg (by by_cases h : Function.update x a (x b) = y <;> simp [h, hσ_nn])
          (by by_cases h : x = y <;> simp [h, sub_nonneg.mpr (hσ_le _)]))
    exact add_nonneg (add_nonneg (mul_nonneg hp_coal hc) (mul_nonneg hp_mut hm))
      (mul_nonneg hp_sel hs)
  · intro x
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsc : ∑ y : Fin N → Fin K, K_coal x y = 1 := by
      simp only [K_coal, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have h1 : ∀ a : Fin N, ∑ y : Fin N → Fin K, ∑ b : Fin N,
          (if Function.update x a (x b) = y then (1 : ℝ) else 0) = (N : ℝ) := fun a => by
        rw [Finset.sum_comm]
        simp [Finset.sum_ite_eq]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← sq]
      exact inv_mul_cancel₀ (pow_ne_zero 2 hNpos.ne')
    have hsm : ∑ y : Fin N → Fin K, K_mut x y = 1 := by
      simp only [K_mut, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have h1 : ∀ a : Fin N, ∑ y : Fin N → Fin K, ∑ r : Fin K,
          (if Function.update x a r = y then q r else 0) = 1 := fun a => by
        rw [Finset.sum_comm]
        simp [Finset.sum_ite_eq, hq1]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ hNpos.ne'
    have hss : ∑ y : Fin N → Fin K, K_sel x y = 1 := by
      simp only [K_sel, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have h1 : ∀ a : Fin N, ∑ y : Fin N → Fin K, ∑ b : Fin N, ∑ c : Fin N,
          ((if Function.update x a (x b) = y then σ (z (x b), z (x c)) / M else 0) +
           (if x = y then 1 - σ (z (x b), z (x c)) / M else 0)) = (N : ℝ) ^ 2 := fun a => by
        rw [Finset.sum_comm]
        have h2 (b : Fin N) : ∑ y : Fin N → Fin K, ∑ c : Fin N,
            ((if Function.update x a (x b) = y then σ (z (x b), z (x c)) / M else 0) +
             (if x = y then 1 - σ (z (x b), z (x c)) / M else 0)) = (N : ℝ) := by
          rw [Finset.sum_comm]
          have h3 (c : Fin N) : ∑ y : Fin N → Fin K,
              ((if Function.update x a (x b) = y then σ (z (x b), z (x c)) / M else 0) +
               (if x = y then 1 - σ (z (x b), z (x c)) / M else 0)) = 1 := by
            rw [Finset.sum_add_distrib]
            simp [Finset.sum_ite_eq]
          simp [h3]
        simp [h2, sq]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : (N : ℝ) * (N : ℝ) ^ 2 = (N : ℝ) ^ 3 := by ring
      rw [this]
      exact inv_mul_cancel₀ (pow_ne_zero 3 hNpos.ne')
    rw [hsc, hsm, hss, mul_one, mul_one, mul_one]
    simp only [p_coal, p_mut, p_sel, add_div]
    ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- Source: ethier_kurtz1986, ch. 10, sec. 4; ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem moranChain_expect_sub {N K : ℕ} (hN : 0 < N) (z : Fin K → E) (q : Fin K → ℝ)
    (hq0 : ∀ r, 0 ≤ q r) (hq1 : ∑ r, q r = 1) (θ : ℝ) (hθ : 0 ≤ θ)
    (σ : C(E × E, ℝ)) (hσ : ∀ p, 0 ≤ σ p)
    (hprob : (θ + 2 * (‖σ‖ + 1)) / (N : ℝ) ≤ 1)
    (F : (Fin N → Fin K) → ℝ) (x : Fin N → Fin K) :
    (moranChain hN z q hq0 hq1 θ hθ σ hσ hprob).expect F x - F x =
      (1 - (θ + 2 * (‖σ‖ + 1)) / (N : ℝ)) *
        (((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, (F (Function.update x a (x b)) - F x)) +
      (θ / (N : ℝ)) *
        ((N : ℝ)⁻¹ * ∑ a : Fin N, ∑ r : Fin K, q r * (F (Function.update x a r) - F x)) +
      (2 * (‖σ‖ + 1) / (N : ℝ)) *
        (((N : ℝ) ^ 3)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
          (σ (z (x b), z (x c)) / (‖σ‖ + 1)) * (F (Function.update x a (x b)) - F x)) := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let M : ℝ := ‖σ‖ + 1
  let hC := moranChain hN z q hq0 hq1 θ hθ σ hσ hprob
  have hrow := hC.row_sum x
  have hsub : hC.expect F x - F x = ∑ y : Fin N → Fin K, hC.P x y * (F y - F x) := by
    conv_lhs =>
      rw [FinChain.expect_apply, ← one_mul (F x), ← hrow, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hsub]
  dsimp only [hC, moranChain]
  simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  congr 1
  · congr 1
    · congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => by simp [Finset.sum_ite_eq]
    · congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => by simp [Finset.sum_ite_eq]
  · congr 1
    simp_rw [← Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, sub_self, mul_zero, add_zero]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem moranChain_ae_oneStep {N K : ℕ} (hN : 0 < N) (z : Fin K → E) (q : Fin K → ℝ)
    (hq0 : ∀ r, 0 ≤ q r) (hq1 : ∑ r, q r = 1) (θ : ℝ) (hθ : 0 ≤ θ)
    (σ : C(E × E, ℝ)) (hσ : ∀ p, 0 ≤ σ p)
    (hprob : (θ + 2 * (‖σ‖ + 1)) / (N : ℝ) ≤ 1) (x₀ : Fin N → Fin K) :
    ∀ᵐ ω ∂(moranChain hN z q hq0 hq1 θ hθ σ hσ hprob).pathLaw x₀,
      ∀ l : ℕ, ∃ (a : Fin N) (r : Fin K), ω (l + 1) = Function.update (ω l) a r := by
  classical
  let C := moranChain hN z q hq0 hq1 θ hθ σ hσ hprob
  rw [ae_all_iff]
  intro l
  let G : (Fin N → Fin K) → (Fin N → Fin K) → ℝ := fun x y =>
    if ∃ (a : Fin N) (r : Fin K), y = Function.update x a r then 0 else 1
  have hG_nn (x y : Fin N → Fin K) : 0 ≤ G x y := by dsimp [G]; split_ifs <;> norm_num
  have hG_exp (x : Fin N → Fin K) : C.expect (G x) x = 0 := by
    have hGx : G x x = 0 := by
      simp only [G]
      split_ifs with h
      · rfl
      · exact absurd ⟨⟨0, hN⟩, x ⟨0, hN⟩, (Function.update_eq_self _ _).symm⟩ h
    have hGupd (a : Fin N) (r : Fin K) : G x (Function.update x a r) = 0 := by
      simp only [G]
      split_ifs with h
      · rfl
      · exact absurd ⟨a, r, rfl⟩ h
    have hsub := moranChain_expect_sub hN z q hq0 hq1 θ hθ σ hσ hprob (G x) x
    simp_rw [hGx, hGupd, sub_self, mul_zero, Finset.sum_const_zero, mul_zero, add_zero] at hsub
    simpa [C] using hsub
  have hint0 : (∫ ω, G (ω l) (ω (l + 1)) ∂C.pathLaw x₀) = 0 := by
    have h1 := C.integral_mul_eval_succ_two x₀ l G
      (h := fun _ => (1 : ℝ)) stronglyMeasurable_const (B := 1) (fun _ => by norm_num)
    simp_rw [one_mul, hG_exp, integral_zero] at h1
    exact h1
  have hIntG : Integrable (fun ω : ℕ → Fin N → Fin K => G (ω l) (ω (l + 1))) (C.pathLaw x₀) := by
    have h := C.integrable_three x₀ (fun x y _ => G x y) l (l + 1) l
    exact h
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun ω : ℕ → Fin N → Fin K => hG_nn (ω l) (ω (l + 1))) hIntG).mp hint0
  filter_upwards [hae] with ω hω
  change G (ω l) (ω (l + 1)) = 0 at hω
  dsimp only [G] at hω
  by_contra hnot
  simp [hnot] at hω

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem moranChain_drift_bounds {N K : ℕ} (hN : 0 < N) (z : Fin K → E) (q : Fin K → ℝ)
    (hq0 : ∀ r, 0 ≤ q r) (hq1 : ∑ r, q r = 1) (θ : ℝ) (hθ : 0 ≤ θ)
    (σ : C(E × E, ℝ)) (hσ : ∀ p, 0 ≤ σ p)
    (hprob : (θ + 2 * (‖σ‖ + 1)) / (N : ℝ) ≤ 1)
    (g : C(E, ℝ)) (hg : ∀ u, g u ∈ Set.Icc (0 : ℝ) 1) (x : Fin N → Fin K) :
    let C := moranChain hN z q hq0 hq1 θ hθ σ hσ hprob
    let y : (Fin N → Fin K) → ℝ := fun w => ∫ u, g u ∂(empProb hN z w : Measure E)
    let τ : ℝ := (N : ℝ) ^ 2 / 2
    |C.expect y x - y x| ≤ (θ / 2 + (‖σ‖ + 1)) / τ ∧
    C.expect (fun w => (y w - y x) ^ 2) x ≤ (1 / 2 : ℝ) / τ ∧
    C.expect (fun w => (y w - y x) ^ 4) x ≤ ((1 / 2 : ℝ) / (N : ℝ) ^ 2) / τ := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let M : ℝ := ‖σ‖ + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg σ) one_pos
  have hσ_le (p : E × E) : σ p / M ≤ 1 := by
    rw [div_le_one hM]
    have : |σ p| ≤ ‖σ‖ := by rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm σ p
    linarith [le_abs_self (σ p)]
  have hσ_nn (p : E × E) : 0 ≤ σ p / M := div_nonneg (hσ p) hM.le
  let C := moranChain hN z q hq0 hq1 θ hθ σ hσ hprob
  let y : (Fin N → Fin K) → ℝ := fun w => ∫ u, g u ∂(empProb hN z w : Measure E)
  let τ : ℝ := (N : ℝ) ^ 2 / 2
  have hy_upd (a : Fin N) (r : Fin K) :
      y (Function.update x a r) - y x = (N : ℝ)⁻¹ * (g (z r) - g (z (x a))) := by
    simp only [y, integral_empProb hN z _ g.continuous.measurable]
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Function.update_of_ne hba]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hy_abs (a : Fin N) (r : Fin K) : |y (Function.update x a r) - y x| ≤ (N : ℝ)⁻¹ := by
    rw [hy_upd, abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
    have h1 : |g (z r) - g (z (x a))| ≤ 1 := by
      have hgr := hg (z r); have hgx := hg (z (x a))
      rw [abs_le]; constructor <;> linarith [hgr.1, hgr.2, hgx.1, hgx.2]
    calc (N : ℝ)⁻¹ * |g (z r) - g (z (x a))| ≤ (N : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hNpos.le)
      _ = (N : ℝ)⁻¹ := mul_one _
  have hpow_exp (k : ℕ) (hk : 1 ≤ k) :
      C.expect (fun w => (y w - y x) ^ (2 * k)) x ≤ ((N : ℝ)⁻¹) ^ (2 * k) := by
    have h0 : (y x - y x) ^ (2 * k) = 0 := by simp [zero_pow (by omega : 2 * k ≠ 0)]
    have hsub := moranChain_expect_sub hN z q hq0 hq1 θ hθ σ hσ hprob
      (fun w => (y w - y x) ^ (2 * k)) x
    rw [h0, sub_zero] at hsub
    have hbd (a : Fin N) (r : Fin K) :
        (y (Function.update x a r) - y x) ^ (2 * k) ≤ ((N : ℝ)⁻¹) ^ (2 * k) := by
      rw [← Even.pow_abs (even_two_mul k)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hy_abs a r) (2 * k)
    have hp_coal : 0 ≤ 1 - (θ + 2 * M) / (N : ℝ) := sub_nonneg.mpr hprob
    have hc_le : ((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ b : Fin N,
        ((y (Function.update x a (x b)) - y x) ^ (2 * k) - 0) ≤ ((N : ℝ)⁻¹) ^ (2 * k) := by
      simp_rw [sub_zero]
      calc ((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ b : Fin N,
              (y (Function.update x a (x b)) - y x) ^ (2 * k)
          ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ _a : Fin N, ∑ _b : Fin N, ((N : ℝ)⁻¹) ^ (2 * k) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
              Finset.sum_le_sum fun b _ => hbd a (x b)) (inv_nonneg.mpr (pow_nonneg hNpos.le 2))
        _ = ((N : ℝ)⁻¹) ^ (2 * k) := by
            simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hNpos.ne']
    have hm_le : (N : ℝ)⁻¹ * ∑ a : Fin N, ∑ r : Fin K,
        q r * ((y (Function.update x a r) - y x) ^ (2 * k) - 0) ≤ ((N : ℝ)⁻¹) ^ (2 * k) := by
      simp_rw [sub_zero]
      calc (N : ℝ)⁻¹ * ∑ a : Fin N, ∑ r : Fin K, q r * (y (Function.update x a r) - y x) ^ (2 * k)
          ≤ (N : ℝ)⁻¹ * ∑ _a : Fin N, ∑ r : Fin K, q r * ((N : ℝ)⁻¹) ^ (2 * k) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
              Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hbd a r) (hq0 r))
              (inv_nonneg.mpr hNpos.le)
        _ = ((N : ℝ)⁻¹) ^ (2 * k) := by
            simp only [← Finset.sum_mul, hq1, one_mul, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
    have hs_le : ((N : ℝ) ^ 3)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
        (σ (z (x b), z (x c)) / M) * ((y (Function.update x a (x b)) - y x) ^ (2 * k) - 0) ≤
        ((N : ℝ)⁻¹) ^ (2 * k) := by
      simp_rw [sub_zero]
      calc ((N : ℝ) ^ 3)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
              (σ (z (x b), z (x c)) / M) * (y (Function.update x a (x b)) - y x) ^ (2 * k)
          ≤ ((N : ℝ) ^ 3)⁻¹ * ∑ _a : Fin N, ∑ _b : Fin N, ∑ _c : Fin N,
              (1 * ((N : ℝ)⁻¹) ^ (2 * k)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
              Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
                mul_le_mul (hσ_le _) (hbd a (x b))
                  (Even.pow_nonneg (even_two_mul k) _) zero_le_one)
              (inv_nonneg.mpr (pow_nonneg hNpos.le 3))
        _ = ((N : ℝ)⁻¹) ^ (2 * k) := by
            simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hNpos.ne']
    have htot := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hc_le hp_coal)
        (mul_le_mul_of_nonneg_left hm_le (div_nonneg hθ hNpos.le)))
      (mul_le_mul_of_nonneg_left hs_le (div_nonneg (mul_nonneg zero_le_two hM.le) hNpos.le))
    have hsum1 : (1 - (θ + 2 * M) / (N : ℝ)) * ((N : ℝ)⁻¹) ^ (2 * k) +
        (θ / (N : ℝ)) * ((N : ℝ)⁻¹) ^ (2 * k) +
        (2 * M / (N : ℝ)) * ((N : ℝ)⁻¹) ^ (2 * k) = ((N : ℝ)⁻¹) ^ (2 * k) := by
      rw [add_div]; ring
    rw [hsub]
    exact htot.trans_eq hsum1
  refine ⟨?_, ?_, ?_⟩
  · -- Drift bound: resampling term cancels identically!
    have hsub := moranChain_expect_sub hN z q hq0 hq1 θ hθ σ hσ hprob y x
    have hcoal0 : ∑ a : Fin N, ∑ b : Fin N, (y (Function.update x a (x b)) - y x) = 0 := by
      simp_rw [hy_upd, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have h1 : ∑ a : Fin N, ∑ b : Fin N, g (z (x b)) =
          ∑ a : Fin N, ∑ b : Fin N, g (z (x a)) := by
        rw [Finset.sum_comm]
      rw [h1, sub_self, mul_zero]
    rw [hcoal0, mul_zero, mul_zero, zero_add] at hsub
    rw [hsub]
    have hm_abs : |(N : ℝ)⁻¹ * ∑ a : Fin N, ∑ r : Fin K,
        q r * (y (Function.update x a r) - y x)| ≤ (N : ℝ)⁻¹ := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
      calc (N : ℝ)⁻¹ * |∑ a : Fin N, ∑ r : Fin K, q r * (y (Function.update x a r) - y x)|
          ≤ (N : ℝ)⁻¹ * ∑ a : Fin N, ∑ r : Fin K, |q r * (y (Function.update x a r) - y x)| :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _))
              (inv_nonneg.mpr hNpos.le)
        _ ≤ (N : ℝ)⁻¹ * ∑ _a : Fin N, ∑ r : Fin K, q r * (N : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
              Finset.sum_le_sum fun r _ => by
                rw [abs_mul, abs_of_nonneg (hq0 r)]
                exact mul_le_mul_of_nonneg_left (hy_abs a r) (hq0 r))
              (inv_nonneg.mpr hNpos.le)
        _ = (N : ℝ)⁻¹ := by
            simp only [← Finset.sum_mul, hq1, one_mul, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
    have hs_abs : |((N : ℝ) ^ 3)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
        (σ (z (x b), z (x c)) / M) * (y (Function.update x a (x b)) - y x)| ≤ (N : ℝ)⁻¹ := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hNpos.le 3))]
      calc ((N : ℝ) ^ 3)⁻¹ * |∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
              (σ (z (x b), z (x c)) / M) * (y (Function.update x a (x b)) - y x)|
          ≤ ((N : ℝ) ^ 3)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
              |(σ (z (x b), z (x c)) / M) * (y (Function.update x a (x b)) - y x)| :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _)))
              (inv_nonneg.mpr (pow_nonneg hNpos.le 3))
        _ ≤ ((N : ℝ) ^ 3)⁻¹ * ∑ _a : Fin N, ∑ _b : Fin N, ∑ _c : Fin N, (1 * (N : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
              Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => by
                rw [abs_mul, abs_of_nonneg (hσ_nn _)]
                exact mul_le_mul (hσ_le _) (hy_abs a (x b)) (abs_nonneg _) zero_le_one)
              (inv_nonneg.mpr (pow_nonneg hNpos.le 3))
        _ = (N : ℝ)⁻¹ := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hNpos.ne']
    have h1 : |(θ / (N : ℝ)) * ((N : ℝ)⁻¹ * ∑ a : Fin N, ∑ r : Fin K,
        q r * (y (Function.update x a r) - y x))| ≤ (θ / (N : ℝ)) * (N : ℝ)⁻¹ := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hθ hNpos.le)]
      exact mul_le_mul_of_nonneg_left hm_abs (div_nonneg hθ hNpos.le)
    have h2 : |(2 * M / (N : ℝ)) * (((N : ℝ) ^ 3)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
        (σ (z (x b), z (x c)) / M) * (y (Function.update x a (x b)) - y x))| ≤
        (2 * M / (N : ℝ)) * (N : ℝ)⁻¹ := by
      rw [abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg zero_le_two hM.le) hNpos.le)]
      exact mul_le_mul_of_nonneg_left hs_abs (div_nonneg (mul_nonneg zero_le_two hM.le) hNpos.le)
    calc |(θ / (N : ℝ)) * _ + (2 * M / (N : ℝ)) * _|
        ≤ (θ / (N : ℝ)) * (N : ℝ)⁻¹ + (2 * M / (N : ℝ)) * (N : ℝ)⁻¹ :=
          (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = (θ / 2 + M) / τ := by dsimp only [τ]; field_simp [hNpos.ne']
  · have h2 := hpow_exp 1 le_rfl
    have heq : ((N : ℝ)⁻¹) ^ 2 = (1 / 2 : ℝ) / τ := by
      dsimp only [τ]; field_simp [hNpos.ne']
    simpa [heq] using h2
  · have h4 := hpow_exp 2 (by omega)
    have heq : ((N : ℝ)⁻¹) ^ 4 = ((1 / 2 : ℝ) / (N : ℝ) ^ 2) / τ := by
      dsimp only [τ]; field_simp [hNpos.ne']
    simpa [heq] using h4

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem sum_cylEval_substCoord_empProb {N K : ℕ} (hN : 0 < N) (z : Fin K → E)
    (x : Fin N → Fin K) {m : ℕ} (j : Fin m) (φ : C(Fin m → E, ℝ)) :
    (N : ℝ)⁻¹ * ∑ a : Fin N, cylEval (substCoord j (z (x a)) φ) (empProb hN z x) =
      cylEval φ (empProb hN z x) := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  simp_rw [cylEval_empProb]
  rw [← Finset.mul_sum]
  let e : Fin N × (Fin m → Fin N) ≃ Fin N × (Fin m → Fin N) :=
    { toFun := fun p => (p.2 j, Function.update p.2 j p.1)
      invFun := fun p => (p.2 j, Function.update p.2 j p.1)
      left_inv := fun ⟨a, u⟩ => by ext <;> simp
      right_inv := fun ⟨a, u⟩ => by ext <;> simp }
  have hsum :
      (∑ a : Fin N, ∑ u : Fin m → Fin N,
        substCoord j (z (x a)) φ (fun k => z (x (u k)))) =
      (N : ℝ) * ∑ v : Fin m → Fin N, φ (fun k => z (x (v k))) := by
    rw [← Fintype.sum_prod_type']
    have hpt (p : Fin N × (Fin m → Fin N)) :
        substCoord j (z (x p.1)) φ (fun k => z (x (p.2 k))) =
          φ (fun k => z (x ((e p).2 k))) := by
      simp only [substCoord, ContinuousMap.coe_mk, e]
      refine congrArg φ (funext fun k => ?_)
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    simp_rw [hpt]
    rw [Fintype.sum_equiv e _ (fun q : Fin N × (Fin m → Fin N) => φ (fun k => z (x (q.2 k))))
      (fun _ => rfl), Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  field_simp [hNpos.ne']

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem sum_cylEval_substTwo_same_empProb {N K : ℕ} (hN : 0 < N) (z : Fin K → E)
    (x : Fin N → Fin K) {m : ℕ} (i j : Fin m) (φ : C(Fin m → E, ℝ)) :
    (N : ℝ)⁻¹ * ∑ a : Fin N, cylEval (substTwo i j (z (x a)) (z (x a)) φ) (empProb hN z x) =
      cylEval (copyCoord i j φ) (empProb hN z x) := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  simp_rw [cylEval_empProb]
  rw [← Finset.mul_sum]
  let e : Fin N × (Fin m → Fin N) ≃ Fin N × (Fin m → Fin N) :=
    { toFun := fun p => (p.2 i, Function.update p.2 i p.1)
      invFun := fun p => (p.2 i, Function.update p.2 i p.1)
      left_inv := fun ⟨a, u⟩ => by ext <;> simp
      right_inv := fun ⟨a, u⟩ => by ext <;> simp }
  have hsum :
      (∑ a : Fin N, ∑ u : Fin m → Fin N,
        substTwo i j (z (x a)) (z (x a)) φ (fun k => z (x (u k)))) =
      (N : ℝ) * ∑ v : Fin m → Fin N, copyCoord i j φ (fun k => z (x (v k))) := by
    rw [← Fintype.sum_prod_type']
    have hpt (p : Fin N × (Fin m → Fin N)) :
        substTwo i j (z (x p.1)) (z (x p.1)) φ (fun k => z (x (p.2 k))) =
          copyCoord i j φ (fun k => z (x ((e p).2 k))) := by
      simp only [substTwo, copyCoord, ContinuousMap.coe_mk, e]
      refine congrArg φ (funext fun k => ?_)
      by_cases hkj : k = j
      · subst hkj; simp
      · by_cases hki : k = i
        · subst hki; simp [hkj]
        · simp [hkj, hki]
    simp_rw [hpt]
    rw [Fintype.sum_equiv e _
      (fun q : Fin N × (Fin m → Fin N) => copyCoord i j φ (fun k => z (x (q.2 k))))
      (fun _ => rfl), Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  field_simp [hNpos.ne']

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem sum_cylEval_substTwo_diff_empProb {N K : ℕ} (hN : 0 < N) (z : Fin K → E)
    (x : Fin N → Fin K) {m : ℕ} (i j : Fin m) (φ : C(Fin m → E, ℝ)) :
    ((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ b : Fin N,
        cylEval (substTwo i j (z (x a)) (z (x b)) φ) (empProb hN z x) =
      cylEval φ (empProb hN z x) := by
  have hrew (a b : Fin N) :
      substTwo i j (z (x a)) (z (x b)) φ = substCoord i (z (x a)) (substCoord j (z (x b)) φ) := by
    ext u; simp [substTwo, substCoord]
  simp_rw [hrew]
  rw [Finset.sum_comm, sq, mul_inv, mul_assoc, Finset.mul_sum]
  simp_rw [sum_cylEval_substCoord_empProb hN z x i]
  exact sum_cylEval_substCoord_empProb hN z x j φ

/-- Source: ethier_kurtz1986, ch. 10, sec. 4; ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem sum_selAddCoord_empProb {N K : ℕ} (hN : 0 < N) (z : Fin K → E)
    (x : Fin N → Fin K) (σ : C(E × E, ℝ)) {m : ℕ} (j : Fin m) (φ : C(Fin m → E, ℝ)) :
    ((N : ℝ) ^ 2)⁻¹ * ∑ b : Fin N, ∑ c : Fin N,
        σ (z (x b), z (x c)) * cylEval (substCoord j (z (x b)) φ) (empProb hN z x) =
      cylEval (selAddCoord σ j φ) (empProb hN z x) := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  simp_rw [cylEval_empProb]
  let e : Fin N × (Fin m → Fin N) ≃ Fin N × (Fin m → Fin N) :=
    { toFun := fun p => (p.2 j, Function.update p.2 j p.1)
      invFun := fun p => (p.2 j, Function.update p.2 j p.1)
      left_inv := fun ⟨b, u⟩ => by ext <;> simp
      right_inv := fun ⟨b, u⟩ => by ext <;> simp }
  let eSnoc : (Fin m → Fin N) × Fin N ≃ (Fin (m + 1) → Fin N) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun v => (fun k => v k.castSucc, v (Fin.last m))
      left_inv := fun ⟨u, c⟩ => by
        ext k
        · simp [Fin.snoc_castSucc]
        · simp [Fin.snoc_last]
      right_inv := fun v => by
        funext k
        refine Fin.lastCases ?_ (fun i => ?_) k
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc] }
  have hinner (c : Fin N) :
      (∑ b : Fin N, ∑ u : Fin m → Fin N,
        σ (z (x b), z (x c)) * substCoord j (z (x b)) φ (fun k => z (x (u k)))) =
      (N : ℝ) * ∑ u : Fin m → Fin N,
        φ (fun k => z (x (u k))) * σ (z (x (u j)), z (x c)) := by
    rw [← Fintype.sum_prod_type']
    have hpt (p : Fin N × (Fin m → Fin N)) :
        σ (z (x p.1), z (x c)) * substCoord j (z (x p.1)) φ (fun k => z (x (p.2 k))) =
          φ (fun k => z (x ((e p).2 k))) * σ (z (x ((e p).2 j)), z (x c)) := by
      simp only [substCoord, ContinuousMap.coe_mk, e, Equiv.coe_fn_mk, Function.update_self]
      rw [mul_comm]
      congr 1; refine congrArg φ (funext fun k => ?_)
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    simp_rw [hpt]
    rw [Fintype.sum_equiv e _
      (fun q : Fin N × (Fin m → Fin N) =>
        φ (fun k => z (x (q.2 k))) * σ (z (x (q.2 j)), z (x c)))
      (fun _ => rfl), Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hrhs :
      (∑ v : Fin (m + 1) → Fin N, selAddCoord σ j φ (fun k => z (x (v k)))) =
      ∑ c : Fin N, ∑ u : Fin m → Fin N,
        φ (fun k => z (x (u k))) * σ (z (x (u j)), z (x c)) := by
    have hsnoc_pt (p : (Fin m → Fin N) × Fin N) :
        φ (fun k => z (x (p.1 k))) * σ (z (x (p.1 j)), z (x p.2)) =
          selAddCoord σ j φ (fun k => z (x (eSnoc p k))) := by
      simp only [selAddCoord, ContinuousMap.coe_mk, eSnoc, Equiv.coe_fn_mk, Fin.snoc_castSucc,
        Fin.snoc_last]
    rw [← Fintype.sum_equiv eSnoc
      (fun p : (Fin m → Fin N) × Fin N =>
        φ (fun k => z (x (p.1 k))) * σ (z (x (p.1 j)), z (x p.2))) _ hsnoc_pt,
      Fintype.sum_prod_type, Finset.sum_comm]
  have hlhs :
      (∑ b : Fin N, ∑ c : Fin N,
        σ (z (x b), z (x c)) * (((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
          substCoord j (z (x b)) φ (fun k => z (x (u k))))) =
      ((N : ℝ) ^ m)⁻¹ * ((N : ℝ) * ∑ c : Fin N, ∑ u : Fin m → Fin N,
        φ (fun k => z (x (u k))) * σ (z (x (u j)), z (x c))) := by
    rw [Finset.sum_comm]
    have h1 (c : Fin N) :
        (∑ b : Fin N, σ (z (x b), z (x c)) * (((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
          substCoord j (z (x b)) φ (fun k => z (x (u k))))) =
        ((N : ℝ) ^ m)⁻¹ * ∑ b : Fin N, ∑ u : Fin m → Fin N,
          σ (z (x b), z (x c)) * substCoord j (z (x b)) φ (fun k => z (x (u k))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← mul_assoc, mul_comm (σ _), mul_assoc, Finset.mul_sum]
    simp_rw [h1, hinner, ← Finset.mul_sum]
  rw [hlhs, hrhs]
  field_simp [hNpos.ne']
  rw [pow_succ']
  ring

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem pairEval_empProb {N K : ℕ} (hN : 0 < N) (z : Fin K → E)
    (x : Fin N → Fin K) (σ : C(E × E, ℝ)) :
    ((N : ℝ) ^ 2)⁻¹ * ∑ b : Fin N, ∑ c : Fin N, σ (z (x b), z (x c)) =
      pairEval σ (empProb hN z x) := by
  rw [← cylEval_pairCyl σ, cylEval_empProb]
  congr 1
  let e2 : Fin N × Fin N ≃ (Fin 2 → Fin N) :=
    { toFun := fun p k => if k = 0 then p.1 else p.2
      invFun := fun u => (u 0, u 1)
      left_inv := fun ⟨b, c⟩ => by ext <;> simp
      right_inv := fun u => by funext k; fin_cases k <;> simp }
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e2 _ _ fun ⟨b, c⟩ => by simp [pairCyl, e2]

/-- Source: ethier_kurtz1986, ch. 10, sec. 4; ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem moranChain_generator_error {N K : ℕ} (hN : 0 < N) (z : Fin K → E) (q : Fin K → ℝ)
    (hq0 : ∀ r, 0 ≤ q r) (hq1 : ∑ r, q r = 1) (θ : ℝ) (hθ : 0 ≤ θ)
    (ν₀ : ProbabilityMeasure E) (σ : C(E × E, ℝ)) (hσ : ∀ p, 0 ≤ σ p)
    (hprob : (θ + 2 * (‖σ‖ + 1)) / (N : ℝ) ≤ 1) {m : ℕ} (φ : C(Fin m → E, ℝ))
    {η : ℝ} (_hη : 0 ≤ η)
    (hmut : ∀ (u : Fin m → E) (j : Fin m),
      |(∑ r : Fin K, q r * φ (Function.update u j (z r))) -
        ∫ y, φ (Function.update u j y) ∂(ν₀ : Measure E)| ≤ η)
    (x : Fin N → Fin K) :
    let C := moranChain hN z q hq0 hq1 θ hθ σ hσ hprob
    let F : (Fin N → Fin K) → ℝ := fun w => cylEval φ (empProb hN z w)
    let τ : ℝ := (N : ℝ) ^ 2 / 2
    |τ * (C.expect F x - F x) - fvGenerator θ ν₀ σ φ (empProb hN z x)| ≤
      ((((2 + 2 * (m : ℝ) + 2 * (m : ℝ) ^ 2) * (m : ℝ) ^ 3 / 2) +
        (2 * θ + 4 * (‖σ‖ + 1)) * (1 + (m : ℝ)) * (m : ℝ) ^ 2) / (N : ℝ)) * ‖φ‖ +
      (θ / 2) * (m : ℝ) * η := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let M : ℝ := ‖σ‖ + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg σ) one_pos
  have hσ_le (p : E × E) : σ p ≤ ‖σ‖ := by
    have : |σ p| ≤ ‖σ‖ := by rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm σ p
    exact le_trans (le_abs_self _) this
  let μ : ProbabilityMeasure E := empProb hN z x
  let C := moranChain hN z q hq0 hq1 θ hθ σ hσ hprob
  let F : (Fin N → Fin K) → ℝ := fun w => cylEval φ (empProb hN z w)
  let τ : ℝ := (N : ℝ) ^ 2 / 2
  let Δ (a : Fin N) (r : Fin K) : ℝ := F (Function.update x a r) - F x
  let L1 (a : Fin N) (r : Fin K) : ℝ :=
    (N : ℝ)⁻¹ * ∑ j : Fin m, (cylEval (substCoord j (z r) φ) μ -
      cylEval (substCoord j (z (x a)) φ) μ)
  let L2 (a : Fin N) (r : Fin K) : ℝ :=
    (1 / 2 : ℝ) * ((N : ℝ) ^ 2)⁻¹ * ∑ j : Fin m, ∑ i ∈ Finset.univ.erase j,
      (cylEval (substTwo i j (z r) (z r) φ) μ -
       cylEval (substTwo i j (z r) (z (x a)) φ) μ -
       cylEval (substTwo i j (z (x a)) (z r) φ) μ +
       cylEval (substTwo i j (z (x a)) (z (x a)) φ) μ)
  have hE1 (a : Fin N) (r : Fin K) :
      |Δ a r - L1 a r| ≤ (2 * (1 + (m : ℝ)) * (m : ℝ) ^ 2 / (N : ℝ) ^ 2) * ‖φ‖ :=
    abs_cylEval_empProb_update_firstOrder hN z x a r φ
  have hE2 (a : Fin N) (r : Fin K) :
      |Δ a r - (L1 a r + L2 a r)| ≤
        ((2 + 2 * (m : ℝ) + 2 * (m : ℝ) ^ 2) * (m : ℝ) ^ 3 / (N : ℝ) ^ 3) * ‖φ‖ :=
    abs_cylEval_empProb_update_secondOrder hN z x a r φ
  have hL1_coal0 : ∑ a : Fin N, ∑ b : Fin N, L1 a (x b) = 0 := by
    simp only [L1, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have h1 : ∑ a : Fin N, ∑ b : Fin N, ∑ j : Fin m, cylEval (substCoord j (z (x b)) φ) μ =
        ∑ a : Fin N, ∑ b : Fin N, ∑ j : Fin m, cylEval (substCoord j (z (x a)) φ) μ := by
      rw [Finset.sum_comm]
    rw [h1, sub_self, mul_zero]
  have hL2_coal : (1 / 2 : ℝ) * ∑ a : Fin N, ∑ b : Fin N, L2 a (x b) = fvCoalGen φ μ := by
    unfold L2 fvCoalGen
    simp_rw [← Finset.mul_sum]
    have hswap' :
        (∑ a : Fin N, ∑ b : Fin N, ∑ j : Fin m, ∑ i ∈ Finset.univ.erase j,
          (cylEval (substTwo i j (z (x b)) (z (x b)) φ) μ -
           cylEval (substTwo i j (z (x b)) (z (x a)) φ) μ -
           cylEval (substTwo i j (z (x a)) (z (x b)) φ) μ +
           cylEval (substTwo i j (z (x a)) (z (x a)) φ) μ)) =
        ∑ j : Fin m, ∑ i ∈ Finset.univ.erase j, ∑ a : Fin N, ∑ b : Fin N,
          (cylEval (substTwo i j (z (x b)) (z (x b)) φ) μ -
           cylEval (substTwo i j (z (x b)) (z (x a)) φ) μ -
           cylEval (substTwo i j (z (x a)) (z (x b)) φ) μ +
           cylEval (substTwo i j (z (x a)) (z (x a)) φ) μ) := by
      trans ∑ a : Fin N, ∑ j : Fin m, ∑ b : Fin N, ∑ i ∈ Finset.univ.erase j,
          (cylEval (substTwo i j (z (x b)) (z (x b)) φ) μ -
           cylEval (substTwo i j (z (x b)) (z (x a)) φ) μ -
           cylEval (substTwo i j (z (x a)) (z (x b)) φ) μ +
           cylEval (substTwo i j (z (x a)) (z (x a)) φ) μ)
      · exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
      trans ∑ j : Fin m, ∑ a : Fin N, ∑ b : Fin N, ∑ i ∈ Finset.univ.erase j,
          (cylEval (substTwo i j (z (x b)) (z (x b)) φ) μ -
           cylEval (substTwo i j (z (x b)) (z (x a)) φ) μ -
           cylEval (substTwo i j (z (x a)) (z (x b)) φ) μ +
           cylEval (substTwo i j (z (x a)) (z (x a)) φ) μ)
      · exact Finset.sum_comm
      trans ∑ j : Fin m, ∑ a : Fin N, ∑ i ∈ Finset.univ.erase j, ∑ b : Fin N,
          (cylEval (substTwo i j (z (x b)) (z (x b)) φ) μ -
           cylEval (substTwo i j (z (x b)) (z (x a)) φ) μ -
           cylEval (substTwo i j (z (x a)) (z (x b)) φ) μ +
           cylEval (substTwo i j (z (x a)) (z (x a)) φ) μ)
      · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
      · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    rw [hswap', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hbb : ((N : ℝ) ^ 2)⁻¹ * ∑ _a : Fin N, ∑ b : Fin N,
        cylEval (substTwo i j (z (x b)) (z (x b)) φ) μ = cylEval (copyCoord i j φ) μ := by
      dsimp only [μ]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← sum_cylEval_substTwo_same_empProb hN z x i j φ]
      field_simp [hNpos.ne']
    have haa : ((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ _b : Fin N,
        cylEval (substTwo i j (z (x a)) (z (x a)) φ) μ = cylEval (copyCoord i j φ) μ := by
      rw [Finset.sum_comm]
      exact hbb
    have hab : ((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ b : Fin N,
        cylEval (substTwo i j (z (x a)) (z (x b)) φ) μ = cylEval φ μ :=
      sum_cylEval_substTwo_diff_empProb hN z x i j φ
    have hba : ((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ b : Fin N,
        cylEval (substTwo i j (z (x b)) (z (x a)) φ) μ = cylEval φ μ := by
      rw [Finset.sum_comm]; exact hab
    have h4 : (1 / 2 : ℝ) * ((N : ℝ) ^ 2)⁻¹ *
        ((∑ _a : Fin N, ∑ b : Fin N, cylEval (substTwo i j (z (x b)) (z (x b)) φ) μ) -
         (∑ a : Fin N, ∑ b : Fin N, cylEval (substTwo i j (z (x b)) (z (x a)) φ) μ) -
         (∑ a : Fin N, ∑ b : Fin N, cylEval (substTwo i j (z (x a)) (z (x b)) φ) μ) +
         (∑ a : Fin N, ∑ _b : Fin N, cylEval (substTwo i j (z (x a)) (z (x a)) φ) μ)) =
        (1 / 2 : ℝ) * (((N : ℝ) ^ 2)⁻¹ * ∑ _a : Fin N, ∑ b : Fin N,
            cylEval (substTwo i j (z (x b)) (z (x b)) φ) μ -
          ((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ b : Fin N,
            cylEval (substTwo i j (z (x b)) (z (x a)) φ) μ -
          ((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ b : Fin N,
            cylEval (substTwo i j (z (x a)) (z (x b)) φ) μ +
          ((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ _b : Fin N,
            cylEval (substTwo i j (z (x a)) (z (x a)) φ) μ) := by ring
    rw [h4, hbb, hba, hab, haa]
    ring
  -- Mutation main term vs `fvMutGen`.
  have hL1_mut_err :
      |(θ / 2) * (∑ a : Fin N, ∑ r : Fin K, q r * L1 a r) - fvMutGen θ ν₀ φ μ| ≤
        (θ / 2) * (m : ℝ) * η := by
    have hL1_mut_eq :
        (∑ a : Fin N, ∑ r : Fin K, q r * L1 a r) =
          ∑ j : Fin m, ((∑ r : Fin K, q r * cylEval (substCoord j (z r) φ) μ) - cylEval φ μ) := by
      simp only [L1]
      have h1 (a : Fin N) (r : Fin K) :
          q r * ((N : ℝ)⁻¹ * ∑ j : Fin m, (cylEval (substCoord j (z r) φ) μ -
            cylEval (substCoord j (z (x a)) φ) μ)) =
          ∑ j : Fin m, ((N : ℝ)⁻¹ * (q r * cylEval (substCoord j (z r) φ) μ) -
            (N : ℝ)⁻¹ * (q r * cylEval (substCoord j (z (x a)) φ) μ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [h1]
      trans ∑ a : Fin N, ∑ j : Fin m, ∑ r : Fin K,
          ((N : ℝ)⁻¹ * (q r * cylEval (substCoord j (z r) φ) μ) -
            (N : ℝ)⁻¹ * (q r * cylEval (substCoord j (z (x a)) φ) μ))
      · exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
      trans ∑ j : Fin m, ∑ a : Fin N, ∑ r : Fin K,
          ((N : ℝ)⁻¹ * (q r * cylEval (substCoord j (z r) φ) μ) -
            (N : ℝ)⁻¹ * (q r * cylEval (substCoord j (z (x a)) φ) μ))
      · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        congr 1
        · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
        · simp_rw [← Finset.sum_mul, hq1, one_mul]
          exact sum_cylEval_substCoord_empProb hN z x j φ
    rw [hL1_mut_eq]
    unfold fvMutGen
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (div_nonneg hθ zero_le_two)]
    have hsum_le :
        |∑ j : Fin m, (((∑ r : Fin K, q r * cylEval (substCoord j (z r) φ) μ) - cylEval φ μ) -
          (cylEval (mutCoord ν₀ j φ) μ - cylEval φ μ))| ≤ (m : ℝ) * η := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j : Fin m, |((∑ r : Fin K, q r * cylEval (substCoord j (z r) φ) μ) - cylEval φ μ) -
              (cylEval (mutCoord ν₀ j φ) μ - cylEval φ μ)|
          ≤ ∑ _j : Fin m, η := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hsub : ((∑ r : Fin K, q r * cylEval (substCoord j (z r) φ) μ) - cylEval φ μ) -
                (cylEval (mutCoord ν₀ j φ) μ - cylEval φ μ) =
                ((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
                  ((∑ r : Fin K, q r * φ (Function.update (fun k => z (x (u k))) j (z r))) -
                    ∫ y, φ (Function.update (fun k => z (x (u k))) j y) ∂(ν₀ : Measure E)) := by
              dsimp only [μ]
              simp_rw [cylEval_empProb]
              simp only [substCoord, mutCoord, ContinuousMap.coe_mk]
              rw [Finset.sum_sub_distrib, mul_sub]
              have hA : (∑ r : Fin K, q r * (((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
                  φ (Function.update (fun k => z (x (u k))) j (z r)))) =
                  ((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N, ∑ r : Fin K,
                    q r * φ (Function.update (fun k => z (x (u k))) j (z r)) := by
                rw [Finset.mul_sum]
                trans ∑ r : Fin K, ∑ u : Fin m → Fin N,
                    ((N : ℝ) ^ m)⁻¹ * (q r * φ (Function.update (fun k => z (x (u k))) j (z r)))
                · refine Finset.sum_congr rfl fun r _ => ?_
                  rw [← mul_assoc, mul_comm (q r), mul_assoc, Finset.mul_sum, Finset.mul_sum]
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
              rw [hA]; ring
            rw [hsub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hNpos.le m))]
            calc ((N : ℝ) ^ m)⁻¹ * |∑ u : Fin m → Fin N, _|
                ≤ ((N : ℝ) ^ m)⁻¹ * ∑ u : Fin m → Fin N,
                    |(∑ r : Fin K, q r * φ (Function.update (fun k => z (x (u k))) j (z r))) -
                      ∫ y, φ (Function.update (fun k => z (x (u k))) j y) ∂(ν₀ : Measure E)| :=
                  mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                    (inv_nonneg.mpr (pow_nonneg hNpos.le m))
              _ ≤ ((N : ℝ) ^ m)⁻¹ * ∑ _u : Fin m → Fin N, η :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hmut _ j)
                    (inv_nonneg.mpr (pow_nonneg hNpos.le m))
              _ = η := by
                  simp [Finset.sum_const, nsmul_eq_mul]
                  field_simp [hNpos.ne']
        _ = (m : ℝ) * η := by simp [Finset.sum_const, nsmul_eq_mul]
    calc (θ / 2) * |∑ j : Fin m, _| ≤ (θ / 2) * ((m : ℝ) * η) :=
          mul_le_mul_of_nonneg_left hsum_le (div_nonneg hθ zero_le_two)
      _ = (θ / 2) * (m : ℝ) * η := by ring
  -- Selection main term equals `fvSelGen` identically!
  have hL1_sel :
      ((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
        σ (z (x b), z (x c)) * L1 a (x b) = fvSelGen σ φ μ := by
    unfold L1 fvSelGen
    have h1 :
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
          σ (z (x b), z (x c)) * ((N : ℝ)⁻¹ * ∑ j : Fin m,
            (cylEval (substCoord j (z (x b)) φ) μ - cylEval (substCoord j (z (x a)) φ) μ))) =
        ∑ j : Fin m,
          ((N : ℝ)⁻¹ * ∑ _a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
              σ (z (x b), z (x c)) * cylEval (substCoord j (z (x b)) φ) μ -
            (∑ b : Fin N, ∑ c : Fin N, σ (z (x b), z (x c))) *
              ((N : ℝ)⁻¹ * ∑ a : Fin N, cylEval (substCoord j (z (x a)) φ) μ)) := by
      have hterm (a b c : Fin N) :
          σ (z (x b), z (x c)) * ((N : ℝ)⁻¹ * ∑ j : Fin m,
            (cylEval (substCoord j (z (x b)) φ) μ - cylEval (substCoord j (z (x a)) φ) μ)) =
          ∑ j : Fin m,
            ((N : ℝ)⁻¹ * (σ (z (x b), z (x c)) * cylEval (substCoord j (z (x b)) φ) μ) -
              (N : ℝ)⁻¹ * (σ (z (x b), z (x c)) * cylEval (substCoord j (z (x a)) φ) μ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hterm]
      trans ∑ a : Fin N, ∑ b : Fin N, ∑ j : Fin m, ∑ c : Fin N,
          ((N : ℝ)⁻¹ * (σ (z (x b), z (x c)) * cylEval (substCoord j (z (x b)) φ) μ) -
            (N : ℝ)⁻¹ * (σ (z (x b), z (x c)) * cylEval (substCoord j (z (x a)) φ) μ))
      · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
      trans ∑ a : Fin N, ∑ j : Fin m, ∑ b : Fin N, ∑ c : Fin N,
          ((N : ℝ)⁻¹ * (σ (z (x b), z (x c)) * cylEval (substCoord j (z (x b)) φ) μ) -
            (N : ℝ)⁻¹ * (σ (z (x b), z (x c)) * cylEval (substCoord j (z (x a)) φ) μ))
      · exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
      trans ∑ j : Fin m, ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
          ((N : ℝ)⁻¹ * (σ (z (x b), z (x c)) * cylEval (substCoord j (z (x b)) φ) μ) -
            (N : ℝ)⁻¹ * (σ (z (x b), z (x c)) * cylEval (substCoord j (z (x a)) φ) μ))
      · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        congr 1
        calc (N : ℝ)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
                σ (z (x b), z (x c)) * cylEval (substCoord j (z (x a)) φ) μ
            = (N : ℝ)⁻¹ * ∑ a : Fin N,
                (∑ b : Fin N, ∑ c : Fin N, σ (z (x b), z (x c))) *
                  cylEval (substCoord j (z (x a)) φ) μ := by
              congr 1
              refine Finset.sum_congr rfl fun a _ => by simp_rw [Finset.sum_mul]
          _ = (∑ b : Fin N, ∑ c : Fin N, σ (z (x b), z (x c))) *
                ((N : ℝ)⁻¹ * ∑ a : Fin N, cylEval (substCoord j (z (x a)) φ) μ) := by
              rw [← Finset.mul_sum]; ring
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [μ]
    rw [mul_sub, sum_cylEval_substCoord_empProb hN z x j φ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc (N : ℝ)⁻¹, inv_mul_cancel₀ hNpos.ne', one_mul,
      sum_selAddCoord_empProb hN z x σ j φ, ← mul_assoc, pairEval_empProb hN z x σ]
    ring
  -- Assemble the 4 remainder bounds.
  have hsplit :
      τ * (C.expect F x - F x) - fvGenerator θ ν₀ σ φ μ =
        (1 / 2 : ℝ) * ∑ a : Fin N, ∑ b : Fin N, (Δ a (x b) - (L1 a (x b) + L2 a (x b))) -
        ((θ + 2 * M) / (2 * (N : ℝ))) * ∑ a : Fin N, ∑ b : Fin N, (Δ a (x b) - L1 a (x b)) +
        (θ / 2) * ∑ a : Fin N, ∑ r : Fin K, q r * (Δ a r - L1 a r) +
        ((θ / 2) * (∑ a : Fin N, ∑ r : Fin K, q r * L1 a r) - fvMutGen θ ν₀ φ μ) +
        ((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
          σ (z (x b), z (x c)) * (Δ a (x b) - L1 a (x b)) := by
    have hexp : C.expect F x - F x =
        (1 - (θ + 2 * M) / (N : ℝ)) * (((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, Δ a (x b)) +
        (θ / (N : ℝ)) * ((N : ℝ)⁻¹ * ∑ a : Fin N, ∑ r : Fin K, q r * Δ a r) +
        (2 * M / (N : ℝ)) * (((N : ℝ) ^ 3)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
          (σ (z (x b), z (x c)) / M) * Δ a (x b)) :=
      moranChain_expect_sub hN z q hq0 hq1 θ hθ σ hσ hprob F x
    have hsel_fac :
        τ * ((2 * M / (N : ℝ)) * (((N : ℝ) ^ 3)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
          (σ (z (x b), z (x c)) / M) * Δ a (x b))) =
        ((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
          σ (z (x b), z (x c)) * Δ a (x b) := by
      have hdiv : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
          (σ (z (x b), z (x c)) / M) * Δ a (x b) =
          M⁻¹ * ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, σ (z (x b), z (x c)) * Δ a (x b) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      rw [hdiv]; dsimp only [τ, M]; field_simp [hNpos.ne', hM.ne']
    have hcoal_fac :
        τ * ((1 - (θ + 2 * M) / (N : ℝ)) * (((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ b : Fin N,
          Δ a (x b))) =
        (1 / 2 : ℝ) * ∑ a : Fin N, ∑ b : Fin N, Δ a (x b) -
          ((θ + 2 * M) / (2 * (N : ℝ))) * ∑ a : Fin N, ∑ b : Fin N, Δ a (x b) := by
      dsimp only [τ, M]; field_simp [hNpos.ne']
    have hmut_fac :
        τ * ((θ / (N : ℝ)) * ((N : ℝ)⁻¹ * ∑ a : Fin N, ∑ r : Fin K, q r * Δ a r)) =
        (θ / 2) * ∑ a : Fin N, ∑ r : Fin K, q r * Δ a r := by
      dsimp only [τ]; field_simp [hNpos.ne']
    have hR1 : ∑ a : Fin N, ∑ b : Fin N, (Δ a (x b) - (L1 a (x b) + L2 a (x b))) =
        (∑ a : Fin N, ∑ b : Fin N, Δ a (x b)) - (∑ a : Fin N, ∑ b : Fin N, L2 a (x b)) := by
      simp_rw [sub_add_eq_sub_sub, Finset.sum_sub_distrib, hL1_coal0, sub_zero]
    have hR2 : ∑ a : Fin N, ∑ b : Fin N, (Δ a (x b) - L1 a (x b)) =
        ∑ a : Fin N, ∑ b : Fin N, Δ a (x b) := by
      simp_rw [Finset.sum_sub_distrib, hL1_coal0, sub_zero]
    have hR3 : ∑ a : Fin N, ∑ r : Fin K, q r * (Δ a r - L1 a r) =
        (∑ a : Fin N, ∑ r : Fin K, q r * Δ a r) - ∑ a : Fin N, ∑ r : Fin K, q r * L1 a r := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hR4 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
        σ (z (x b), z (x c)) * (Δ a (x b) - L1 a (x b)) =
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, σ (z (x b), z (x c)) * Δ a (x b)) -
        ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, σ (z (x b), z (x c)) * L1 a (x b) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    change τ * (C.expect F x - F x) - (fvCoalGen φ μ + fvMutGen θ ν₀ φ μ + fvSelGen σ φ μ) = _
    rw [hexp, mul_add, mul_add, hcoal_fac, hmut_fac, hsel_fac, ← hL2_coal, ← hL1_sel,
      hR1, hR2, hR3, hR4]
    ring
  have hB1 :
      |(1 / 2 : ℝ) * ∑ a : Fin N, ∑ b : Fin N, (Δ a (x b) - (L1 a (x b) + L2 a (x b)))| ≤
        (((2 + 2 * (m : ℝ) + 2 * (m : ℝ) ^ 2) * (m : ℝ) ^ 3 / 2) / (N : ℝ)) * ‖φ‖ := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2 : ℝ) * |∑ a : Fin N, ∑ b : Fin N, (Δ a (x b) - (L1 a (x b) + L2 a (x b)))|
        ≤ (1 / 2 : ℝ) * ∑ a : Fin N, ∑ b : Fin N, |Δ a (x b) - (L1 a (x b) + L2 a (x b))| :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ∑ _a : Fin N, ∑ _b : Fin N,
            (((2 + 2 * (m : ℝ) + 2 * (m : ℝ) ^ 2) * (m : ℝ) ^ 3 / (N : ℝ) ^ 3) * ‖φ‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
            Finset.sum_le_sum fun b _ => hE2 a (x b)) (by norm_num)
      _ = (((2 + 2 * (m : ℝ) + 2 * (m : ℝ) ^ 2) * (m : ℝ) ^ 3 / 2) / (N : ℝ)) * ‖φ‖ := by
          simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hNpos.ne']
  have hB2 :
      |((θ + 2 * M) / (2 * (N : ℝ))) * ∑ a : Fin N, ∑ b : Fin N, (Δ a (x b) - L1 a (x b))| ≤
        ((θ + 2 * M) * (1 + (m : ℝ)) * (m : ℝ) ^ 2 / (N : ℝ)) * ‖φ‖ := by
    have hc0 : 0 ≤ (θ + 2 * M) / (2 * (N : ℝ)) :=
      div_nonneg (add_nonneg hθ (mul_nonneg zero_le_two hM.le)) (mul_nonneg zero_le_two hNpos.le)
    rw [abs_mul, abs_of_nonneg hc0]
    calc ((θ + 2 * M) / (2 * (N : ℝ))) * |∑ a : Fin N, ∑ b : Fin N, (Δ a (x b) - L1 a (x b))|
        ≤ ((θ + 2 * M) / (2 * (N : ℝ))) * ∑ a : Fin N, ∑ b : Fin N, |Δ a (x b) - L1 a (x b)| :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)) hc0
      _ ≤ ((θ + 2 * M) / (2 * (N : ℝ))) * ∑ _a : Fin N, ∑ _b : Fin N,
            ((2 * (1 + (m : ℝ)) * (m : ℝ) ^ 2 / (N : ℝ) ^ 2) * ‖φ‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
            Finset.sum_le_sum fun b _ => hE1 a (x b)) hc0
      _ = ((θ + 2 * M) * (1 + (m : ℝ)) * (m : ℝ) ^ 2 / (N : ℝ)) * ‖φ‖ := by
          simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hNpos.ne']
  have hB3 :
      |(θ / 2) * ∑ a : Fin N, ∑ r : Fin K, q r * (Δ a r - L1 a r)| ≤
        (θ * (1 + (m : ℝ)) * (m : ℝ) ^ 2 / (N : ℝ)) * ‖φ‖ := by
    have hc0 : 0 ≤ θ / 2 := div_nonneg hθ zero_le_two
    rw [abs_mul, abs_of_nonneg hc0]
    calc (θ / 2) * |∑ a : Fin N, ∑ r : Fin K, q r * (Δ a r - L1 a r)|
        ≤ (θ / 2) * ∑ a : Fin N, ∑ r : Fin K, |q r * (Δ a r - L1 a r)| :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)) hc0
      _ ≤ (θ / 2) * ∑ _a : Fin N, ∑ r : Fin K,
            q r * ((2 * (1 + (m : ℝ)) * (m : ℝ) ^ 2 / (N : ℝ) ^ 2) * ‖φ‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
            Finset.sum_le_sum fun r _ => by
              rw [abs_mul, abs_of_nonneg (hq0 r)]
              exact mul_le_mul_of_nonneg_left (hE1 a r) (hq0 r)) hc0
      _ = (θ * (1 + (m : ℝ)) * (m : ℝ) ^ 2 / (N : ℝ)) * ‖φ‖ := by
          simp only [← Finset.sum_mul, hq1, one_mul, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          field_simp [hNpos.ne']
  have hB4 :
      |((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
        σ (z (x b), z (x c)) * (Δ a (x b) - L1 a (x b))| ≤
        (2 * M * (1 + (m : ℝ)) * (m : ℝ) ^ 2 / (N : ℝ)) * ‖φ‖ := by
    have hc0 : 0 ≤ ((N : ℝ) ^ 2)⁻¹ := inv_nonneg.mpr (pow_nonneg hNpos.le 2)
    rw [abs_mul, abs_of_nonneg hc0]
    calc ((N : ℝ) ^ 2)⁻¹ * |∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
            σ (z (x b), z (x c)) * (Δ a (x b) - L1 a (x b))|
        ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
            |σ (z (x b), z (x c)) * (Δ a (x b) - L1 a (x b))| :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _))) hc0
      _ ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ _a : Fin N, ∑ _b : Fin N, ∑ _c : Fin N,
            (M * ((2 * (1 + (m : ℝ)) * (m : ℝ) ^ 2 / (N : ℝ) ^ 2) * ‖φ‖)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
            Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => by
              rw [abs_mul, abs_of_nonneg (hσ _)]
              exact mul_le_mul (le_trans (hσ_le _) (by linarith)) (hE1 a (x b))
                (abs_nonneg _) hM.le) hc0
      _ = (2 * M * (1 + (m : ℝ)) * (m : ℝ) ^ 2 / (N : ℝ)) * ‖φ‖ := by
          simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hNpos.ne']
  dsimp only
  change |τ * (C.expect F x - F x) - fvGenerator θ ν₀ σ φ μ| ≤ _
  rw [hsplit]
  have htri : ∀ u₁ u₂ u₃ u₄ u₅ : ℝ,
      |u₁ - u₂ + u₃ + u₄ + u₅| ≤ |u₁| + |u₂| + |u₃| + |u₄| + |u₅| := fun u₁ u₂ u₃ u₄ u₅ => by
    calc |u₁ - u₂ + u₃ + u₄ + u₅|
        ≤ |u₁ - u₂ + u₃ + u₄| + |u₅| := abs_add_le _ _
      _ ≤ |u₁ - u₂ + u₃| + |u₄| + |u₅| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ |u₁ - u₂| + |u₃| + |u₄| + |u₅| := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ ≤ |u₁| + |u₂| + |u₃| + |u₄| + |u₅| :=
          add_le_add (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl) le_rfl
  have hsum_all := (htri _ _ _ _ _).trans (add_le_add (add_le_add (add_le_add
    (add_le_add hB1 hB2) hB3) hL1_mut_err) hB4)
  refine hsum_all.trans_eq ?_
  dsimp only [M]; ring

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
noncomputable def moranInterpPath {N K : ℕ} (τ : ℝ) (hτ : 0 < τ) (hN : 0 < N)
    (z : Fin K → E) (ω : ℕ → Fin N → Fin K) : C(ℝ≥0, ProbabilityMeasure E) :=
  ⟨fun t =>
    let u : ℝ := τ * (t : ℝ)
    let k : ℕ := Nat.floor u
    convexCombProb (u - (k : ℝ)) (empProb hN z (ω (k + 1))) (empProb hN z (ω k)), by
    rw [continuous_iff_continuousAt]
    intro t₀
    rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    let a : ℕ → ℝ := fun l => ∫ y, f y ∂(empProb hN z (ω l) : Measure E)
    have hpt (t : ℝ≥0) :
        (∫ y, f y ∂(convexCombProb (τ * (t : ℝ) - (Nat.floor (τ * (t : ℝ)) : ℝ))
          (empProb hN z (ω (Nat.floor (τ * (t : ℝ)) + 1)))
          (empProb hN z (ω (Nat.floor (τ * (t : ℝ))))) : Measure E)) =
        Rhone.Diffusion.rescaledPath τ a t := by
      have hu : 0 ≤ τ * (t : ℝ) := mul_nonneg hτ.le t.2
      have hα0 : 0 ≤ τ * (t : ℝ) - (Nat.floor (τ * (t : ℝ)) : ℝ) := sub_nonneg.mpr (Nat.floor_le hu)
      have hα1 : τ * (t : ℝ) - (Nat.floor (τ * (t : ℝ)) : ℝ) ≤ 1 := by
        linarith [Nat.lt_floor_add_one (τ * (t : ℝ))]
      have hα : τ * (t : ℝ) - (Nat.floor (τ * (t : ℝ)) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0, hα1⟩
      have hμ_eq : (convexCombProb (τ * (t : ℝ) - (Nat.floor (τ * (t : ℝ)) : ℝ))
            (empProb hN z (ω (Nat.floor (τ * (t : ℝ)) + 1)))
            (empProb hN z (ω (Nat.floor (τ * (t : ℝ))))) : Measure E) =
          ENNReal.ofReal (τ * (t : ℝ) - (Nat.floor (τ * (t : ℝ)) : ℝ)) •
              (empProb hN z (ω (Nat.floor (τ * (t : ℝ)) + 1)) : Measure E) +
            ENNReal.ofReal (1 - (τ * (t : ℝ) - (Nat.floor (τ * (t : ℝ)) : ℝ))) •
              (empProb hN z (ω (Nat.floor (τ * (t : ℝ)))) : Measure E) := by
        simp [convexCombProb, clampUnit_of_mem hα]
      rw [hμ_eq, integral_add_measure
        ((f.integrable (μ := (empProb hN z (ω (Nat.floor (τ * (t : ℝ)) + 1)) :
          Measure E))).smul_measure ENNReal.ofReal_ne_top)
        ((f.integrable (μ := (empProb hN z (ω (Nat.floor (τ * (t : ℝ)))) :
          Measure E))).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
        ENNReal.toReal_ofReal hα0, ENNReal.toReal_ofReal (sub_nonneg.mpr hα1),
        Rhone.Diffusion.rescaledPath_apply, Rhone.Diffusion.interpolate_eq_floor a hu]
      dsimp only [a]; ring
    simp_rw [hpt]
    exact (Rhone.Diffusion.rescaledPath τ a).continuous.continuousAt⟩

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem moranInterpPath_integral {N K : ℕ} (τ : ℝ) (hτ : 0 < τ) (hN : 0 < N)
    (z : Fin K → E) (ω : ℕ → Fin N → Fin K) (g : C(E, ℝ)) (t : ℝ≥0) :
    (∫ y, g y ∂(moranInterpPath τ hτ hN z ω t : Measure E)) =
      Rhone.Diffusion.rescaledPath τ
        (fun l => ∫ y, g y ∂(empProb hN z (ω l) : Measure E)) t := by
  have hu : 0 ≤ τ * (t : ℝ) := mul_nonneg hτ.le t.2
  have hα0 : 0 ≤ τ * (t : ℝ) - (Nat.floor (τ * (t : ℝ)) : ℝ) := sub_nonneg.mpr (Nat.floor_le hu)
  have hα1 : τ * (t : ℝ) - (Nat.floor (τ * (t : ℝ)) : ℝ) ≤ 1 := by
    linarith [Nat.lt_floor_add_one (τ * (t : ℝ))]
  have hα : τ * (t : ℝ) - (Nat.floor (τ * (t : ℝ)) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0, hα1⟩
  have hInt (l : ℕ) : Integrable g (empProb hN z (ω l) : Measure E) :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hμ_eq : (moranInterpPath τ hτ hN z ω t : Measure E) =
      ENNReal.ofReal (τ * (t : ℝ) - (Nat.floor (τ * (t : ℝ)) : ℝ)) •
          (empProb hN z (ω (Nat.floor (τ * (t : ℝ)) + 1)) : Measure E) +
        ENNReal.ofReal (1 - (τ * (t : ℝ) - (Nat.floor (τ * (t : ℝ)) : ℝ))) •
          (empProb hN z (ω (Nat.floor (τ * (t : ℝ)))) : Measure E) := by
    change (convexCombProb (τ * (t : ℝ) - (Nat.floor (τ * (t : ℝ)) : ℝ))
      (empProb hN z (ω (Nat.floor (τ * (t : ℝ)) + 1)))
      (empProb hN z (ω (Nat.floor (τ * (t : ℝ))))) : Measure E) = _
    simp only [convexCombProb, clampUnit_of_mem hα]
    rfl
  rw [hμ_eq, integral_add_measure ((hInt _).smul_measure ENNReal.ofReal_ne_top)
    ((hInt _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal hα0, ENNReal.toReal_ofReal (sub_nonneg.mpr hα1),
    Rhone.Diffusion.rescaledPath_apply, Rhone.Diffusion.interpolate_eq_floor _ hu]
  ring

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem measurable_moranInterpPath {N K : ℕ} (τ : ℝ) (hτ : 0 < τ) (hN : 0 < N)
    (z : Fin K → E) : Measurable (moranInterpPath τ hτ hN z) := by
  let : BorelSpace (ProbabilityMeasure E) := probabilityMeasure_borelSpace
  let : SecondCountableTopology (ProbabilityMeasure E) :=
    probabilityMeasure_secondCountableTopology
  have hms : (ContinuousMap.measurableSpace : MeasurableSpace C(ℝ≥0, ProbabilityMeasure E)) =
      ⨆ t : ℝ≥0, MeasurableSpace.comap (fun w : C(ℝ≥0, ProbabilityMeasure E) => w t)
        (inferInstance : MeasurableSpace (ProbabilityMeasure E)) := by
    change borel C(ℝ≥0, ProbabilityMeasure E) = _
    rw [ContinuousMap.borel_eq_iSup_comap_eval]
    simp_rw [← BorelSpace.measurable_eq (α := ProbabilityMeasure E)]
  rw [measurable_iff_comap_le, hms, MeasurableSpace.comap_iSup]
  refine iSup_le fun t => ?_
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  let k : ℕ := Nat.floor (τ * (t : ℝ))
  let f : (Fin N → Fin K) × (Fin N → Fin K) → ProbabilityMeasure E := fun p =>
    convexCombProb (τ * (t : ℝ) - (k : ℝ)) (empProb hN z p.2) (empProb hN z p.1)
  have hf : Measurable f := Measurable.of_discrete
  have heq : ((fun w : C(ℝ≥0, ProbabilityMeasure E) => w t) ∘ moranInterpPath τ hτ hN z) =
      f ∘ fun ω : ℕ → Fin N → Fin K => (ω k, ω (k + 1)) := funext fun _ => rfl
  rw [heq]
  exact hf.comp ((measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1)))

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem abs_cylEval_moranInterpPath_sub_floor_le {N K : ℕ} (τ : ℝ) (hτ : 0 < τ) (hN : 0 < N)
    (z : Fin K → E) (ω : ℕ → Fin N → Fin K)
    (hstep : ∀ l : ℕ, ∃ (a : Fin N) (r : Fin K), ω (l + 1) = Function.update (ω l) a r)
    {m : ℕ} (φ : C(Fin m → E, ℝ)) (t : ℝ≥0) :
    |cylEval φ (moranInterpPath τ hτ hN z ω t) -
      cylEval φ (empProb hN z (ω (Nat.floor (τ * (t : ℝ)))))| ≤
      (2 * (m : ℝ) / (N : ℝ)) * ‖φ‖ := by
  have hu : 0 ≤ τ * (t : ℝ) := mul_nonneg hτ.le t.2
  have hα : τ * (t : ℝ) - (Nat.floor (τ * (t : ℝ)) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le hu), by linarith [Nat.lt_floor_add_one (τ * (t : ℝ))]⟩
  obtain ⟨a, r, har⟩ := hstep (Nat.floor (τ * (t : ℝ)))
  change |cylEval φ (convexCombProb (τ * (t : ℝ) - (Nat.floor (τ * (t : ℝ)) : ℝ))
      (empProb hN z (ω (Nat.floor (τ * (t : ℝ)) + 1)))
      (empProb hN z (ω (Nat.floor (τ * (t : ℝ)))))) - _| ≤ _
  rw [har]
  exact abs_cylEval_convexCombProb_empUpdate_le hN z _ a r hα φ

/-- Source: ethier_kurtz1986, ch. 10, sec. 4; ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem abs_fvGenerator_moranInterpPath_sub_floor_le {N K : ℕ} (τ : ℝ) (hτ : 0 < τ) (hN : 0 < N)
    (z : Fin K → E) (ω : ℕ → Fin N → Fin K)
    (hstep : ∀ l : ℕ, ∃ (a : Fin N) (r : Fin K), ω (l + 1) = Function.update (ω l) a r)
    (θ : ℝ) (hθ : 0 ≤ θ) (ν₀ : ProbabilityMeasure E) (σ : C(E × E, ℝ))
    {m : ℕ} (φ : C(Fin m → E, ℝ)) (t : ℝ≥0) :
    |fvGenerator θ ν₀ σ φ (moranInterpPath τ hτ hN z ω t) -
      fvGenerator θ ν₀ σ φ (empProb hN z (ω (Nat.floor (τ * (t : ℝ)))))| ≤
      ((2 * (m : ℝ) ^ 3 + 2 * θ * (m : ℝ) ^ 2 +
        (4 * (m : ℝ) + 6) * (m : ℝ) * ‖σ‖) / (N : ℝ)) * ‖φ‖ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let μ₁ := moranInterpPath τ hτ hN z ω t
  let μ₂ := empProb hN z (ω (Nat.floor (τ * (t : ℝ))))
  have hcyl {d : ℕ} (ψ : C(Fin d → E, ℝ)) :
      |cylEval ψ μ₁ - cylEval ψ μ₂| ≤ (2 * (d : ℝ) / (N : ℝ)) * ‖ψ‖ :=
    abs_cylEval_moranInterpPath_sub_floor_le τ hτ hN z ω hstep ψ t
  have hcoal : |fvCoalGen φ μ₁ - fvCoalGen φ μ₂| ≤ (2 * (m : ℝ) ^ 3 / (N : ℝ)) * ‖φ‖ := by
    unfold fvCoalGen
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2 : ℝ) * |∑ j : Fin m, _|
        ≤ (1 / 2 : ℝ) * ∑ j : Fin m, ∑ i ∈ Finset.univ.erase j,
            |(cylEval (copyCoord i j φ) μ₁ - cylEval φ μ₁) -
              (cylEval (copyCoord i j φ) μ₂ - cylEval φ μ₂)| := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ => ?_)) (by norm_num)
          rw [← Finset.sum_sub_distrib]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (1 / 2 : ℝ) * ∑ _j : Fin m, ∑ _i ∈ Finset.univ.erase _j,
            ((4 * (m : ℝ) / (N : ℝ)) * ‖φ‖) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun i _ => ?_) (by norm_num)
          have hrew : (cylEval (copyCoord i j φ) μ₁ - cylEval φ μ₁) -
              (cylEval (copyCoord i j φ) μ₂ - cylEval φ μ₂) =
              (cylEval (copyCoord i j φ) μ₁ - cylEval (copyCoord i j φ) μ₂) -
              (cylEval φ μ₁ - cylEval φ μ₂) := by ring
          rw [hrew]
          have h1 := (hcyl (copyCoord i j φ)).trans
            (mul_le_mul_of_nonneg_left (norm_copyCoord_le i j φ)
              (div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg m)) hNpos.le))
          have h2 := hcyl φ
          calc _ ≤ |cylEval (copyCoord i j φ) μ₁ - cylEval (copyCoord i j φ) μ₂| +
                  |cylEval φ μ₁ - cylEval φ μ₂| := abs_sub _ _
            _ ≤ (2 * (m : ℝ) / (N : ℝ)) * ‖φ‖ + (2 * (m : ℝ) / (N : ℝ)) * ‖φ‖ := add_le_add h1 h2
            _ = (4 * (m : ℝ) / (N : ℝ)) * ‖φ‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ∑ _j : Fin m, ((m : ℝ) * ((4 * (m : ℝ) / (N : ℝ)) * ‖φ‖)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by norm_num)
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : ((Finset.univ.erase j : Finset (Fin m)).card : ℝ) ≤ (m : ℝ) := by
            have : (Finset.univ.erase j : Finset (Fin m)).card ≤ m :=
              (Finset.card_erase_le).trans (by simp)
            exact_mod_cast this
          exact mul_le_mul_of_nonneg_right hcard
            (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg m)) hNpos.le)
              (norm_nonneg φ))
      _ = (2 * (m : ℝ) ^ 3 / (N : ℝ)) * ‖φ‖ := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hmut : |fvMutGen θ ν₀ φ μ₁ - fvMutGen θ ν₀ φ μ₂| ≤
      (2 * θ * (m : ℝ) ^ 2 / (N : ℝ)) * ‖φ‖ := by
    unfold fvMutGen
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (div_nonneg hθ zero_le_two)]
    calc (θ / 2) * |∑ j : Fin m, _|
        ≤ (θ / 2) * ∑ j : Fin m, |(cylEval (mutCoord ν₀ j φ) μ₁ - cylEval φ μ₁) -
            (cylEval (mutCoord ν₀ j φ) μ₂ - cylEval φ μ₂)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (div_nonneg hθ zero_le_two)
      _ ≤ (θ / 2) * ∑ _j : Fin m, ((4 * (m : ℝ) / (N : ℝ)) * ‖φ‖) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_)
            (div_nonneg hθ zero_le_two)
          have hrew : (cylEval (mutCoord ν₀ j φ) μ₁ - cylEval φ μ₁) -
              (cylEval (mutCoord ν₀ j φ) μ₂ - cylEval φ μ₂) =
              (cylEval (mutCoord ν₀ j φ) μ₁ - cylEval (mutCoord ν₀ j φ) μ₂) -
              (cylEval φ μ₁ - cylEval φ μ₂) := by ring
          rw [hrew]
          have h1 := (hcyl (mutCoord ν₀ j φ)).trans
            (mul_le_mul_of_nonneg_left (norm_mutCoord_le ν₀ j φ)
              (div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg m)) hNpos.le))
          have h2 := hcyl φ
          calc _ ≤ |cylEval (mutCoord ν₀ j φ) μ₁ - cylEval (mutCoord ν₀ j φ) μ₂| +
                  |cylEval φ μ₁ - cylEval φ μ₂| := abs_sub _ _
            _ ≤ (2 * (m : ℝ) / (N : ℝ)) * ‖φ‖ + (2 * (m : ℝ) / (N : ℝ)) * ‖φ‖ := add_le_add h1 h2
            _ = (4 * (m : ℝ) / (N : ℝ)) * ‖φ‖ := by ring
      _ = (2 * θ * (m : ℝ) ^ 2 / (N : ℝ)) * ‖φ‖ := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hsel : |fvSelGen σ φ μ₁ - fvSelGen σ φ μ₂| ≤
      ((4 * (m : ℝ) + 6) * (m : ℝ) * ‖σ‖ / (N : ℝ)) * ‖φ‖ := by
    unfold fvSelGen
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j : Fin m, |(cylEval (selAddCoord σ j φ) μ₁ - cylEval φ μ₁ * pairEval σ μ₁) -
            (cylEval (selAddCoord σ j φ) μ₂ - cylEval φ μ₂ * pairEval σ μ₂)|
        ≤ ∑ _j : Fin m, (((4 * (m : ℝ) + 6) * ‖σ‖ / (N : ℝ)) * ‖φ‖) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hrew : (cylEval (selAddCoord σ j φ) μ₁ - cylEval φ μ₁ * pairEval σ μ₁) -
              (cylEval (selAddCoord σ j φ) μ₂ - cylEval φ μ₂ * pairEval σ μ₂) =
              (cylEval (selAddCoord σ j φ) μ₁ - cylEval (selAddCoord σ j φ) μ₂) -
              (cylEval (tensorCyl φ (pairCyl σ)) μ₁ - cylEval (tensorCyl φ (pairCyl σ)) μ₂) := by
            simp only [cylEval_tensorCyl, cylEval_pairCyl]; ring
          rw [hrew]
          have h1 : |cylEval (selAddCoord σ j φ) μ₁ - cylEval (selAddCoord σ j φ) μ₂| ≤
              (2 * ((m + 1 : ℕ) : ℝ) / (N : ℝ)) * (‖φ‖ * ‖σ‖) :=
            (hcyl (selAddCoord σ j φ)).trans
              (mul_le_mul_of_nonneg_left (norm_selAddCoord_le σ j φ)
                (div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hNpos.le))
          have h2 : |cylEval (tensorCyl φ (pairCyl σ)) μ₁ - cylEval (tensorCyl φ (pairCyl σ)) μ₂| ≤
              (2 * ((m + 2 : ℕ) : ℝ) / (N : ℝ)) * (‖φ‖ * ‖σ‖) :=
            (hcyl (tensorCyl φ (pairCyl σ))).trans
              (mul_le_mul_of_nonneg_left
                ((norm_tensorCyl_le φ (pairCyl σ)).trans
                  (mul_le_mul_of_nonneg_left (norm_pairCyl_le σ) (norm_nonneg φ)))
                (div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hNpos.le))
          calc _ ≤ |cylEval (selAddCoord σ j φ) μ₁ - cylEval (selAddCoord σ j φ) μ₂| +
                  |cylEval (tensorCyl φ (pairCyl σ)) μ₁ - cylEval (tensorCyl φ (pairCyl σ)) μ₂| :=
                abs_sub _ _
            _ ≤ (2 * ((m + 1 : ℕ) : ℝ) / (N : ℝ)) * (‖φ‖ * ‖σ‖) +
                (2 * ((m + 2 : ℕ) : ℝ) / (N : ℝ)) * (‖φ‖ * ‖σ‖) := add_le_add h1 h2
            _ = ((4 * (m : ℝ) + 6) * ‖σ‖ / (N : ℝ)) * ‖φ‖ := by push_cast; ring
      _ = ((4 * (m : ℝ) + 6) * (m : ℝ) * ‖σ‖ / (N : ℝ)) * ‖φ‖ := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hgen_diff : fvGenerator θ ν₀ σ φ μ₁ - fvGenerator θ ν₀ σ φ μ₂ =
      (fvCoalGen φ μ₁ - fvCoalGen φ μ₂) + (fvMutGen θ ν₀ φ μ₁ - fvMutGen θ ν₀ φ μ₂) +
      (fvSelGen σ φ μ₁ - fvSelGen σ φ μ₂) := by
    simp only [fvGenerator, fvNeutralGen]; ring
  rw [hgen_diff]
  calc _ ≤ |fvCoalGen φ μ₁ - fvCoalGen φ μ₂| + |fvMutGen θ ν₀ φ μ₁ - fvMutGen θ ν₀ φ μ₂| +
          |fvSelGen σ φ μ₁ - fvSelGen σ φ μ₂| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (2 * (m : ℝ) ^ 3 / (N : ℝ)) * ‖φ‖ + (2 * θ * (m : ℝ) ^ 2 / (N : ℝ)) * ‖φ‖ +
        ((4 * (m : ℝ) + 6) * (m : ℝ) * ‖σ‖ / (N : ℝ)) * ‖φ‖ :=
        add_le_add (add_le_add hcoal hmut) hsel
    _ = ((2 * (m : ℝ) ^ 3 + 2 * θ * (m : ℝ) ^ 2 +
        (4 * (m : ℝ) + 6) * (m : ℝ) * ‖σ‖) / (N : ℝ)) * ‖φ‖ := by ring

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem abs_integral_fvGenerator_moranInterpPath_sub_sum_le {N K : ℕ} (τ : ℝ) (hτ : 0 < τ)
    (hN : 0 < N) (z : Fin K → E) (ω : ℕ → Fin N → Fin K)
    (hstep : ∀ l : ℕ, ∃ (a : Fin N) (r : Fin K), ω (l + 1) = Function.update (ω l) a r)
    (θ : ℝ) (hθ : 0 ≤ θ) (ν₀ : ProbabilityMeasure E) (σ : C(E × E, ℝ))
    {m : ℕ} (φ : C(Fin m → E, ℝ)) {s t : ℝ≥0} (hst : s ≤ t) :
    |(∫ r in (s : ℝ)..(t : ℝ),
        fvGenerator θ ν₀ σ φ (moranInterpPath τ hτ hN z ω r.toNNReal)) -
      (∑ l ∈ Finset.Ico (Nat.floor (τ * (s : ℝ))) (Nat.floor (τ * (t : ℝ))),
        fvGenerator θ ν₀ σ φ (empProb hN z (ω l))) / τ| ≤
      (((t : ℝ) - (s : ℝ)) + 1 / τ) *
        (((2 * (m : ℝ) ^ 3 + 2 * θ * (m : ℝ) ^ 2 +
          (4 * (m : ℝ) + 6) * (m : ℝ) * ‖σ‖) / (N : ℝ)) * ‖φ‖) +
      2 * (((m : ℝ) * m + |θ| * m + 2 * m * ‖σ‖) * ‖φ‖) / τ := by
  let w := moranInterpPath τ hτ hN z ω
  let f : ℝ → ℝ := fun r => fvGenerator θ ν₀ σ φ (w r.toNNReal)
  have hf_cont : Continuous f :=
    (continuous_fvGenerator θ ν₀ σ φ).comp (w.continuous.comp continuous_real_toNNReal)
  let G : ℝ := ((m : ℝ) * m + |θ| * m + 2 * m * ‖σ‖) * ‖φ‖
  have hG0 : 0 ≤ G :=
    mul_nonneg (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg m))
      (mul_nonneg (abs_nonneg θ) (Nat.cast_nonneg m)))
      (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg m)) (norm_nonneg σ)))
      (norm_nonneg φ)
  have hf_bd (r : ℝ) : ‖f r‖ ≤ G := by
    rw [Real.norm_eq_abs]; exact abs_fvGenerator_le θ ν₀ σ φ _
  let δ : ℝ := ((2 * (m : ℝ) ^ 3 + 2 * θ * (m : ℝ) ^ 2 +
    (4 * (m : ℝ) + 6) * (m : ℝ) * ‖σ‖) / (N : ℝ)) * ‖φ‖
  have hδ0 : 0 ≤ δ :=
    mul_nonneg (div_nonneg (add_nonneg (add_nonneg
      (mul_nonneg zero_le_two (pow_nonneg (Nat.cast_nonneg m) 3))
      (mul_nonneg (mul_nonneg zero_le_two hθ) (pow_nonneg (Nat.cast_nonneg m) 2)))
      (mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg m))
        (by norm_num)) (Nat.cast_nonneg m)) (norm_nonneg σ)))
      (Nat.cast_nonneg N)) (norm_nonneg φ)
  set ks : ℕ := Nat.floor (τ * (s : ℝ))
  set kt : ℕ := Nat.floor (τ * (t : ℝ))
  have hkst : ks ≤ kt :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hst) hτ.le)
  have hks_le : (ks : ℝ) ≤ τ * (s : ℝ) := Nat.floor_le (mul_nonneg hτ.le s.2)
  have hks_lt : τ * (s : ℝ) < (ks : ℝ) + 1 := Nat.lt_floor_add_one _
  have hkt_le : (kt : ℝ) ≤ τ * (t : ℝ) := Nat.floor_le (mul_nonneg hτ.le t.2)
  have hkt_lt : τ * (t : ℝ) < (kt : ℝ) + 1 := Nat.lt_floor_add_one _
  have hcell (l : ℕ) :
      |(∫ r in (l : ℝ) / τ..((l + 1 : ℕ) : ℝ) / τ, f r) -
        fvGenerator θ ν₀ σ φ (empProb hN z (ω l)) / τ| ≤ δ / τ := by
    have hlt : (l : ℝ) / τ ≤ ((l + 1 : ℕ) : ℝ) / τ := by
      push_cast; exact div_le_div_of_nonneg_right (by linarith) hτ.le
    have hdiff : ((l + 1 : ℕ) : ℝ) / τ - (l : ℝ) / τ = 1 / τ := by
      rw [← sub_div]; push_cast; ring
    have hconst : (∫ _r in (l : ℝ) / τ..((l + 1 : ℕ) : ℝ) / τ,
        fvGenerator θ ν₀ σ φ (empProb hN z (ω l))) =
        fvGenerator θ ν₀ σ φ (empProb hN z (ω l)) / τ := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hdiff, one_div_mul_eq_div]
    rw [← hconst, ← intervalIntegral.integral_sub (hf_cont.intervalIntegrable _ _)
      intervalIntegrable_const]
    have hpt_ae : ∀ᵐ r ∂volume, r ∈ Set.uIoc ((l : ℝ) / τ) (((l + 1 : ℕ) : ℝ) / τ) →
        ‖f r - fvGenerator θ ν₀ σ φ (empProb hN z (ω l))‖ ≤ δ := by
      have hne_end : ∀ᵐ r ∂volume, r ≠ ((l + 1 : ℕ) : ℝ) / τ := by
        rw [ae_iff]; simp
      filter_upwards [hne_end] with r hne hr
      rw [Set.uIoc_of_le hlt] at hr
      have hr0 : 0 ≤ r := le_trans (div_nonneg (Nat.cast_nonneg l) hτ.le) hr.1.le
      have hrl : (l : ℝ) ≤ τ * r := by
        have := (div_lt_iff₀ hτ).mp hr.1; linarith
      have hru : τ * r < (l : ℝ) + 1 := by
        have hlt2 : r < ((l + 1 : ℕ) : ℝ) / τ := lt_of_le_of_ne hr.2 hne
        have := (lt_div_iff₀ hτ).mp hlt2
        push_cast at this; linarith
      have hfl : Nat.floor (τ * (r.toNNReal : ℝ)) = l := by
        rw [Real.coe_toNNReal r hr0]
        exact (Nat.floor_eq_iff (mul_nonneg hτ.le hr0)).mpr ⟨hrl, hru⟩
      rw [Real.norm_eq_abs]
      have h1 :=
        abs_fvGenerator_moranInterpPath_sub_floor_le τ hτ hN z ω hstep θ hθ ν₀ σ φ r.toNNReal
      rw [hfl] at h1
      exact h1
    have hbd_int := intervalIntegral.norm_integral_le_of_norm_le_const_ae hpt_ae
    rw [Real.norm_eq_abs, hdiff, abs_of_pos (one_div_pos.mpr hτ)] at hbd_int
    calc _ ≤ δ * (1 / τ) := hbd_int
      _ = δ / τ := by ring
  have hblock :
      |(∫ r in (ks : ℝ) / τ..(kt : ℝ) / τ, f r) -
        (∑ l ∈ Finset.Ico ks kt, fvGenerator θ ν₀ σ φ (empProb hN z (ω l))) / τ| ≤
        ((kt : ℝ) - (ks : ℝ)) * δ / τ := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
      (a := fun i : ℕ => ((ks + i : ℕ) : ℝ) / τ) (n := kt - ks)
      (fun i _ => hf_cont.intervalIntegrable _ _)
    simp only [add_zero] at hsum
    have hk_eq : ks + (kt - ks) = kt := Nat.add_sub_of_le hkst
    rw [hk_eq] at hsum
    rw [← hsum, Finset.sum_Ico_eq_sum_range, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ Finset.range (kt - ks),
            |(∫ r in ((ks + i : ℕ) : ℝ) / τ..((ks + (i + 1) : ℕ) : ℝ) / τ, f r) -
              fvGenerator θ ν₀ σ φ (empProb hN z (ω (ks + i))) / τ|
        ≤ ∑ _i ∈ Finset.range (kt - ks), (δ / τ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := hcell (ks + i)
          rwa [show ks + (i + 1) = (ks + i) + 1 by omega]
      _ = ((kt - ks : ℕ) : ℝ) * (δ / τ) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((kt : ℝ) - (ks : ℝ)) * δ / τ := by rw [Nat.cast_sub hkst]; ring
  have hsplit : (∫ r in (s : ℝ)..(t : ℝ), f r) =
      (∫ r in (s : ℝ)..(ks : ℝ) / τ, f r) + (∫ r in (ks : ℝ) / τ..(kt : ℝ) / τ, f r) +
        (∫ r in (kt : ℝ) / τ..(t : ℝ), f r) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable _ _)
      (hf_cont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable _ _)
      (hf_cont.intervalIntegrable _ _)]
  have hL : |∫ r in (s : ℝ)..(ks : ℝ) / τ, f r| ≤ G / τ := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s : ℝ))
      (b := (ks : ℝ) / τ) (C := G) (f := f) (fun r _ => hf_bd r)
    rw [Real.norm_eq_abs] at h1
    have hlen : |(ks : ℝ) / τ - (s : ℝ)| ≤ 1 / τ := by
      have heq : (ks : ℝ) / τ - (s : ℝ) = ((ks : ℝ) - τ * (s : ℝ)) / τ := by field_simp [hτ.ne']
      rw [heq, abs_div, abs_of_pos hτ, div_le_div_iff_of_pos_right hτ, abs_le]
      constructor <;> linarith
    calc _ ≤ G * |(ks : ℝ) / τ - (s : ℝ)| := h1
      _ ≤ G * (1 / τ) := mul_le_mul_of_nonneg_left hlen hG0
      _ = G / τ := by ring
  have hR : |∫ r in (kt : ℝ) / τ..(t : ℝ), f r| ≤ G / τ := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (kt : ℝ) / τ)
      (b := (t : ℝ)) (C := G) (f := f) (fun r _ => hf_bd r)
    rw [Real.norm_eq_abs] at h1
    have hlen : |(t : ℝ) - (kt : ℝ) / τ| ≤ 1 / τ := by
      have heq : (t : ℝ) - (kt : ℝ) / τ = (τ * (t : ℝ) - (kt : ℝ)) / τ := by field_simp [hτ.ne']
      rw [heq, abs_div, abs_of_pos hτ, div_le_div_iff_of_pos_right hτ, abs_le]
      constructor <;> linarith
    calc _ ≤ G * |(t : ℝ) - (kt : ℝ) / τ| := h1
      _ ≤ G * (1 / τ) := mul_le_mul_of_nonneg_left hlen hG0
      _ = G / τ := by ring
  have hktks : ((kt : ℝ) - (ks : ℝ)) / τ ≤ ((t : ℝ) - (s : ℝ)) + 1 / τ := by
    rw [div_le_iff₀ hτ]
    have : (((t : ℝ) - (s : ℝ)) + 1 / τ) * τ = τ * (t : ℝ) - τ * (s : ℝ) + 1 := by
      field_simp [hτ.ne']
    linarith
  rw [hsplit]
  have hrew : (∫ r in (s : ℝ)..(ks : ℝ) / τ, f r) + (∫ r in (ks : ℝ) / τ..(kt : ℝ) / τ, f r) +
      (∫ r in (kt : ℝ) / τ..(t : ℝ), f r) -
      (∑ l ∈ Finset.Ico ks kt, fvGenerator θ ν₀ σ φ (empProb hN z (ω l))) / τ =
      (∫ r in (s : ℝ)..(ks : ℝ) / τ, f r) +
        ((∫ r in (ks : ℝ) / τ..(kt : ℝ) / τ, f r) -
          (∑ l ∈ Finset.Ico ks kt, fvGenerator θ ν₀ σ φ (empProb hN z (ω l))) / τ) +
      (∫ r in (kt : ℝ) / τ..(t : ℝ), f r) := by ring
  rw [hrew]
  calc _ ≤ |∫ r in (s : ℝ)..(ks : ℝ) / τ, f r| +
          |(∫ r in (ks : ℝ) / τ..(kt : ℝ) / τ, f r) -
            (∑ l ∈ Finset.Ico ks kt, fvGenerator θ ν₀ σ φ (empProb hN z (ω l))) / τ| +
          |∫ r in (kt : ℝ) / τ..(t : ℝ), f r| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ G / τ + ((kt : ℝ) - (ks : ℝ)) * δ / τ + G / τ := add_le_add (add_le_add hL hblock) hR
    _ = ((kt : ℝ) - (ks : ℝ)) / τ * δ + 2 * G / τ := by ring
    _ ≤ (((t : ℝ) - (s : ℝ)) + 1 / τ) * δ + 2 * G / τ :=
        add_le_add (mul_le_mul_of_nonneg_right hktks hδ0) le_rfl

/-- Source: ethier_kurtz1986, ch. 10, sec. 4; ruggiero_walker2009_fertility, sec. 1, p. 708. -/
noncomputable def fvMartingaleTest (θ : ℝ) (ν₀ : ProbabilityMeasure E) (σ : C(E × E, ℝ))
    {k : ℕ} (u : Fin k → ℝ≥0) (H : C(Fin k → ProbabilityMeasure E, ℝ)) (s t : ℝ≥0) (hst : s ≤ t)
    {m : ℕ} (φ : C(Fin m → E, ℝ)) : C(ℝ≥0, ProbabilityMeasure E) →ᵇ ℝ :=
  let K : ℝ := ((m : ℝ) * m + |θ| * m + 2 * m * ‖σ‖) * ‖φ‖
  have hK0 : 0 ≤ K :=
    mul_nonneg (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg m))
      (mul_nonneg (abs_nonneg θ) (Nat.cast_nonneg m)))
      (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg m)) (norm_nonneg σ)))
      (norm_nonneg φ)
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun w => H (fun j => w (u j)) *
      (cylEval φ (w t) - cylEval φ (w s) -
        ∫ r in (s : ℝ)..(t : ℝ), fvGenerator θ ν₀ σ φ (w r.toNNReal)))
    (by
      have h1 : Continuous (fun w : C(ℝ≥0, ProbabilityMeasure E) => H (fun j => w (u j))) :=
        H.continuous.comp (continuous_pi fun j => continuous_eval_const (u j))
      have h2 : Continuous (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
          cylEval φ (w t) - cylEval φ (w s)) :=
        ((continuous_cylEval φ).comp (continuous_eval_const t)).sub
          ((continuous_cylEval φ).comp (continuous_eval_const s))
      have h3 : Continuous (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
          ∫ r in (s : ℝ)..(t : ℝ), fvGenerator θ ν₀ σ φ (w r.toNNReal)) := by
        have hIcc : Continuous (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
            ∫ r in Set.Ioc (s : ℝ) (t : ℝ), fvGenerator θ ν₀ σ φ (w r.toNNReal)) := by
          refine continuous_of_dominated (bound := fun _ : ℝ => K) ?_ ?_ (integrable_const K) ?_
          · intro w
            exact ((continuous_fvGenerator θ ν₀ σ φ).comp
              (w.continuous.comp continuous_real_toNNReal)).aestronglyMeasurable
          · intro w
            exact Eventually.of_forall fun r => by
              rw [Real.norm_eq_abs]; exact abs_fvGenerator_le θ ν₀ σ φ _
          · exact Eventually.of_forall fun r =>
              (continuous_fvGenerator θ ν₀ σ φ).comp (continuous_eval_const r.toNNReal)
        simpa [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst)] using hIcc
      exact h1.mul (h2.sub h3))
    (‖H‖ * (2 * ‖φ‖ + K * ((t : ℝ) - (s : ℝ))))
    (fun w => by
      rw [Real.norm_eq_abs, abs_mul]
      have hH : |H (fun j => w (u j))| ≤ ‖H‖ := by
        rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm H _
      have hφt : |cylEval φ (w t)| ≤ ‖φ‖ :=
        abs_cylEval_le (norm_nonneg φ) (fun x => by
          rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm φ x) _
      have hφs : |cylEval φ (w s)| ≤ ‖φ‖ :=
        abs_cylEval_le (norm_nonneg φ) (fun x => by
          rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm φ x) _
      have hint : |∫ r in (s : ℝ)..(t : ℝ), fvGenerator θ ν₀ σ φ (w r.toNNReal)| ≤
          K * ((t : ℝ) - (s : ℝ)) := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s : ℝ)) (b := (t : ℝ))
          (C := K) (f := fun r => fvGenerator θ ν₀ σ φ (w r.toNNReal)) (fun r _ => by
            rw [Real.norm_eq_abs]; exact abs_fvGenerator_le θ ν₀ σ φ _)
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))] at h1
        exact h1
      have hM : |cylEval φ (w t) - cylEval φ (w s) -
          ∫ r in (s : ℝ)..(t : ℝ), fvGenerator θ ν₀ σ φ (w r.toNNReal)| ≤
          2 * ‖φ‖ + K * ((t : ℝ) - (s : ℝ)) := by
        calc _ ≤ |cylEval φ (w t) - cylEval φ (w s)| +
                |∫ r in (s : ℝ)..(t : ℝ), fvGenerator θ ν₀ σ φ (w r.toNNReal)| := abs_sub _ _
          _ ≤ (|cylEval φ (w t)| + |cylEval φ (w s)|) + K * ((t : ℝ) - (s : ℝ)) :=
              add_le_add (abs_sub _ _) hint
          _ ≤ (‖φ‖ + ‖φ‖) + K * ((t : ℝ) - (s : ℝ)) := add_le_add (add_le_add hφt hφs) le_rfl
          _ = 2 * ‖φ‖ + K * ((t : ℝ) - (s : ℝ)) := by ring
      exact mul_le_mul hH hM (abs_nonneg _) (norm_nonneg H))

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem forall_integral_mul_eq_zero_of_prod_cylEval
    {Q : Measure C(ℝ≥0, ProbabilityMeasure E)} [IsFiniteMeasure Q]
    {k : ℕ} (u : Fin k → ℝ≥0) {M : C(ℝ≥0, ProbabilityMeasure E) → ℝ}
    (hMc : Continuous M) {B : ℝ} (hB0 : 0 ≤ B) (hMb : ∀ w, |M w| ≤ B)
    (hprod : ∀ (d : Fin k → ℕ) (ψ : ∀ j : Fin k, C(Fin (d j) → E, ℝ)),
      (∫ w, (∏ j : Fin k, cylEval (ψ j) (w (u j))) * M w ∂Q) = 0) :
    ∀ (H : C(Fin k → ProbabilityMeasure E, ℝ)),
      (∫ w, H (fun j => w (u j)) * M w ∂Q) = 0 := by
  let : BorelSpace (ProbabilityMeasure E) := probabilityMeasure_borelSpace
  let S : Set C(Fin k → ProbabilityMeasure E, ℝ) :=
    { H | ∃ (d : Fin k → ℕ) (ψ : ∀ j : Fin k, C(Fin (d j) → E, ℝ)),
        ∀ z, H z = ∏ j : Fin k, cylEval (ψ j) (z j) }
  have h1S : (1 : C(Fin k → ProbabilityMeasure E, ℝ)) ∈ S := by
    refine ⟨fun _ => 0, fun _ => ContinuousMap.const (Fin 0 → E) 1, fun z => ?_⟩
    simp [cylEval]
  have hmulS : ∀ H₁ ∈ S, ∀ H₂ ∈ S, H₁ * H₂ ∈ S := by
    rintro H₁ ⟨d₁, ψ₁, h1⟩ H₂ ⟨d₂, ψ₂, h2⟩
    refine ⟨fun j => d₁ j + d₂ j, fun j => tensorCyl (ψ₁ j) (ψ₂ j), fun z => ?_⟩
    change H₁ z * H₂ z = _
    rw [h1 z, h2 z, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => (cylEval_tensorCyl _ _ _).symm
  let A : Subalgebra ℝ C(Fin k → ProbabilityMeasure E, ℝ) :=
    { carrier := (Submodule.span ℝ S : Set C(Fin k → ProbabilityMeasure E, ℝ))
      mul_mem' := fun {f g} hf hg => by
        change f ∈ Submodule.span ℝ S at hf
        change g ∈ Submodule.span ℝ S at hg
        induction hf using Submodule.span_induction with
        | mem x hx =>
          induction hg using Submodule.span_induction with
          | mem y hy => exact Submodule.subset_span (hmulS x hx y hy)
          | zero => simp
          | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
          | smul c y _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
        | zero => simp
        | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
        | smul c x _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih
      one_mem' := Submodule.subset_span h1S
      add_mem' := fun hf hg => Submodule.add_mem _ hf hg
      zero_mem' := Submodule.zero_mem _
      algebraMap_mem' := fun r => by
        have : algebraMap ℝ C(Fin k → ProbabilityMeasure E, ℝ) r =
            r • (1 : C(Fin k → ProbabilityMeasure E, ℝ)) := by ext z; simp
        rw [this]
        exact Submodule.smul_mem _ r (Submodule.subset_span h1S) }
  have hsep : A.SeparatesPoints := by
    intro z₁ z₂ hne
    have hex : ∃ j : Fin k, z₁ j ≠ z₂ j := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    have hfin_ne : (z₁ j₀).toFiniteMeasure ≠ (z₂ j₀).toFiniteMeasure :=
      fun h => hj₀ ((ProbabilityMeasure.toFiniteMeasure_isEmbedding E).injective h)
    have hex_f : ∃ f : E →ᵇ ℝ,
        (∫ x, f x ∂(z₁ j₀ : Measure E)) ≠ ∫ x, f x ∂(z₂ j₀ : Measure E) := by
      by_contra hall; push Not at hall
      exact hfin_ne (FiniteMeasure.ext_of_forall_integral_eq hall)
    obtain ⟨f, hf⟩ := hex_f
    classical
    let d : Fin k → ℕ := fun j => if j = j₀ then 1 else 0
    let ψ : ∀ j : Fin k, C(Fin (d j) → E, ℝ) := fun j =>
      if h : j = j₀ then
        ⟨fun x => f (x ⟨0, by simp [d, h]⟩), f.continuous.comp (continuous_apply _)⟩
      else ContinuousMap.const _ 1
    let G : C(Fin k → ProbabilityMeasure E, ℝ) :=
      ⟨fun z => ∏ j : Fin k, cylEval (ψ j) (z j),
        continuous_finsetProd _ fun j _ => (continuous_cylEval (ψ j)).comp (continuous_apply j)⟩
    have hGS : G ∈ S := ⟨d, ψ, fun _ => rfl⟩
    have hGval (z : Fin k → ProbabilityMeasure E) : G z = ∫ x, f x ∂(z j₀ : Measure E) := by
      change (∏ j : Fin k, cylEval (ψ j) (z j)) = _
      rw [Finset.prod_eq_single j₀]
      · simp only [ψ, ↓reduceDIte, cylEval]
        let e1 : (Fin (d j₀) → E) ≃ᵐ E :=
          { toFun := fun x => x ⟨0, by simp [d]⟩
            invFun := fun y _ => y
            left_inv := fun x => by
              funext i
              have hi : i.1 = 0 := by have := i.2; simp [d] at this; omega
              exact congrArg x (Fin.ext hi.symm)
            right_inv := fun _ => rfl
            measurable_toFun := measurable_pi_apply _
            measurable_invFun := Measurable.of_eval fun _ => measurable_id }
        have hmp1 : MeasurePreserving e1 (Measure.pi fun _ : Fin (d j₀) => (z j₀ : Measure E))
            (z j₀ : Measure E) := by
          refine ⟨e1.measurable, ?_⟩
          have hsym : (z j₀ : Measure E).map e1.symm =
              Measure.pi fun _ : Fin (d j₀) => (z j₀ : Measure E) := by
            symm; refine Measure.pi_eq fun t ht => ?_
            have hpre : e1.symm ⁻¹' Set.univ.pi t = t ⟨0, by simp [d]⟩ := by
              ext y; simp only [Set.mem_preimage, Set.mem_univ_pi, e1]
              constructor
              · intro h; exact h ⟨0, by simp [d]⟩
              · intro h i
                have hi : i = ⟨0, by simp [d]⟩ := Fin.ext (by have := i.2; simp [d] at this; omega)
                rwa [hi]
            rw [Measure.map_apply e1.symm.measurable (MeasurableSet.univ_pi ht), hpre]
            rw [Finset.prod_eq_single (⟨0, by simp [d]⟩ : Fin (d j₀))]
            · intro i _ hne
              exfalso; apply hne; exact Fin.ext (by have := i.2; simp [d] at this; omega)
            · intro h; exact absurd (Finset.mem_univ _) h
          calc (Measure.pi fun _ : Fin (d j₀) => (z j₀ : Measure E)).map e1
              = ((z j₀ : Measure E).map e1.symm).map e1 := by rw [hsym]
            _ = (z j₀ : Measure E).map (e1 ∘ e1.symm) :=
                Measure.map_map e1.measurable e1.symm.measurable
            _ = (z j₀ : Measure E) := by simp [Function.comp_def]
        exact hmp1.integral_comp' (g := fun y => f y)
      · intro j _ hne; simp [ψ, hne, cylEval]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    refine ⟨G, ⟨G, Submodule.subset_span hGS, rfl⟩, ?_⟩
    rw [hGval z₁, hGval z₂]; exact hf
  have hA_dense : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hInt (H : C(Fin k → ProbabilityMeasure E, ℝ)) :
      Integrable (fun w : C(ℝ≥0, ProbabilityMeasure E) => H (fun j => w (u j)) * M w) Q :=
    (integrable_const (‖H‖ * B)).mono'
      ((H.continuous.comp (continuous_pi fun j => continuous_eval_const (u j))).mul
        hMc).aestronglyMeasurable
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (by rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm H _)
          (hMb w) (abs_nonneg _) (norm_nonneg H))
  have hA_zero : ∀ G ∈ A, (∫ w, G (fun j => w (u j)) * M w ∂Q) = 0 := by
    intro G hG
    change G ∈ Submodule.span ℝ S at hG
    induction hG using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨d, ψ, hψ⟩ := hx
      simp_rw [hψ]
      exact hprod d ψ
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      have hfun : (fun w : C(ℝ≥0, ProbabilityMeasure E) => (x₁ + x₂) (fun j => w (u j)) * M w) =
          fun w => x₁ (fun j => w (u j)) * M w + x₂ (fun j => w (u j)) * M w := by
        funext w; change (x₁ _ + x₂ _) * M w = _; ring
      rw [hfun, integral_add (hInt x₁) (hInt x₂), ih₁, ih₂, add_zero]
    | smul c x _ ih =>
      have hfun : (fun w : C(ℝ≥0, ProbabilityMeasure E) => (c • x) (fun j => w (u j)) * M w) =
          fun w => c * (x (fun j => w (u j)) * M w) := by
        funext w; change (c * x _) * M w = _; ring
      rw [hfun, integral_const_mul, ih, mul_zero]
  intro H
  have hclose : ∀ ε > 0, |∫ w, H (fun j => w (u j)) * M w ∂Q| ≤ Q.real univ * (ε * B) := by
    intro ε hε
    have hmem : H ∈ closure (A : Set C(Fin k → ProbabilityMeasure E, ℝ)) := by
      change H ∈ A.topologicalClosure; rw [hA_dense]; trivial
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨G, hGA, hGd⟩ := hmem ε hε
    have hsub : (∫ w, H (fun j => w (u j)) * M w ∂Q) =
        ∫ w, (H (fun j => w (u j)) - G (fun j => w (u j))) * M w ∂Q := by
      have h1 : (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
            (H (fun j => w (u j)) - G (fun j => w (u j))) * M w) =
          fun w => H (fun j => w (u j)) * M w - G (fun j => w (u j)) * M w := by
        funext w; ring
      rw [h1, integral_sub (hInt H) (hInt G), hA_zero G hGA, sub_zero]
    have hInt_diff :
        Integrable (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
          (H (fun j => w (u j)) - G (fun j => w (u j))) * M w) Q :=
      ((hInt H).sub (hInt G)).congr (Eventually.of_forall fun w => by
        change H (fun j => w (u j)) * M w - G (fun j => w (u j)) * M w = _
        ring)
    rw [hsub]
    calc |∫ w, (H (fun j => w (u j)) - G (fun j => w (u j))) * M w ∂Q|
        ≤ ∫ w, |(H (fun j => w (u j)) - G (fun j => w (u j))) * M w| ∂Q :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _, ε * B ∂Q := by
          refine integral_mono hInt_diff.abs (integrable_const _) fun w => ?_
          rw [abs_mul]
          have h1 : dist (H (fun j => w (u j))) (G (fun j => w (u j))) ≤ dist H G :=
            ContinuousMap.dist_apply_le_dist _
          rw [Real.dist_eq] at h1
          exact mul_le_mul (h1.trans hGd.le) (hMb w) (abs_nonneg _) hε.le
      _ = Q.real univ * (ε * B) := by simp [smul_eq_mul]
  by_contra hne
  have hpos : 0 < |∫ w, H (fun j => w (u j)) * M w ∂Q| := abs_pos.mpr hne
  have hQB0 : 0 ≤ Q.real univ * B := mul_nonneg ENNReal.toReal_nonneg hB0
  have hden : 0 < 2 * (Q.real univ * B + 1) :=
    mul_pos two_pos (add_pos_of_nonneg_of_pos hQB0 one_pos)
  have h1 := hclose (|∫ w, H (fun j => w (u j)) * M w ∂Q| / (2 * (Q.real univ * B + 1)))
    (div_pos hpos hden)
  have h2 :
      Q.real univ * (|∫ w, H (fun j => w (u j)) * M w ∂Q| / (2 * (Q.real univ * B + 1)) * B) =
      (Q.real univ * B) *
        (|∫ w, H (fun j => w (u j)) * M w ∂Q| / (2 * (Q.real univ * B + 1))) := by
    ring
  rw [h2, mul_div_assoc', le_div_iff₀ hden] at h1
  nlinarith

omit [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E] in
/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem abs_finset_prod_sub_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b R δ : ι → ℝ)
    (ha : ∀ j ∈ s, |a j| ≤ R j) (hb : ∀ j ∈ s, |b j| ≤ R j)
    (hd : ∀ j ∈ s, |a j - b j| ≤ δ j) :
    |∏ j ∈ s, a j - ∏ j ∈ s, b j| ≤ ∑ j ∈ s, δ j * ∏ i ∈ s.erase j, R i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j₀ s hj₀ ih =>
    have ha' : ∀ j ∈ s, |a j| ≤ R j := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hb' : ∀ j ∈ s, |b j| ≤ R j := fun j hj => hb j (Finset.mem_insert_of_mem hj)
    have hd' : ∀ j ∈ s, |a j - b j| ≤ δ j := fun j hj => hd j (Finset.mem_insert_of_mem hj)
    have hRnn : ∀ j ∈ s, 0 ≤ R j := fun j hj => le_trans (abs_nonneg _) (ha' j hj)
    have hR0 : 0 ≤ R j₀ := le_trans (abs_nonneg _) (ha j₀ (Finset.mem_insert_self _ _))
    rw [Finset.prod_insert hj₀, Finset.prod_insert hj₀, Finset.sum_insert hj₀,
      Finset.erase_insert hj₀]
    have hrew : a j₀ * ∏ x ∈ s, a x - b j₀ * ∏ x ∈ s, b x =
        (a j₀ - b j₀) * ∏ x ∈ s, a x + b j₀ * (∏ x ∈ s, a x - ∏ x ∈ s, b x) := by ring
    rw [hrew]
    have h1 : |(a j₀ - b j₀) * ∏ x ∈ s, a x| ≤ δ j₀ * ∏ x ∈ s, R x := by
      rw [abs_mul, Finset.abs_prod]
      exact mul_le_mul (hd j₀ (Finset.mem_insert_self _ _))
        (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) ha')
        (Finset.prod_nonneg fun _ _ => abs_nonneg _)
        (le_trans (abs_nonneg _) (hd j₀ (Finset.mem_insert_self _ _)))
    have h2 : |b j₀ * (∏ x ∈ s, a x - ∏ x ∈ s, b x)| ≤
        ∑ j ∈ s, δ j * ∏ i ∈ (insert j₀ s).erase j, R i := by
      rw [abs_mul]
      calc |b j₀| * |∏ x ∈ s, a x - ∏ x ∈ s, b x|
          ≤ R j₀ * ∑ j ∈ s, δ j * ∏ i ∈ s.erase j, R i :=
            mul_le_mul (hb j₀ (Finset.mem_insert_self _ _)) (ih ha' hb' hd') (abs_nonneg _) hR0
        _ = ∑ j ∈ s, δ j * ∏ i ∈ (insert j₀ s).erase j, R i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne : j₀ ≠ j := fun h => hj₀ (h ▸ hj)
            rw [Finset.erase_insert_of_ne hne,
              Finset.prod_insert (fun h => hj₀ (Finset.mem_of_mem_erase h))]
            ring
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Source: ethier_kurtz1986, ch. 10, sec. 4; ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem fvPathLaw_exists_uniform {θ : ℝ} (hθ : 0 ≤ θ) (ν₀ : ProbabilityMeasure E)
    {σ : C(E × E, ℝ)} (hσ : ∀ p, 0 ≤ σ p) :
    ∃ M_tight : Set (ProbabilityMeasure C(ℝ≥0, ProbabilityMeasure E)),
      IsCompact M_tight ∧
      ∀ μ₀ : ProbabilityMeasure E,
        ∃ P : ProbabilityMeasure C(ℝ≥0, ProbabilityMeasure E),
          P ∈ M_tight ∧ IsFVPathLaw θ ν₀ σ (Measure.dirac μ₀) (P : Measure _) := by
  classical
  let : BorelSpace (ProbabilityMeasure E) := probabilityMeasure_borelSpace
  let : SecondCountableTopology (ProbabilityMeasure E) :=
    probabilityMeasure_secondCountableTopology
  have : Nonempty E := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hu := measure_univ (μ := (ν₀ : Measure E))
    rw [Set.eq_empty_of_isEmpty Set.univ, measure_empty] at hu
    exact zero_ne_one hu
  -- Build a single sequence of finite-type Moran approximations independent of `μ₀`.
  have hinv_succ : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have hfun : (fun n : ℕ => ((n : ℝ) + 1)⁻¹) =
        (fun r : ℝ => r⁻¹) ∘ (Nat.cast : ℕ → ℝ) ∘ (fun n : ℕ => n + 1) := by
      funext n; simp [Function.comp_def]
    rw [hfun]
    exact (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).comp
      (tendsto_add_atTop_nat 1)
  let ε : ℕ → ℝ := fun n => 1 / (2 * ((n : ℝ) + 1))
  have hε_pos (n : ℕ) : 0 < ε n :=
    one_div_pos.mpr (mul_pos two_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) one_pos))
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have hrew : ε = fun n : ℕ => (1 / 2 : ℝ) * ((n : ℝ) + 1)⁻¹ := by
      funext n; simp [ε]; ring
    rw [hrew]; simpa using hinv_succ.const_mul (1 / 2 : ℝ)
  have hcov (n : ℕ) := exists_measurable_metric_cover (E := E) (hε_pos n)
  choose K hK z cell hcell_m hcell_dist using hcov
  let q (n : ℕ) (r : Fin (K n)) : ℝ := (ν₀ : Measure E).real (cell n ⁻¹' {r})
  have hq0 (n : ℕ) (r : Fin (K n)) : 0 ≤ q n r := ENNReal.toReal_nonneg
  have hq1 (n : ℕ) : ∑ r : Fin (K n), q n r = 1 := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (K n)))
        (fun r => cell n ⁻¹' {r}) := by
      intro r₁ _ r₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x h1 h2; exact hne (h1.symm.trans h2)
    have hm (r : Fin (K n)) : MeasurableSet (cell n ⁻¹' {r}) :=
      hcell_m n (MeasurableSet.singleton r)
    have hunion : (⋃ r ∈ (Finset.univ : Finset (Fin (K n))), cell n ⁻¹' {r}) = Set.univ := by
      ext x; simp
    have hsum := measureReal_biUnion_finset hdisj (fun r _ => hm r) (μ := (ν₀ : Measure E))
    rw [hunion] at hsum
    simpa [q, Measure.real] using hsum.symm
  let N (n : ℕ) : ℕ := max (Nat.ceil (θ + 2 * (‖σ‖ + 1)) + 4) (K n * (n + 1))
  have hN (n : ℕ) : 0 < N n := by
    have : 4 ≤ N n := le_trans (by omega) (le_max_left _ _)
    omega
  have hKN (n : ℕ) : K n ≤ N n := by
    have h1 : K n ≤ K n * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
    exact le_trans h1 (le_max_right _ _)
  have hN_ge_succ (n : ℕ) : n + 1 ≤ N n := by
    have h1 : n + 1 ≤ K n * (n + 1) := Nat.le_mul_of_pos_left _ (hK n)
    exact le_trans h1 (le_max_right _ _)
  have hprob (n : ℕ) : (θ + 2 * (‖σ‖ + 1)) / (N n : ℝ) ≤ 1 := by
    have hNpos : (0 : ℝ) < N n := Nat.cast_pos.mpr (hN n)
    rw [div_le_one hNpos]
    have h1 : θ + 2 * (‖σ‖ + 1) ≤ (Nat.ceil (θ + 2 * (‖σ‖ + 1)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (θ + 2 * (‖σ‖ + 1)) : ℝ) ≤ (N n : ℝ) := by
      exact_mod_cast le_trans (by omega : Nat.ceil (θ + 2 * (‖σ‖ + 1)) ≤
        Nat.ceil (θ + 2 * (‖σ‖ + 1)) + 4) (le_max_left _ _)
    exact h1.trans h2
  let τ (n : ℕ) : ℝ := (N n : ℝ) ^ 2 / 2
  have hτ (n : ℕ) : 0 < τ n := div_pos (pow_pos (Nat.cast_pos.mpr (hN n)) 2) two_pos
  have hN_atTop : Tendsto (fun n : ℕ => (N n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by exact_mod_cast le_trans (Nat.le_succ n) (hN_ge_succ n))
      tendsto_natCast_atTop_atTop
  have hτ_atTop : Tendsto τ atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => (N n : ℝ) / 2) atTop atTop :=
      hN_atTop.atTop_div_const two_pos
    refine tendsto_atTop_mono (fun n => ?_) h1
    have hge1 : (1 : ℝ) ≤ (N n : ℝ) := by exact_mod_cast hN n
    dsimp only [τ]
    have : (N n : ℝ) ≤ (N n : ℝ) ^ 2 := by nlinarith
    linarith
  have hinvN_zero : Tendsto (fun n : ℕ => ((N n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hN_atTop
  have hinvτ_zero : Tendsto (fun n : ℕ => (τ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hτ_atTop
  let C (n : ℕ) := moranChain (hN n) (z n) (q n) (hq0 n) (hq1 n) θ hθ σ hσ (hprob n)
  -- Step 1: Uniform Prokhorov compact set `M_tight` via `exists_unitModulus_of_drift`.
  obtain ⟨g, hg01, hginj⟩ := exists_separating_unit_seq (E := E)
  let u_tight : ℕ → ℝ≥0 := fun j =>
    ⟨1 / ((j : ℝ) + 1), div_nonneg zero_le_one (add_nonneg (Nat.cast_nonneg j) zero_le_one)⟩
  have hu_pos (j : ℕ) : (0 : ℝ≥0) < u_tight j := by
    change (0 : ℝ) < 1 / ((j : ℝ) + 1)
    exact one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) one_pos)
  have hu_lim : Tendsto u_tight atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    change Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0)
    simpa [one_div] using hinv_succ
  have hK_exist (j : ℕ) :
      ∃ Kset : Set C(ℝ≥0, ProbabilityMeasure E), IsCompact Kset ∧
        ∀ (n : ℕ) (x : Fin (N n) → Fin (K n)),
          ((C n).pathLaw x).map (moranInterpPath (τ n) (hτ n) (hN n) (z n)) Ksetᶜ ≤
            (u_tight j : ℝ≥0∞) := by
    have hη_ne : (u_tight j : ℝ≥0∞) ≠ 0 := by exact_mod_cast (hu_pos j).ne'
    obtain ⟨ρ, hρ_pos, hρ_sum⟩ := ENNReal.exists_pos_sum_of_countable hη_ne ℕ
    have hδ_exist (r : ℕ) :
        ∃ δr : ℕ → ℝ, (∀ i, 0 < δr i) ∧ ∀ (n : ℕ) (x : Fin (N n) → Fin (K n)),
          (C n).pathLaw x {ω | ¬ Rhone.Analysis.UnitModulus δr
            (Rhone.Diffusion.rescaledPath (τ n) fun l =>
              ∫ y, g r y ∂(empProb (hN n) (z n) (ω l) : Measure E))} ≤ (ρ r : ℝ≥0∞) := by
      let y_r (n : ℕ) (w : Fin (N n) → Fin (K n)) : ℝ :=
        ∫ y, g r y ∂(empProb (hN n) (z n) w : Measure E)
      have hy01 (n : ℕ) (w : Fin (N n) → Fin (K n)) : y_r n w ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp only [y_r]
        have hI : Integrable (g r) (empProb (hN n) (z n) w : Measure E) :=
          (g r).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        constructor
        · exact integral_nonneg fun y => (hg01 r y).1
        · calc ∫ y, g r y ∂(empProb (hN n) (z n) w : Measure E)
              ≤ ∫ _, (1 : ℝ) ∂(empProb (hN n) (z n) w : Measure E) :=
                integral_mono hI (integrable_const 1) fun y => (hg01 r y).2
            _ = 1 := by simp
      let c_drift : ℝ := max (θ / 2 + (‖σ‖ + 1)) (1 / 2)
      let e_seq (n : ℕ) : ℝ := (1 / 2 : ℝ) / (N n : ℝ) ^ 2
      have he_lim : Tendsto e_seq atTop (𝓝 0) := by
        have hsq : Tendsto (fun n : ℕ => ((N n : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
          simpa using hinvN_zero.pow 2
        have hrew : e_seq = fun n => (1 / 2 : ℝ) * ((N n : ℝ)⁻¹) ^ 2 := by
          funext n; simp [e_seq, div_eq_mul_inv, inv_pow]
        rw [hrew]; simpa using hsq.const_mul (1 / 2 : ℝ)
      exact Rhone.Diffusion.exists_unitModulus_of_drift C y_r τ hy01 hτ_atTop c_drift e_seq
        (Eventually.of_forall fun n x =>
          (moranChain_drift_bounds (hN n) (z n) (q n) (hq0 n) (hq1 n) θ hθ σ hσ (hprob n)
            (g r) (hg01 r) x).1.trans (div_le_div_of_nonneg_right (le_max_left _ _) (hτ n).le))
        (Eventually.of_forall fun n x =>
          (moranChain_drift_bounds (hN n) (z n) (q n) (hq0 n) (hq1 n) θ hθ σ hσ (hprob n)
            (g r) (hg01 r) x).2.1.trans (div_le_div_of_nonneg_right (le_max_right _ _) (hτ n).le))
        (Eventually.of_forall fun n x =>
          (moranChain_drift_bounds (hN n) (z n) (q n) (hq0 n) (hq1 n) θ hθ σ hσ (hprob n)
            (g r) (hg01 r) x).2.2)
        he_lim (by exact_mod_cast (hρ_pos r).ne')
    choose δ hδ_pos hδ_bd using hδ_exist
    let Kset : Set C(ℝ≥0, ProbabilityMeasure E) :=
      { w : C(ℝ≥0, ProbabilityMeasure E) |
        ∀ r : ℕ, (⟨fun t => ∫ y, g r y ∂(w t : Measure E),
          (continuous_integral_continuousMap (g r)).comp w.continuous⟩ : C(ℝ≥0, ℝ)) ∈
          Rhone.Analysis.unitModulusSet (δ r) }
    have hKcomp : IsCompact Kset := isCompact_preimage_unitModulusSet g hginj δ hδ_pos
    refine ⟨Kset, hKcomp, fun n x => ?_⟩
    have hm_path := measurable_moranInterpPath (τ n) (hτ n) (hN n) (z n)
    rw [Measure.map_apply hm_path hKcomp.isClosed.measurableSet.compl]
    have hsub : moranInterpPath (τ n) (hτ n) (hN n) (z n) ⁻¹' Ksetᶜ ⊆
        ⋃ r : ℕ, {ω | ¬ Rhone.Analysis.UnitModulus (δ r)
          (Rhone.Diffusion.rescaledPath (τ n) fun l =>
            ∫ y, g r y ∂(empProb (hN n) (z n) (ω l) : Measure E))} := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_compl_iff, Kset, Set.mem_ofPred_eq, not_forall] at hω
      obtain ⟨r, hr⟩ := hω
      refine Set.mem_iUnion.mpr ⟨r, ?_⟩
      have heq : (⟨fun t => ∫ y, g r y ∂(moranInterpPath (τ n) (hτ n) (hN n) (z n) ω t : Measure E),
            (continuous_integral_continuousMap (g r)).comp
              (moranInterpPath (τ n) (hτ n) (hN n) (z n) ω).continuous⟩ : C(ℝ≥0, ℝ)) =
          Rhone.Diffusion.rescaledPath (τ n) fun l =>
            ∫ y, g r y ∂(empProb (hN n) (z n) (ω l) : Measure E) := by
        ext t; exact moranInterpPath_integral (τ n) (hτ n) (hN n) (z n) ω (g r) t
      rw [heq] at hr
      exact hr
    calc (C n).pathLaw x (moranInterpPath (τ n) (hτ n) (hN n) (z n) ⁻¹' Ksetᶜ)
        ≤ ∑' r : ℕ, (C n).pathLaw x {ω | ¬ Rhone.Analysis.UnitModulus (δ r)
            (Rhone.Diffusion.rescaledPath (τ n) fun l =>
              ∫ y, g r y ∂(empProb (hN n) (z n) (ω l) : Measure E))} :=
          (measure_mono hsub).trans (measure_iUnion_le _)
      _ ≤ ∑' r : ℕ, (ρ r : ℝ≥0∞) := ENNReal.tsum_le_tsum fun r => hδ_bd r n x
      _ ≤ (u_tight j : ℝ≥0∞) := hρ_sum.le
  choose Kset hKset_comp hKset_bd using hK_exist
  let Kmono : ℕ → Set C(ℝ≥0, ProbabilityMeasure E) := fun j => ⋃ i ∈ Set.Iic j, Kset i
  have hKmono_comp (j : ℕ) : IsCompact (Kmono j) :=
    (Set.finite_Iic j).isCompact_biUnion fun i _ => hKset_comp i
  have hKmono_mono : Monotone Kmono := fun a b hab =>
    Set.biUnion_subset_biUnion_left fun i hi => Set.mem_Iic.mpr (le_trans hi hab)
  let M_tight : Set (ProbabilityMeasure C(ℝ≥0, ProbabilityMeasure E)) :=
    { P | ∀ j : ℕ, P (Kmono j)ᶜ ≤ u_tight j }
  have hM_compact : IsCompact M_tight :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le hu_lim hKmono_comp
      (Or.inr hKmono_mono)
  refine ⟨M_tight, hM_compact, fun μ₀ => ?_⟩
  -- Step 2: Round initial state `μ₀` to `x₀ n : Fin (N n) → Fin (K n)`.
  let p₀ (n : ℕ) (r : Fin (K n)) : ℝ := (μ₀ : Measure E).real (cell n ⁻¹' {r})
  have hp₀0 (n : ℕ) (r : Fin (K n)) : 0 ≤ p₀ n r := ENNReal.toReal_nonneg
  have hp₀1 (n : ℕ) : ∑ r : Fin (K n), p₀ n r = 1 := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (K n)))
        (fun r => cell n ⁻¹' {r}) := by
      intro r₁ _ r₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x h1 h2; exact hne (h1.symm.trans h2)
    have hunion : (⋃ r ∈ (Finset.univ : Finset (Fin (K n))), cell n ⁻¹' {r}) = Set.univ := by
      ext x; simp
    have hsum := measureReal_biUnion_finset hdisj
      (fun r _ => hcell_m n (MeasurableSet.singleton r)) (μ := (μ₀ : Measure E))
    rw [hunion] at hsum
    simpa [p₀, Measure.real] using hsum.symm
  have hx₀_ex (n : ℕ) := exists_roundInitialState (hK n) (hKN n) (p₀ n) (hp₀0 n) (hp₀1 n)
  choose x₀ hx₀_bd using hx₀_ex
  -- Cell discretization error for any continuous function on `E`.
  have hcell_int (n : ℕ) (ρ : ProbabilityMeasure E) (f : C(E, ℝ)) {η : ℝ}
      (hfη : ∀ x y, dist x y < ε n → |f x - f y| ≤ η) :
      |(∑ r : Fin (K n), (ρ : Measure E).real (cell n ⁻¹' {r}) * f (z n r)) -
        ∫ y, f y ∂(ρ : Measure E)| ≤ η := by
    have hcell_sum :
        (∑ r : Fin (K n), (ρ : Measure E).real (cell n ⁻¹' {r}) * f (z n r)) =
          ∫ y, f (z n (cell n y)) ∂(ρ : Measure E) := by
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (K n)))
          (fun r => cell n ⁻¹' {r}) := by
        intro r₁ _ r₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro x h1 h2; exact hne (h1.symm.trans h2)
      have hm (r : Fin (K n)) : MeasurableSet (cell n ⁻¹' {r}) :=
        hcell_m n (MeasurableSet.singleton r)
      have hf_int : Integrable (fun y => f (z n (cell n y))) (ρ : Measure E) :=
        (integrable_const ‖f‖).mono'
          ((Measurable.of_discrete (f := fun r => f (z n r))).comp (hcell_m n)).aestronglyMeasurable
          (Eventually.of_forall fun y => ContinuousMap.norm_coe_le_norm f _)
      have hunion : (⋃ r ∈ (Finset.univ : Finset (Fin (K n))), cell n ⁻¹' {r}) = Set.univ := by
        ext x; simp
      rw [← setIntegral_univ, ← hunion,
        integral_biUnion_finset Finset.univ (fun r _ => hm r) hdisj
          (fun _ _ => hf_int.integrableOn)]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hcongr : Set.EqOn (fun y => f (z n (cell n y))) (fun _ => f (z n r))
          (cell n ⁻¹' {r}) := fun y hy => by
        have : cell n y = r := hy
        dsimp only
        rw [this]
      rw [setIntegral_congr_fun (hm r) hcongr, setIntegral_const, smul_eq_mul]
    rw [hcell_sum]
    have hI1 : Integrable (fun y => f (z n (cell n y))) (ρ : Measure E) :=
      (integrable_const ‖f‖).mono'
        ((Measurable.of_discrete (f := fun r => f (z n r))).comp (hcell_m n)).aestronglyMeasurable
        (Eventually.of_forall fun y => ContinuousMap.norm_coe_le_norm f _)
    have hI2 : Integrable f (ρ : Measure E) :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hI1 hI2]
    calc |∫ y, (f (z n (cell n y)) - f y) ∂(ρ : Measure E)|
        ≤ ∫ y, |f (z n (cell n y)) - f y| ∂(ρ : Measure E) := abs_integral_le_integral_abs
      _ ≤ ∫ _, η ∂(ρ : Measure E) :=
        integral_mono (hI1.sub hI2).abs (integrable_const η) fun y => by
          rw [abs_sub_comm]
          exact hfη y (z n (cell n y)) (hcell_dist n y)
      _ = η := by simp
  have hinit_tendsto : Tendsto (fun n => empProb (hN n) (z n) (x₀ n)) atTop (𝓝 μ₀) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
    rw [Metric.uniformContinuous_iff] at huc
    obtain ⟨η_d, hη_d, hη_f⟩ := huc (δ / 3) (by linarith)
    have hev1 : ∀ᶠ n in atTop, ε n < η_d := hε_lim.eventually (gt_mem_nhds hη_d)
    have hev2 : ∀ᶠ n in atTop, (2 * (K n : ℝ) / (N n : ℝ)) * ‖f‖ < δ / 3 := by
      have hK_N_lim : Tendsto (fun n : ℕ => (2 * (K n : ℝ) / (N n : ℝ)) * ‖f‖) atTop (𝓝 0) := by
        have hle (n : ℕ) : 0 ≤ (2 * (K n : ℝ) / (N n : ℝ)) * ‖f‖ :=
          mul_nonneg (div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
            (norm_nonneg f)
        have hup (n : ℕ) : (2 * (K n : ℝ) / (N n : ℝ)) * ‖f‖ ≤
            (2 * ‖f‖) * ((n : ℝ) + 1)⁻¹ := by
          have hNge : (K n : ℝ) * ((n : ℝ) + 1) ≤ (N n : ℝ) := by
            exact_mod_cast le_max_right (Nat.ceil (θ + 2 * (‖σ‖ + 1)) + 4) (K n * (n + 1))
          have hK_div : (K n : ℝ) / (N n : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by
            rw [div_le_iff₀ (Nat.cast_pos.mpr (hN n))]
            have hpos1 : (0 : ℝ) < (n : ℝ) + 1 :=
              add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) one_pos
            rw [← mul_le_mul_iff_left₀ hpos1]
            calc (K n : ℝ) * ((n : ℝ) + 1) ≤ (N n : ℝ) := hNge
              _ = ((n : ℝ) + 1)⁻¹ * (N n : ℝ) * ((n : ℝ) + 1) := by
                  field_simp [hpos1.ne']
          calc (2 * (K n : ℝ) / (N n : ℝ)) * ‖f‖
              = (2 * ‖f‖) * ((K n : ℝ) / (N n : ℝ)) := by ring
            _ ≤ (2 * ‖f‖) * ((n : ℝ) + 1)⁻¹ :=
                mul_le_mul_of_nonneg_left hK_div (mul_nonneg zero_le_two (norm_nonneg f))
        have hlim : Tendsto (fun n : ℕ => (2 * ‖f‖) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
          simpa using hinv_succ.const_mul (2 * ‖f‖)
        exact squeeze_zero hle hup hlim
      exact hK_N_lim.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hev1, hev2] with n hn1 hn2
    rw [Real.dist_eq]
    have h1 := hx₀_bd n (fun r => f (z n r)) ‖f‖ (fun r => by
      rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _)
    have h2 := hcell_int n μ₀ f.toContinuousMap (η := δ / 3) (fun x y hxy => by
      have := hη_f (lt_trans hxy hn1)
      rw [Real.dist_eq] at this; exact this.le)
    rw [integral_empProb (hN n) (z n) (x₀ n) f.continuous.measurable]
    have hrew : (N n : ℝ)⁻¹ * ∑ a : Fin (N n), f (z n (x₀ n a)) - ∫ y, f y ∂(μ₀ : Measure E) =
        ((N n : ℝ)⁻¹ * ∑ a : Fin (N n), f (z n (x₀ n a)) - ∑ r : Fin (K n), p₀ n r * f (z n r)) +
        ((∑ r : Fin (K n), p₀ n r * f (z n r)) - ∫ y, f y ∂(μ₀ : Measure E)) := by ring
    rw [hrew]
    calc _ ≤ |(N n : ℝ)⁻¹ * ∑ a : Fin (N n), f (z n (x₀ n a)) -
              ∑ r : Fin (K n), p₀ n r * f (z n r)| +
            |(∑ r : Fin (K n), p₀ n r * f (z n r)) - ∫ y, f y ∂(μ₀ : Measure E)| := abs_add_le _ _
      _ ≤ (2 * (K n : ℝ) / (N n : ℝ)) * ‖f‖ + δ / 3 := add_le_add h1 h2
      _ < δ := by linarith
  -- Step 3: Extract a cluster point `Q ∈ M_tight` of the interpolated Moran path laws.
  let Pseq (n : ℕ) : ProbabilityMeasure C(ℝ≥0, ProbabilityMeasure E) :=
    ⟨((C n).pathLaw (x₀ n)).map (moranInterpPath (τ n) (hτ n) (hN n) (z n)),
      (Measure.isProbabilityMeasure_map_iff
        (measurable_moranInterpPath (τ n) (hτ n) (hN n) (z n)).aemeasurable).mpr
        (by infer_instance)⟩
  have hPseq_mem (n : ℕ) : Pseq n ∈ M_tight := by
    intro j
    have h1 : (Pseq n : Measure _) (Kmono j)ᶜ ≤ (Pseq n : Measure _) (Kset j)ᶜ :=
      measure_mono (Set.compl_subset_compl.mpr
        (Set.subset_biUnion_of_mem (u := Kset) (Set.mem_Iic.mpr le_rfl)))
    have h2 : (Pseq n : Measure _) (Kset j)ᶜ ≤ (u_tight j : ℝ≥0∞) := hKset_bd j n (x₀ n)
    exact ENNReal.coe_le_coe.mp (by simpa using h1.trans h2)
  obtain ⟨Q, hQM, hQcl⟩ := hM_compact.exists_mapClusterPt (f := atTop) (u := Pseq)
    (tendsto_principal.mpr (Eventually.of_forall hPseq_mem))
  refine ⟨Q, hQM, Q.prop, ?_, ?_⟩
  · -- Step 4a: Identify initial law `Q.map (eval 0) = Measure.dirac μ₀`.
    have : IsProbabilityMeasure ((Q : Measure C(ℝ≥0, ProbabilityMeasure E)).map fun w => w 0) :=
      (Measure.isProbabilityMeasure_map_iff
        (ContinuousMap.measurable_eval (0 : ℝ≥0)).aemeasurable).mpr Q.prop
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro F
    rw [integral_map (ContinuousMap.measurable_eval 0).aemeasurable
      F.continuous.aestronglyMeasurable, integral_dirac]
    let F0 : C(ℝ≥0, ProbabilityMeasure E) →ᵇ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun w => F (w 0)) (F.continuous.comp (continuous_eval_const 0)) ‖F‖
        (fun w => F.norm_coe_le_norm (w 0))
    have hcont_eval : Continuous
        (fun P : ProbabilityMeasure C(ℝ≥0, ProbabilityMeasure E) =>
          ∫ w, F0 w ∂(P : Measure C(ℝ≥0, ProbabilityMeasure E))) :=
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction F0
    have hcl_val : MapClusterPt (∫ w, F0 w ∂(Q : Measure C(ℝ≥0, ProbabilityMeasure E))) atTop
        (fun n => ∫ w, F0 w ∂(Pseq n : Measure C(ℝ≥0, ProbabilityMeasure E))) :=
      hQcl.map hcont_eval.continuousAt tendsto_map
    have hseq_val (n : ℕ) :
        (∫ w, F0 w ∂(Pseq n : Measure C(ℝ≥0, ProbabilityMeasure E))) =
          F (empProb (hN n) (z n) (x₀ n)) := by
      change (∫ w, F0 w ∂(((C n).pathLaw (x₀ n)).map
        (moranInterpPath (τ n) (hτ n) (hN n) (z n)))) = _
      rw [integral_map (measurable_moranInterpPath (τ n) (hτ n) (hN n) (z n)).aemeasurable
        F0.continuous.aestronglyMeasurable]
      have h0_ae : ∀ᵐ ω ∂(C n).pathLaw (x₀ n), ω 0 = x₀ n := by
        have h : ∀ᵐ y ∂((C n).pathLaw (x₀ n)).map (fun ω => ω 0), y = x₀ n := by
          change ∀ᵐ y ∂((C n).toProcess.pathLaw (x₀ n)).map (fun ω => ω 0), y = x₀ n
          rw [(C n).toProcess.map_eval_zero (x₀ n)]
          exact (ae_dirac_iff (measurableSet_singleton _)).mpr rfl
        exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable h
      have hpt_ae : ∀ᵐ ω ∂(C n).pathLaw (x₀ n),
          F0 (moranInterpPath (τ n) (hτ n) (hN n) (z n) ω) = F (empProb (hN n) (z n) (x₀ n)) := by
        filter_upwards [h0_ae] with ω hω
        change F (moranInterpPath (τ n) (hτ n) (hN n) (z n) ω 0) = _
        have hm0 : moranInterpPath (τ n) (hτ n) (hN n) (z n) ω 0 = empProb (hN n) (z n) (x₀ n) := by
          apply (ProbabilityMeasure.toFiniteMeasure_isEmbedding E).injective
          apply FiniteMeasure.ext_of_forall_integral_eq
          intro f
          change (∫ y, f.toContinuousMap y ∂(moranInterpPath (τ n) (hτ n) (hN n) (z n) ω 0 :
            Measure E)) = _
          rw [moranInterpPath_integral (τ n) (hτ n) (hN n) (z n) ω f.toContinuousMap 0]
          simp [Rhone.Diffusion.rescaledPath_apply, Rhone.Diffusion.interpolate_of_nonpos, hω]
        rw [hm0]
      rw [integral_congr_ae hpt_ae, integral_const]
      simp [Measure.real]
    have hlim : Tendsto (fun n => ∫ w, F0 w ∂(Pseq n : Measure C(ℝ≥0, ProbabilityMeasure E)))
        atTop (𝓝 (F μ₀)) := by
      simp_rw [hseq_val]
      exact (F.continuous.tendsto μ₀).comp hinit_tendsto
    exact eq_of_nhds_neBot (ClusterPt.mono hcl_val hlim)
  · -- Step 4b: Martingale problem for `Q` via deterministic Dynkin error + Stone–Weierstrass.
    intro k u H s t hu hst m φ
    let K_gen : ℝ := ((m : ℝ) * m + |θ| * m + 2 * m * ‖σ‖) * ‖φ‖
    have hK_gen0 : 0 ≤ K_gen :=
      mul_nonneg (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg m))
        (mul_nonneg (abs_nonneg θ) (Nat.cast_nonneg m)))
        (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg m)) (norm_nonneg σ)))
        (norm_nonneg φ)
    let M : C(ℝ≥0, ProbabilityMeasure E) → ℝ := fun w =>
      cylEval φ (w t) - cylEval φ (w s) -
        ∫ r in (s : ℝ)..(t : ℝ), fvGenerator θ ν₀ σ φ (w r.toNNReal)
    have hMc : Continuous M := by
      have h1 : Continuous (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
          cylEval φ (w t) - cylEval φ (w s)) :=
        ((continuous_cylEval φ).comp (continuous_eval_const t)).sub
          ((continuous_cylEval φ).comp (continuous_eval_const s))
      have h2 : Continuous (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
          ∫ r in (s : ℝ)..(t : ℝ), fvGenerator θ ν₀ σ φ (w r.toNNReal)) := by
        have hIcc : Continuous (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
            ∫ r in Set.Ioc (s : ℝ) (t : ℝ), fvGenerator θ ν₀ σ φ (w r.toNNReal)) := by
          refine continuous_of_dominated (bound := fun _ : ℝ => K_gen) ?_ ?_
            (integrable_const K_gen) ?_
          · intro w
            exact ((continuous_fvGenerator θ ν₀ σ φ).comp
              (w.continuous.comp continuous_real_toNNReal)).aestronglyMeasurable
          · intro w
            exact Eventually.of_forall fun r => by
              rw [Real.norm_eq_abs]; exact abs_fvGenerator_le θ ν₀ σ φ _
          · exact Eventually.of_forall fun r =>
              (continuous_fvGenerator θ ν₀ σ φ).comp (continuous_eval_const r.toNNReal)
        simpa [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst)] using hIcc
      exact h1.sub h2
    let B_M : ℝ := 2 * ‖φ‖ + K_gen * ((t : ℝ) - (s : ℝ))
    have hBM0 : 0 ≤ B_M :=
      add_nonneg (mul_nonneg zero_le_two (norm_nonneg φ))
        (mul_nonneg hK_gen0 (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)))
    have hMb (w : C(ℝ≥0, ProbabilityMeasure E)) : |M w| ≤ B_M := by
      have h1 : |cylEval φ (w t)| ≤ ‖φ‖ :=
        abs_cylEval_le (norm_nonneg φ) (fun x => by
          rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm φ x) _
      have h2 : |cylEval φ (w s)| ≤ ‖φ‖ :=
        abs_cylEval_le (norm_nonneg φ) (fun x => by
          rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm φ x) _
      have h3 : |∫ r in (s : ℝ)..(t : ℝ), fvGenerator θ ν₀ σ φ (w r.toNNReal)| ≤
          K_gen * ((t : ℝ) - (s : ℝ)) := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s : ℝ)) (b := (t : ℝ))
          (C := K_gen) (f := fun r => fvGenerator θ ν₀ σ φ (w r.toNNReal)) (fun r _ => by
            rw [Real.norm_eq_abs]; exact abs_fvGenerator_le θ ν₀ σ φ _)
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))] at h
        exact h
      calc |M w| ≤ |cylEval φ (w t) - cylEval φ (w s)| +
              |∫ r in (s : ℝ)..(t : ℝ), fvGenerator θ ν₀ σ φ (w r.toNNReal)| := abs_sub _ _
        _ ≤ (|cylEval φ (w t)| + |cylEval φ (w s)|) + K_gen * ((t : ℝ) - (s : ℝ)) :=
            add_le_add (abs_sub _ _) h3
        _ ≤ B_M := by dsimp only [B_M]; linarith
    refine forall_integral_mul_eq_zero_of_prod_cylEval
      (Q := (Q : Measure C(ℝ≥0, ProbabilityMeasure E)))
      u hMc hBM0 hMb (fun d ψ => ?_) H
    let Hprod : C(Fin k → ProbabilityMeasure E, ℝ) :=
      ⟨fun z => ∏ j : Fin k, cylEval (ψ j) (z j),
        continuous_finsetProd _ fun j _ => (continuous_cylEval (ψ j)).comp (continuous_apply j)⟩
    let Gtest := fvMartingaleTest θ ν₀ σ u Hprod s t hst φ
    have hcl_val : MapClusterPt (∫ w, Gtest w ∂(Q : Measure C(ℝ≥0, ProbabilityMeasure E))) atTop
        (fun n => ∫ w, Gtest w ∂(Pseq n : Measure C(ℝ≥0, ProbabilityMeasure E))) :=
      hQcl.map (ProbabilityMeasure.continuous_integral_boundedContinuousFunction Gtest).continuousAt
        tendsto_map
    change (∫ w, Gtest w ∂(Q : Measure C(ℝ≥0, ProbabilityMeasure E))) = 0
    suffices hlim : Tendsto
        (fun n => ∫ w, Gtest w ∂(Pseq n : Measure C(ℝ≥0, ProbabilityMeasure E))) atTop (𝓝 0) from
      eq_of_nhds_neBot (ClusterPt.mono hcl_val hlim)
    rw [Metric.tendsto_nhds]
    intro δ_tol hδ_tol
    -- Uniform continuity of `φ` on `Fin m → E` controls mutation discretization error.
    have hφ_uc : UniformContinuous φ := CompactSpace.uniformContinuous_of_continuous φ.continuous
    rw [Metric.uniformContinuous_iff] at hφ_uc
    let C_H : ℝ := ∏ j : Fin k, ‖ψ j‖
    have hCH0 : 0 ≤ C_H := Finset.prod_nonneg fun j _ => norm_nonneg (ψ j)
    let η_mut : ℝ := δ_tol / (4 * (C_H + 1) * (((t : ℝ) - (s : ℝ)) + 2) *
      ((θ / 2) * (m : ℝ) + 1))
    have hη_mut_pos : 0 < η_mut := by
      have h1 : 0 < C_H + 1 := add_pos_of_nonneg_of_pos hCH0 one_pos
      have h2 : 0 < ((t : ℝ) - (s : ℝ)) + 2 :=
        add_pos_of_nonneg_of_pos (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)) two_pos
      have h3 : 0 < (θ / 2) * (m : ℝ) + 1 :=
        add_pos_of_nonneg_of_pos
          (mul_nonneg (div_nonneg hθ zero_le_two) (Nat.cast_nonneg m)) one_pos
      exact div_pos hδ_tol (mul_pos (mul_pos (mul_pos (by norm_num) h1) h2) h3)
    obtain ⟨ρ_u, hρ_u_pos, hρ_u⟩ := hφ_uc η_mut hη_mut_pos
    -- Deterministic `O(1 / N n) + O(1 / τ n)` error bound when `ε n < ρ_u` and `τ n ≥ 1`.
    let C_past : ℝ := ∑ j : Fin k, (2 * (d j : ℝ) * ‖ψ j‖) *
      ∏ i ∈ (Finset.univ : Finset (Fin k)).erase j, ‖ψ i‖
    let C_gen_jump : ℝ := (2 * (m : ℝ) ^ 3 + 2 * θ * (m : ℝ) ^ 2 +
      (4 * (m : ℝ) + 6) * (m : ℝ) * ‖σ‖) * ‖φ‖
    let C_gen_err : ℝ := (((2 + 2 * (m : ℝ) + 2 * (m : ℝ) ^ 2) * (m : ℝ) ^ 3 / 2) +
      (2 * θ + 4 * (‖σ‖ + 1)) * (1 + (m : ℝ)) * (m : ℝ) ^ 2) * ‖φ‖
    let C_N : ℝ := C_past * B_M + C_H * (4 * (m : ℝ) * ‖φ‖ +
      (((t : ℝ) - (s : ℝ)) + 1) * (C_gen_jump + C_gen_err))
    let C_τ : ℝ := C_H * (2 * K_gen)
    have hlim_err : Tendsto (fun n : ℕ => C_N * ((N n : ℝ))⁻¹ + C_τ * (τ n)⁻¹) atTop (𝓝 0) := by
      have h1 := hinvN_zero.const_mul C_N
      have h2 := hinvτ_zero.const_mul C_τ
      simpa using h1.add h2
    have hev1 : ∀ᶠ n in atTop, ε n < ρ_u := hε_lim.eventually (gt_mem_nhds hρ_u_pos)
    have hev2 : ∀ᶠ n in atTop, 1 ≤ τ n := hτ_atTop.eventually (eventually_ge_atTop 1)
    have hev3 : ∀ᶠ n in atTop, C_N * ((N n : ℝ))⁻¹ + C_τ * (τ n)⁻¹ < δ_tol / 2 :=
      hlim_err.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hev1, hev2, hev3] with n hn_ε hn_τ hn_err
    rw [Real.dist_eq, sub_zero]
    -- Rewrite integral over `Pseq n` as integral over `(C n).pathLaw (x₀ n)`.
    have hmap_int : (∫ w, Gtest w ∂(Pseq n : Measure _)) =
        ∫ ω, Gtest (moranInterpPath (τ n) (hτ n) (hN n) (z n) ω) ∂(C n).pathLaw (x₀ n) :=
      integral_map (measurable_moranInterpPath (τ n) (hτ n) (hN n) (z n)).aemeasurable
        Gtest.continuous.aestronglyMeasurable
    rw [hmap_int]
    set ks : ℕ := Nat.floor (τ n * (s : ℝ))
    set kt : ℕ := Nat.floor (τ n * (t : ℝ))
    have hkst : ks ≤ kt :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hst) (hτ n).le)
    let F_n (x : Fin (N n) → Fin (K n)) : ℝ := cylEval φ (empProb (hN n) (z n) x)
    let H_disc (ω : ℕ → Fin (N n) → Fin (K n)) : ℝ :=
      ∏ j : Fin k, cylEval (ψ j) (empProb (hN n) (z n) (ω (Nat.floor (τ n * (u j : ℝ)))))
    have hH_disc_sm : StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ => Fin (N n) → Fin (K n))
        ks] H_disc := by
      refine Finset.stronglyMeasurable_fun_prod Finset.univ fun j _ => ?_
      have hlj : Nat.floor (τ n * (u j : ℝ)) ≤ ks :=
        Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hu j)) (hτ n).le)
      have hm_ev : Measurable[Filtration.piLE (X := fun _ : ℕ => Fin (N n) → Fin (K n)) ks]
          (fun ω : ℕ → Fin (N n) → Fin (K n) => ω (Nat.floor (τ n * (u j : ℝ)))) :=
        (DiscreteProcess.measurable_eval_piLE (S := Fin (N n) → Fin (K n)) _).mono
          ((Filtration.piLE (X := fun _ : ℕ => Fin (N n) → Fin (K n))).mono hlj) le_rfl
      exact ((Measurable.of_discrete (f := fun x =>
        cylEval (ψ j) (empProb (hN n) (z n) x))).comp hm_ev).stronglyMeasurable
    have hH_disc_bd (ω : ℕ → Fin (N n) → Fin (K n)) : |H_disc ω| ≤ C_H := by
      dsimp only [H_disc, C_H]
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ =>
        abs_cylEval_le (norm_nonneg (ψ j)) (fun x => by
          rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm (ψ j) x) _
    have hdynkin :
        (∫ ω, H_disc ω * (F_n (ω kt) - F_n (ω ks) -
          ∑ l ∈ Finset.Ico ks kt, ((C n).expect F_n (ω l) - F_n (ω l)))
          ∂(C n).pathLaw (x₀ n)) = 0 :=
      (C n).integral_mul_dynkin (x₀ n) F_n hH_disc_sm hH_disc_bd kt hkst
    have hInt_G : Integrable (fun ω => Gtest (moranInterpPath (τ n) (hτ n) (hN n) (z n) ω))
        ((C n).pathLaw (x₀ n)) :=
      (integrable_const ‖Gtest‖).mono'
        (Gtest.continuous.measurable.comp
          (measurable_moranInterpPath (τ n) (hτ n) (hN n) (z n))).aestronglyMeasurable
        (Eventually.of_forall fun ω => Gtest.norm_coe_le_norm _)
    have hInt_D : Integrable (fun ω => H_disc ω * (F_n (ω kt) - F_n (ω ks) -
          ∑ l ∈ Finset.Ico ks kt, ((C n).expect F_n (ω l) - F_n (ω l))))
        ((C n).pathLaw (x₀ n)) :=
      (C n).integrable_mul_dynkin (x₀ n) F_n ks
        (hH_disc_sm.mono (Filtration.piLE.le ks)).measurable hH_disc_bd kt
    -- Mutation discretization bound for `φ`.
    have hmut_n (u_e : Fin m → E) (j : Fin m) :
        |(∑ r : Fin (K n), q n r * φ (Function.update u_e j (z n r))) -
          ∫ y, φ (Function.update u_e j y) ∂(ν₀ : Measure E)| ≤ η_mut := by
      let f_j : C(E, ℝ) := ⟨fun y => φ (Function.update u_e j y),
        φ.continuous.comp (continuous_const.update j continuous_id)⟩
      exact hcell_int n ν₀ f_j (η := η_mut) fun x₁ x₂ hx => by
        have hdist : dist (Function.update u_e j x₁) (Function.update u_e j x₂) < ρ_u := by
          rw [dist_pi_lt_iff hρ_u_pos]
          intro i
          by_cases hij : i = j
          · subst hij; simpa using lt_trans hx hn_ε
          · simp [hij, hρ_u_pos]
        have := hρ_u hdist
        rw [Real.dist_eq] at this; exact this.le
    -- Compare the two integrands on the a.e. 1-step event.
    have hae_diff : ∀ᵐ ω ∂(C n).pathLaw (x₀ n),
        |Gtest (moranInterpPath (τ n) (hτ n) (hN n) (z n) ω) -
          H_disc ω * (F_n (ω kt) - F_n (ω ks) -
            ∑ l ∈ Finset.Ico ks kt, ((C n).expect F_n (ω l) - F_n (ω l)))| ≤
          C_N * ((N n : ℝ))⁻¹ + C_τ * (τ n)⁻¹ +
            C_H * ((((t : ℝ) - (s : ℝ)) + 1) * ((θ / 2) * (m : ℝ) * η_mut)) := by
      filter_upwards [moranChain_ae_oneStep (hN n) (z n) (q n) (hq0 n) (hq1 n)
        θ hθ σ hσ (hprob n) (x₀ n)] with ω hstep
      let w := moranInterpPath (τ n) (hτ n) (hN n) (z n) ω
      have hH_diff : |Hprod (fun j => w (u j)) - H_disc ω| ≤ C_past * ((N n : ℝ))⁻¹ := by
        have h1 := abs_finset_prod_sub_le (Finset.univ : Finset (Fin k))
          (fun j => cylEval (ψ j) (w (u j)))
          (fun j => cylEval (ψ j) (empProb (hN n) (z n) (ω (Nat.floor (τ n * (u j : ℝ))))))
          (fun j => ‖ψ j‖)
          (fun j => (2 * (d j : ℝ) / (N n : ℝ)) * ‖ψ j‖)
          (fun j _ => abs_cylEval_le (norm_nonneg _) (fun x => by
            rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm (ψ j) x) _)
          (fun j _ => abs_cylEval_le (norm_nonneg _) (fun x => by
            rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm (ψ j) x) _)
          (fun j _ => abs_cylEval_moranInterpPath_sub_floor_le (τ n) (hτ n) (hN n) (z n)
            ω hstep (ψ j) (u j))
        refine h1.trans_eq ?_
        dsimp only [C_past]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hM_end_t : |cylEval φ (w t) - F_n (ω kt)| ≤ (2 * (m : ℝ) / (N n : ℝ)) * ‖φ‖ :=
        abs_cylEval_moranInterpPath_sub_floor_le (τ n) (hτ n) (hN n) (z n) ω hstep φ t
      have hM_end_s : |cylEval φ (w s) - F_n (ω ks)| ≤ (2 * (m : ℝ) / (N n : ℝ)) * ‖φ‖ :=
        abs_cylEval_moranInterpPath_sub_floor_le (τ n) (hτ n) (hN n) (z n) ω hstep φ s
      have hM_riem := abs_integral_fvGenerator_moranInterpPath_sub_sum_le (τ n) (hτ n) (hN n)
        (z n) ω hstep θ hθ ν₀ σ φ hst
      have hktks_le : ((kt : ℝ) - (ks : ℝ)) / τ n ≤ ((t : ℝ) - (s : ℝ)) + 1 := by
        have h1 : (kt : ℝ) ≤ τ n * (t : ℝ) := Nat.floor_le (mul_nonneg (hτ n).le t.2)
        have h2 : τ n * (s : ℝ) < (ks : ℝ) + 1 := Nat.lt_floor_add_one _
        rw [div_le_iff₀ (hτ n)]
        have : (((t : ℝ) - (s : ℝ)) + 1) * τ n = τ n * (t : ℝ) - τ n * (s : ℝ) + τ n := by ring
        linarith
      have hM_gen :
          |(∑ l ∈ Finset.Ico ks kt, fvGenerator θ ν₀ σ φ (empProb (hN n) (z n) (ω l))) / τ n -
            ∑ l ∈ Finset.Ico ks kt, ((C n).expect F_n (ω l) - F_n (ω l))| ≤
          (((t : ℝ) - (s : ℝ)) + 1) * (C_gen_err * ((N n : ℝ))⁻¹ + (θ / 2) * (m : ℝ) * η_mut) := by
        rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ l ∈ Finset.Ico ks kt,
                |fvGenerator θ ν₀ σ φ (empProb (hN n) (z n) (ω l)) / τ n -
                  ((C n).expect F_n (ω l) - F_n (ω l))|
            ≤ ∑ _l ∈ Finset.Ico ks kt,
                ((C_gen_err * ((N n : ℝ))⁻¹ + (θ / 2) * (m : ℝ) * η_mut) / τ n) := by
              refine Finset.sum_le_sum fun l _ => ?_
              have hg := moranChain_generator_error (hN n) (z n) (q n) (hq0 n) (hq1 n)
                θ hθ ν₀ σ hσ (hprob n) φ hη_mut_pos.le hmut_n (ω l)
              have hdiv : fvGenerator θ ν₀ σ φ (empProb (hN n) (z n) (ω l)) / τ n -
                  ((C n).expect F_n (ω l) - F_n (ω l)) =
                  -(τ n * ((C n).expect F_n (ω l) - F_n (ω l)) -
                    fvGenerator θ ν₀ σ φ (empProb (hN n) (z n) (ω l))) / τ n := by
                field_simp [(hτ n).ne']; ring
              rw [hdiv, abs_div, abs_neg, abs_of_pos (hτ n)]
              refine div_le_div_of_nonneg_right ?_ (hτ n).le
              refine hg.trans_eq ?_
              dsimp only [C_gen_err]; ring
          _ = (((kt : ℝ) - (ks : ℝ)) / τ n) *
                (C_gen_err * ((N n : ℝ))⁻¹ + (θ / 2) * (m : ℝ) * η_mut) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hkst]; ring
          _ ≤ (((t : ℝ) - (s : ℝ)) + 1) *
                (C_gen_err * ((N n : ℝ))⁻¹ + (θ / 2) * (m : ℝ) * η_mut) := by
              have hnn : 0 ≤ C_gen_err * ((N n : ℝ))⁻¹ + (θ / 2) * (m : ℝ) * η_mut := by
                have h1 : 0 ≤ C_gen_err := by
                  dsimp only [C_gen_err]
                  exact mul_nonneg (add_nonneg
                    (div_nonneg (mul_nonneg (add_nonneg (add_nonneg zero_le_two
                      (mul_nonneg zero_le_two (Nat.cast_nonneg m)))
                      (mul_nonneg zero_le_two (pow_nonneg (Nat.cast_nonneg m) 2)))
                      (pow_nonneg (Nat.cast_nonneg m) 3)) zero_le_two)
                    (mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg zero_le_two hθ)
                      (mul_nonneg (by norm_num) (add_nonneg (norm_nonneg σ) zero_le_one)))
                      (add_nonneg zero_le_one (Nat.cast_nonneg m)))
                      (pow_nonneg (Nat.cast_nonneg m) 2))) (norm_nonneg φ)
                exact add_nonneg (mul_nonneg h1 (inv_nonneg.mpr (Nat.cast_nonneg _)))
                  (mul_nonneg (mul_nonneg (div_nonneg hθ zero_le_two) (Nat.cast_nonneg m))
                    hη_mut_pos.le)
              exact mul_le_mul_of_nonneg_right hktks_le hnn
      have hM_diff :
          |M w - (F_n (ω kt) - F_n (ω ks) -
            ∑ l ∈ Finset.Ico ks kt, ((C n).expect F_n (ω l) - F_n (ω l)))| ≤
          (4 * (m : ℝ) * ‖φ‖ + (((t : ℝ) - (s : ℝ)) + 1) * (C_gen_jump + C_gen_err)) *
            ((N n : ℝ))⁻¹ + (2 * K_gen) * (τ n)⁻¹ +
            (((t : ℝ) - (s : ℝ)) + 1) * ((θ / 2) * (m : ℝ) * η_mut) := by
        have hrew : M w - (F_n (ω kt) - F_n (ω ks) -
            ∑ l ∈ Finset.Ico ks kt, ((C n).expect F_n (ω l) - F_n (ω l))) =
            (cylEval φ (w t) - F_n (ω kt)) - (cylEval φ (w s) - F_n (ω ks)) -
            ((∫ r in (s : ℝ)..(t : ℝ), fvGenerator θ ν₀ σ φ (w r.toNNReal)) -
              (∑ l ∈ Finset.Ico ks kt, fvGenerator θ ν₀ σ φ (empProb (hN n) (z n) (ω l))) / τ n) -
            ((∑ l ∈ Finset.Ico ks kt, fvGenerator θ ν₀ σ φ (empProb (hN n) (z n) (ω l))) / τ n -
              ∑ l ∈ Finset.Ico ks kt, ((C n).expect F_n (ω l) - F_n (ω l))) := by
          dsimp only [M]; ring
        rw [hrew]
        have htri4 : ∀ a b c d : ℝ, |a - b - c - d| ≤ |a| + |b| + |c| + |d| := fun a b c d => by
          calc |a - b - c - d| ≤ |a - b - c| + |d| := abs_sub _ _
            _ ≤ |a - b| + |c| + |d| := add_le_add (abs_sub _ _) le_rfl
            _ ≤ |a| + |b| + |c| + |d| := add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
        have hinvτ_le1 : 1 / τ n ≤ 1 := (div_le_one (hτ n)).mpr hn_τ
        have hCgj0 : 0 ≤ C_gen_jump :=
          mul_nonneg (add_nonneg (add_nonneg
            (mul_nonneg zero_le_two (pow_nonneg (Nat.cast_nonneg m) 3))
            (mul_nonneg (mul_nonneg zero_le_two hθ) (pow_nonneg (Nat.cast_nonneg m) 2)))
            (mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg m))
              (by norm_num)) (Nat.cast_nonneg m)) (norm_nonneg σ))) (norm_nonneg φ)
        have hriem' :
            |(∫ r in (s : ℝ)..(t : ℝ), fvGenerator θ ν₀ σ φ (w r.toNNReal)) -
              (∑ l ∈ Finset.Ico ks kt, fvGenerator θ ν₀ σ φ (empProb (hN n) (z n) (ω l))) / τ n| ≤
            (((t : ℝ) - (s : ℝ)) + 1) * (C_gen_jump * ((N n : ℝ))⁻¹) + (2 * K_gen) * (τ n)⁻¹ := by
          refine hM_riem.trans ?_
          have h1 : (((t : ℝ) - (s : ℝ)) + 1 / τ n) * (C_gen_jump / (N n : ℝ)) ≤
              (((t : ℝ) - (s : ℝ)) + 1) * (C_gen_jump * ((N n : ℝ))⁻¹) := by
            have hstep1 : ((t : ℝ) - (s : ℝ)) + 1 / τ n ≤ ((t : ℝ) - (s : ℝ)) + 1 := by linarith
            rw [div_eq_mul_inv C_gen_jump (N n : ℝ)]
            exact mul_le_mul_of_nonneg_right hstep1
              (mul_nonneg hCgj0 (inv_nonneg.mpr (Nat.cast_nonneg _)))
          have h2 : 2 * K_gen / τ n = (2 * K_gen) * (τ n)⁻¹ := div_eq_mul_inv _ _
          have h3 : ((2 * (m : ℝ) ^ 3 + 2 * θ * (m : ℝ) ^ 2 +
              (4 * (m : ℝ) + 6) * (m : ℝ) * ‖σ‖) / (N n : ℝ)) * ‖φ‖ =
              C_gen_jump / (N n : ℝ) := by dsimp only [C_gen_jump]; ring
          rw [h3, h2]
          exact add_le_add h1 le_rfl
        calc _ ≤ |cylEval φ (w t) - F_n (ω kt)| + |cylEval φ (w s) - F_n (ω ks)| +
                |(∫ r in (s : ℝ)..(t : ℝ), fvGenerator θ ν₀ σ φ (w r.toNNReal)) -
                  (∑ l ∈ Finset.Ico ks kt,
                    fvGenerator θ ν₀ σ φ (empProb (hN n) (z n) (ω l))) / τ n| +
                |(∑ l ∈ Finset.Ico ks kt,
                    fvGenerator θ ν₀ σ φ (empProb (hN n) (z n) (ω l))) / τ n -
                  ∑ l ∈ Finset.Ico ks kt, ((C n).expect F_n (ω l) - F_n (ω l))| := htri4 _ _ _ _
          _ ≤ (2 * (m : ℝ) / (N n : ℝ)) * ‖φ‖ + (2 * (m : ℝ) / (N n : ℝ)) * ‖φ‖ +
                ((((t : ℝ) - (s : ℝ)) + 1) * (C_gen_jump * ((N n : ℝ))⁻¹) +
                  (2 * K_gen) * (τ n)⁻¹) +
                (((t : ℝ) - (s : ℝ)) + 1) *
                  (C_gen_err * ((N n : ℝ))⁻¹ + (θ / 2) * (m : ℝ) * η_mut) :=
              add_le_add (add_le_add (add_le_add hM_end_t hM_end_s) hriem') hM_gen
          _ = (4 * (m : ℝ) * ‖φ‖ + (((t : ℝ) - (s : ℝ)) + 1) * (C_gen_jump + C_gen_err)) *
                ((N n : ℝ))⁻¹ + (2 * K_gen) * (τ n)⁻¹ +
                (((t : ℝ) - (s : ℝ)) + 1) * ((θ / 2) * (m : ℝ) * η_mut) := by
              rw [div_eq_mul_inv]; ring
      have hprod_split :
          Gtest w - H_disc ω * (F_n (ω kt) - F_n (ω ks) -
              ∑ l ∈ Finset.Ico ks kt, ((C n).expect F_n (ω l) - F_n (ω l))) =
          (Hprod (fun j => w (u j)) - H_disc ω) * M w +
          H_disc ω * (M w - (F_n (ω kt) - F_n (ω ks) -
              ∑ l ∈ Finset.Ico ks kt, ((C n).expect F_n (ω l) - F_n (ω l)))) := by
        change Hprod (fun j => w (u j)) * M w - _ = _; ring
      rw [hprod_split]
      calc _ ≤ |(Hprod (fun j => w (u j)) - H_disc ω) * M w| +
              |H_disc ω * (M w - (F_n (ω kt) - F_n (ω ks) -
                ∑ l ∈ Finset.Ico ks kt, ((C n).expect F_n (ω l) - F_n (ω l))))| := abs_add_le _ _
        _ ≤ (C_past * ((N n : ℝ))⁻¹) * B_M +
              C_H * ((4 * (m : ℝ) * ‖φ‖ + (((t : ℝ) - (s : ℝ)) + 1) *
                (C_gen_jump + C_gen_err)) * ((N n : ℝ))⁻¹ + (2 * K_gen) * (τ n)⁻¹ +
                (((t : ℝ) - (s : ℝ)) + 1) * ((θ / 2) * (m : ℝ) * η_mut)) := by
            rw [abs_mul, abs_mul]
            exact add_le_add
              (mul_le_mul hH_diff (hMb w) (abs_nonneg _) (le_trans (abs_nonneg _) hH_diff))
              (mul_le_mul (hH_disc_bd ω) hM_diff (abs_nonneg _) hCH0)
        _ = C_N * ((N n : ℝ))⁻¹ + C_τ * (τ n)⁻¹ +
              C_H * ((((t : ℝ) - (s : ℝ)) + 1) * ((θ / 2) * (m : ℝ) * η_mut)) := by
            dsimp only [C_N, C_τ]; ring
    have hmut_small : C_H * ((((t : ℝ) - (s : ℝ)) + 1) * ((θ / 2) * (m : ℝ) * η_mut)) <
        δ_tol / 2 := by
      have h1 : C_H ≤ C_H + 1 := by linarith
      have h2 : ((t : ℝ) - (s : ℝ)) + 1 ≤ ((t : ℝ) - (s : ℝ)) + 2 := by linarith
      have h3 : (θ / 2) * (m : ℝ) ≤ (θ / 2) * (m : ℝ) + 1 := by linarith
      have hden1 : C_H + 1 ≠ 0 := (add_pos_of_nonneg_of_pos hCH0 one_pos).ne'
      have hden2 : ((t : ℝ) - (s : ℝ)) + 2 ≠ 0 :=
        (add_pos_of_nonneg_of_pos (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)) two_pos).ne'
      have hden3 : (θ / 2) * (m : ℝ) + 1 ≠ 0 :=
        (add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg hθ zero_le_two) (Nat.cast_nonneg m))
          one_pos).ne'
      have hprod_le : C_H * (((t : ℝ) - (s : ℝ)) + 1) * ((θ / 2) * (m : ℝ)) ≤
          (C_H + 1) * (((t : ℝ) - (s : ℝ)) + 2) * ((θ / 2) * (m : ℝ) + 1) :=
        mul_le_mul (mul_le_mul h1 h2 (add_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))
          zero_le_one) (by linarith)) h3 (mul_nonneg (div_nonneg hθ zero_le_two)
          (Nat.cast_nonneg m)) (mul_nonneg (by linarith) (by linarith [NNReal.coe_le_coe.mpr hst]))
      calc C_H * ((((t : ℝ) - (s : ℝ)) + 1) * ((θ / 2) * (m : ℝ) * η_mut))
          = (C_H * (((t : ℝ) - (s : ℝ)) + 1) * ((θ / 2) * (m : ℝ))) * η_mut := by ring
        _ ≤ ((C_H + 1) * (((t : ℝ) - (s : ℝ)) + 2) * ((θ / 2) * (m : ℝ) + 1)) * η_mut :=
            mul_le_mul_of_nonneg_right hprod_le hη_mut_pos.le
        _ = δ_tol / 4 := by dsimp only [η_mut]; field_simp [hden1, hden2, hden3]
        _ < δ_tol / 2 := by linarith
    have hsub_int :
        (∫ ω, Gtest (moranInterpPath (τ n) (hτ n) (hN n) (z n) ω) ∂(C n).pathLaw (x₀ n)) =
        ∫ ω, (Gtest (moranInterpPath (τ n) (hτ n) (hN n) (z n) ω) -
          H_disc ω * (F_n (ω kt) - F_n (ω ks) -
            ∑ l ∈ Finset.Ico ks kt, ((C n).expect F_n (ω l) - F_n (ω l))))
          ∂(C n).pathLaw (x₀ n) := by
      rw [integral_sub hInt_G hInt_D, hdynkin, sub_zero]
    rw [hsub_int]
    calc |∫ ω, _ ∂(C n).pathLaw (x₀ n)|
        ≤ ∫ ω, |Gtest (moranInterpPath (τ n) (hτ n) (hN n) (z n) ω) -
            H_disc ω * (F_n (ω kt) - F_n (ω ks) -
              ∑ l ∈ Finset.Ico ks kt, ((C n).expect F_n (ω l) - F_n (ω l)))|
            ∂(C n).pathLaw (x₀ n) := abs_integral_le_integral_abs
      _ ≤ ∫ _, (C_N * ((N n : ℝ))⁻¹ + C_τ * (τ n)⁻¹ +
            C_H * ((((t : ℝ) - (s : ℝ)) + 1) * ((θ / 2) * (m : ℝ) * η_mut)))
            ∂(C n).pathLaw (x₀ n) :=
          integral_mono_ae (hInt_G.sub hInt_D).abs (integrable_const _) hae_diff
      _ = C_N * ((N n : ℝ))⁻¹ + C_τ * (τ n)⁻¹ +
            C_H * ((((t : ℝ) - (s : ℝ)) + 1) * ((θ / 2) * (m : ℝ) * η_mut)) := by simp
      _ < δ_tol := by linarith

/-- Source: ethier_kurtz1986, ch. 10, sec. 4; ruggiero_walker2009_fertility, sec. 1, p. 708. -/
noncomputable def fvPathLaw {θ : ℝ} (hθ : 0 ≤ θ) (ν₀ : ProbabilityMeasure E)
    {σ : C(E × E, ℝ)} (hσ : ∀ p, 0 ≤ σ p) (μ₀ : ProbabilityMeasure E) :
    ProbabilityMeasure C(ℝ≥0, ProbabilityMeasure E) :=
  Classical.choose ((Classical.choose_spec (fvPathLaw_exists_uniform hθ ν₀ hσ)).2 μ₀)

/-- Source: ethier_kurtz1986, ch. 10, sec. 4; ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem fvPathLaw_isFVPathLaw {θ : ℝ} (hθ : 0 ≤ θ) (ν₀ : ProbabilityMeasure E)
    {σ : C(E × E, ℝ)} (hσ : ∀ p, 0 ≤ σ p) (μ₀ : ProbabilityMeasure E) :
    IsFVPathLaw θ ν₀ σ (Measure.dirac μ₀) (fvPathLaw hθ ν₀ hσ μ₀ : Measure _) :=
  (Classical.choose_spec ((Classical.choose_spec (fvPathLaw_exists_uniform hθ ν₀ hσ)).2 μ₀)).2

/-- Source: ethier_kurtz1986, ch. 10, sec. 4; ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem continuous_fvPathLaw {θ : ℝ} (hθ : 0 ≤ θ) (ν₀ : ProbabilityMeasure E)
    {σ : C(E × E, ℝ)} (hσ : ∀ p, 0 ≤ σ p) :
    Continuous (fvPathLaw hθ ν₀ hσ) := by
  let : BorelSpace (ProbabilityMeasure E) := probabilityMeasure_borelSpace
  let : SecondCountableTopology (ProbabilityMeasure E) :=
    probabilityMeasure_secondCountableTopology
  let M_tight := Classical.choose (fvPathLaw_exists_uniform hθ ν₀ hσ)
  have hM_spec := Classical.choose_spec (fvPathLaw_exists_uniform hθ ν₀ hσ)
  have hM_compact : IsCompact M_tight := hM_spec.1
  have hmem (μ : ProbabilityMeasure E) : fvPathLaw hθ ν₀ hσ μ ∈ M_tight :=
    (Classical.choose_spec (hM_spec.2 μ)).1
  rw [continuous_iff_continuousAt]
  intro μ₀
  refine hM_compact.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall hmem) fun Q _ hQcl => ?_
  apply ProbabilityMeasure.toMeasure_injective
  refine IsFVPathLaw.unique hθ ⟨Q.prop, ?_, ?_⟩ (fvPathLaw_isFVPathLaw hθ ν₀ hσ μ₀)
  · have : IsProbabilityMeasure ((Q : Measure C(ℝ≥0, ProbabilityMeasure E)).map fun w => w 0) :=
      (Measure.isProbabilityMeasure_map_iff
        (ContinuousMap.measurable_eval (0 : ℝ≥0)).aemeasurable).mpr Q.prop
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro F
    rw [integral_map (ContinuousMap.measurable_eval 0).aemeasurable
      F.continuous.aestronglyMeasurable, integral_dirac]
    let F0 : C(ℝ≥0, ProbabilityMeasure E) →ᵇ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun w => F (w 0)) (F.continuous.comp (continuous_eval_const 0)) ‖F‖
        (fun w => F.norm_coe_le_norm (w 0))
    have hcl : MapClusterPt (∫ w, F0 w ∂(Q : Measure C(ℝ≥0, ProbabilityMeasure E))) (𝓝 μ₀)
        (fun μ => ∫ w, F0 w ∂(fvPathLaw hθ ν₀ hσ μ : Measure C(ℝ≥0, ProbabilityMeasure E))) :=
      hQcl.map (ProbabilityMeasure.continuous_integral_boundedContinuousFunction F0).continuousAt
        tendsto_map
    have hval (μ : ProbabilityMeasure E) :
        (∫ w, F0 w ∂(fvPathLaw hθ ν₀ hσ μ : Measure C(ℝ≥0, ProbabilityMeasure E))) = F μ := by
      have h1 := integral_map (ContinuousMap.measurable_eval 0).aemeasurable
        F.continuous.aestronglyMeasurable
        (μ := (fvPathLaw hθ ν₀ hσ μ : Measure C(ℝ≥0, ProbabilityMeasure E)))
      rw [(fvPathLaw_isFVPathLaw hθ ν₀ hσ μ).init, integral_dirac] at h1
      exact h1.symm
    have hlim : Tendsto
        (fun μ => ∫ w, F0 w ∂(fvPathLaw hθ ν₀ hσ μ : Measure C(ℝ≥0, ProbabilityMeasure E)))
        (𝓝 μ₀) (𝓝 (F μ₀)) := by
      simp_rw [hval]; exact F.continuous.continuousAt
    exact eq_of_nhds_neBot (ClusterPt.mono hcl hlim)
  · intro k u H s t hu hst m φ
    let G := fvMartingaleTest θ ν₀ σ u H s t hst φ
    have hcl : MapClusterPt (∫ w, G w ∂(Q : Measure C(ℝ≥0, ProbabilityMeasure E))) (𝓝 μ₀)
        (fun μ => ∫ w, G w ∂(fvPathLaw hθ ν₀ hσ μ : Measure C(ℝ≥0, ProbabilityMeasure E))) :=
      hQcl.map (ProbabilityMeasure.continuous_integral_boundedContinuousFunction G).continuousAt
        tendsto_map
    have hzero (μ : ProbabilityMeasure E) :
        (∫ w, G w ∂(fvPathLaw hθ ν₀ hσ μ : Measure C(ℝ≥0, ProbabilityMeasure E))) = 0 :=
      (fvPathLaw_isFVPathLaw hθ ν₀ hσ μ).martingale k u H s t hu hst m φ
    have hlim : Tendsto
        (fun μ => ∫ w, G w ∂(fvPathLaw hθ ν₀ hσ μ : Measure C(ℝ≥0, ProbabilityMeasure E)))
        (𝓝 μ₀) (𝓝 0) := by
      simp_rw [hzero]; exact tendsto_const_nhds
    exact eq_of_nhds_neBot (ClusterPt.mono hcl hlim)

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
private theorem measure_map_bind {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) {κ : α → Measure β} (hκ : Measurable κ)
    {f : β → γ} (hf : Measurable f) :
    (μ.bind κ).map f = μ.bind (fun a => (κ a).map f) := by
  have hm : Measurable (fun a => (κ a).map f) := (Measure.measurable_map f hf).comp hκ
  ext s hs
  rw [Measure.map_apply hf hs, Measure.bind_apply (hf hs) hκ.aemeasurable,
    Measure.bind_apply hs hm.aemeasurable]
  exact lintegral_congr fun a => (Measure.map_apply hf hs).symm

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
private theorem integral_bind_of_bounded {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] {κ : α → Measure β} (hκ : Measurable κ)
    (hκp : ∀ a, IsProbabilityMeasure (κ a)) {f : β → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ y, |f y| ≤ B) :
    (∫ y, f y ∂(μ.bind κ)) = ∫ a, (∫ y, f y ∂κ a) ∂μ := by
  have hbp : IsProbabilityMeasure (μ.bind κ) := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ hκ.aemeasurable]
    have h1 (a : α) : κ a Set.univ = 1 := (hκp a).measure_univ
    simp [h1]
  have hg_nn : ∀ y, 0 ≤ f y + B := fun y => by linarith [(abs_le.mp (hB y)).1]
  have hgm : Measurable (fun y => f y + B) := hf.add measurable_const
  have hInt_f_bind : Integrable f (μ.bind κ) :=
    (integrable_const B).mono' hf.aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hB y)
  have hInt_f_k (a : α) : Integrable f (κ a) := by
    have := hκp a
    exact (integrable_const B).mono' hf.aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hB y)
  have hInt_g_k (a : α) : Integrable (fun y => f y + B) (κ a) := by
    have := hκp a
    exact (hInt_f_k a).add (integrable_const B)
  have hI_g_nn (a : α) : 0 ≤ ∫ y, (f y + B) ∂κ a := integral_nonneg hg_nn
  have hI_g_eq (a : α) :
      ENNReal.ofReal (∫ y, (f y + B) ∂κ a) = ∫⁻ y, ENNReal.ofReal (f y + B) ∂κ a :=
    ofReal_integral_eq_lintegral_ofReal (hInt_g_k a) (Eventually.of_forall hg_nn)
  have hI_g_meas : Measurable (fun a => ∫ y, (f y + B) ∂κ a) := by
    have h1 : (fun a => ∫ y, (f y + B) ∂κ a) =
        fun a => (∫⁻ y, ENNReal.ofReal (f y + B) ∂κ a).toReal := by
      funext a
      rw [← hI_g_eq a, ENNReal.toReal_ofReal (hI_g_nn a)]
    rw [h1]
    exact ((Measure.measurable_lintegral hgm.ennreal_ofReal).comp hκ).ennreal_toReal
  have hI_f_meas : Measurable (fun a => ∫ y, f y ∂κ a) := by
    have h1 : (fun a => ∫ y, f y ∂κ a) = fun a => (∫ y, (f y + B) ∂κ a) - B := by
      funext a
      have := hκp a
      rw [integral_add (hInt_f_k a) (integrable_const B), integral_const]
      simp [Measure.real]
    rw [h1]
    exact hI_g_meas.sub measurable_const
  have hI_f_int : Integrable (fun a => ∫ y, f y ∂κ a) μ :=
    (integrable_const B).mono' hI_f_meas.aestronglyMeasurable
      (Eventually.of_forall fun a => by
        have := hκp a
        rw [Real.norm_eq_abs]
        calc |∫ y, f y ∂κ a| ≤ ∫ y, |f y| ∂κ a := abs_integral_le_integral_abs
          _ ≤ ∫ _, B ∂κ a := integral_mono (hInt_f_k a).abs (integrable_const B) hB
          _ = B := by simp)
  have hmain : (∫ y, (f y + B) ∂(μ.bind κ)) = ∫ a, (∫ y, (f y + B) ∂κ a) ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nn) hgm.aestronglyMeasurable,
      Measure.lintegral_bind hκ.aemeasurable hgm.ennreal_ofReal.aemeasurable]
    simp_rw [← hI_g_eq]
    rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hI_g_nn)
      hI_g_meas.aestronglyMeasurable]
  have hL : (∫ y, (f y + B) ∂(μ.bind κ)) = (∫ y, f y ∂(μ.bind κ)) + B := by
    rw [integral_add hInt_f_bind (integrable_const B), integral_const]
    simp [Measure.real]
  have hR : (∫ a, (∫ y, (f y + B) ∂κ a) ∂μ) = (∫ a, (∫ y, f y ∂κ a) ∂μ) + B := by
    have h1 : (fun a => ∫ y, (f y + B) ∂κ a) = fun a => (∫ y, f y ∂κ a) + B := by
      funext a
      have := hκp a
      rw [integral_add (hInt_f_k a) (integrable_const B), integral_const]
      simp [Measure.real]
    rw [h1, integral_add hI_f_int (integrable_const B), integral_const]
    simp [Measure.real]
  linarith

/-- Source: ethier_kurtz1986, ch. 10, sec. 4; ruggiero_walker2009_fertility, sec. 1, p. 708. -/
noncomputable def fvSemigroup {θ : ℝ} (hθ : 0 ≤ θ) (ν₀ : ProbabilityMeasure E)
    {σ : C(E × E, ℝ)} (hσ : ∀ p, 0 ≤ σ p) (t : ℝ≥0) (μ₀ : ProbabilityMeasure E) :
    Measure (ProbabilityMeasure E) :=
  (fvPathLaw hθ ν₀ hσ μ₀ : Measure C(ℝ≥0, ProbabilityMeasure E)).map (fun w => w t)

/-- Source: ethier_kurtz1986, ch. 10, sec. 4; ruggiero_walker2009_fertility, sec. 1, p. 708. -/
noncomputable def fvPathLawInit {θ : ℝ} (hθ : 0 ≤ θ) (ν₀ : ProbabilityMeasure E)
    {σ : C(E × E, ℝ)} (hσ : ∀ p, 0 ≤ σ p) (Λ₀ : Measure (ProbabilityMeasure E)) :
    Measure C(ℝ≥0, ProbabilityMeasure E) :=
  Λ₀.bind (fun μ => (fvPathLaw hθ ν₀ hσ μ : Measure C(ℝ≥0, ProbabilityMeasure E)))

/-- Source: ethier_kurtz1986, ch. 10, sec. 4; ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem measurable_fvPathLaw_coe {θ : ℝ} (hθ : 0 ≤ θ) (ν₀ : ProbabilityMeasure E)
    {σ : C(E × E, ℝ)} (hσ : ∀ p, 0 ≤ σ p) :
    Measurable (fun μ : ProbabilityMeasure E =>
      (fvPathLaw hθ ν₀ hσ μ : Measure C(ℝ≥0, ProbabilityMeasure E))) := by
  let : BorelSpace (ProbabilityMeasure E) := probabilityMeasure_borelSpace
  let : SecondCountableTopology (ProbabilityMeasure E) :=
    probabilityMeasure_secondCountableTopology
  have hcont : Continuous (fvPathLaw hθ ν₀ hσ) := continuous_fvPathLaw hθ ν₀ hσ
  obtain ⟨g, _, hginj⟩ := exists_separating_unit_seq (E := E)
  let Φ : ProbabilityMeasure E → (ℕ → ℝ) := fun μ q => ∫ x, g q x ∂(μ : Measure E)
  have hΦ_cont : Continuous Φ := continuous_pi fun q => continuous_integral_continuousMap (g q)
  let eΦ : ProbabilityMeasure E ≃ₜ Set.range Φ :=
    (Continuous.subtype_mk hΦ_cont (fun μ => Set.mem_range_self μ)).homeoOfEquivCompactToT2
      (f := Equiv.ofInjective Φ hginj)
  have hborel_le : borel (ProbabilityMeasure E) ≤
      MeasurableSpace.comap Φ (MeasurableSpace.pi : MeasurableSpace (ℕ → ℝ)) := by
    refine MeasurableSpace.generateFrom_le fun U hU => ?_
    have hopen_im : IsOpen (eΦ '' U) := eΦ.isOpenMap U hU
    rw [isOpen_induced_iff] at hopen_im
    obtain ⟨V, hV_open, hV_eq⟩ := hopen_im
    refine ⟨V, hV_open.measurableSet, ?_⟩
    ext μ
    constructor
    · intro hμ
      have hmem : eΦ μ ∈ eΦ '' U := by
        rw [← hV_eq]; exact hμ
      rcases hmem with ⟨ν, hν, heq⟩
      exact (eΦ.injective heq) ▸ hν
    · intro hμ
      have hmem : eΦ μ ∈ Subtype.val ⁻¹' V := by
        rw [hV_eq]; exact Set.mem_image_of_mem eΦ hμ
      exact hmem
  let 𝒞 : Set (Set C(ℝ≥0, ProbabilityMeasure E)) :=
    {s | ∃ (m : ℕ) (t : Fin m → ℝ≥0) (q : Fin m → ℕ) (c : Fin m → ℝ),
      s = ⋂ i : Fin m, {w : C(ℝ≥0, ProbabilityMeasure E) | Φ (w (t i)) (q i) < c i}}
  have h𝒞_pi : IsPiSystem 𝒞 := by
    rintro s₁ ⟨m₁, t₁, q₁, c₁, rfl⟩ s₂ ⟨m₂, t₂, q₂, c₂, rfl⟩ _
    refine ⟨m₁ + m₂, Fin.append t₁ t₂, Fin.append q₁ q₂, Fin.append c₁ c₂, ?_⟩
    ext w
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro ⟨h1, h2⟩ k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simpa using h1 i
      · simpa using h2 j
    · intro h
      exact ⟨fun i => by simpa using h (Fin.castAdd m₂ i),
        fun j => by simpa using h (Fin.natAdd m₁ j)⟩
  have h𝒞_gen : (ContinuousMap.measurableSpace : MeasurableSpace C(ℝ≥0, ProbabilityMeasure E)) =
      MeasurableSpace.generateFrom 𝒞 := by
    refine le_antisymm ?_ ?_
    · change borel C(ℝ≥0, ProbabilityMeasure E) ≤ _
      rw [ContinuousMap.borel_eq_iSup_comap_eval]
      refine iSup_le fun t => ?_
      refine (MeasurableSpace.comap_mono hborel_le).trans ?_
      rw [MeasurableSpace.comap_comp, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun q => ?_
      rw [MeasurableSpace.comap_comp, BorelSpace.measurable_eq (α := ℝ),
        borel_eq_generateFrom_Iio ℝ, MeasurableSpace.comap_generateFrom]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom
        ⟨1, fun _ => t, fun _ => q, fun _ => c, ?_⟩
      ext w
      simp [Set.mem_ofPred_eq]
    · refine MeasurableSpace.generateFrom_le ?_
      rintro s ⟨m, t, q, c, rfl⟩
      refine MeasurableSet.iInter fun i => ?_
      have hopen : IsOpen {w : C(ℝ≥0, ProbabilityMeasure E) | Φ (w (t i)) (q i) < c i} :=
        isOpen_Iio.preimage ((continuous_integral_continuousMap (g (q i))).comp
          (continuous_eval_const (t i)))
      exact hopen.measurableSet
  rw [measurable_iff_comap_le, Measure.instMeasurableSpace, MeasurableSpace.comap_iSup]
  refine iSup_le fun s => ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun hs => ?_
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  refine MeasurableSpace.induction_on_inter
    (C := fun t _ => Measurable (fun μ : ProbabilityMeasure E =>
      (fvPathLaw hθ ν₀ hσ μ : Measure C(ℝ≥0, ProbabilityMeasure E)) t))
    (s := 𝒞) h𝒞_gen h𝒞_pi ?_ ?_ ?_ ?_ s hs
  · simp only [measure_empty]
    exact measurable_const
  · rintro s ⟨m, t, q, c, rfl⟩
    let s0 : Set C(ℝ≥0, ProbabilityMeasure E) :=
      ⋂ i : Fin m, {w : C(ℝ≥0, ProbabilityMeasure E) | Φ (w (t i)) (q i) < c i}
    have hs0_m : MeasurableSet s0 :=
      MeasurableSet.iInter fun i =>
        (isOpen_Iio.preimage ((continuous_integral_continuousMap (g (q i))).comp
          (continuous_eval_const (t i)))).measurableSet
    let a (i : Fin m) (n : ℕ) (w : C(ℝ≥0, ProbabilityMeasure E)) : ℝ :=
      min (((n : ℝ) + 1) * max (c i - Φ (w (t i)) (q i)) 0) 1
    have ha_nn (i : Fin m) (n : ℕ) (w : C(ℝ≥0, ProbabilityMeasure E)) : 0 ≤ a i n w :=
      le_min (mul_nonneg (add_nonneg (Nat.cast_nonneg n) zero_le_one) (le_max_right _ _))
        zero_le_one
    have ha_le1 (i : Fin m) (n : ℕ) (w : C(ℝ≥0, ProbabilityMeasure E)) : a i n w ≤ 1 :=
      min_le_right _ _
    have ha_cont (i : Fin m) (n : ℕ) : Continuous (a i n) :=
      (continuous_const.mul ((continuous_const.sub
        ((continuous_integral_continuousMap (g (q i))).comp
          (continuous_eval_const (t i)))).max continuous_const)).min continuous_const
    let F (n : ℕ) : C(ℝ≥0, ProbabilityMeasure E) →ᵇ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun w => ∏ i : Fin m, a i n w)
        (continuous_finsetProd _ fun i _ => ha_cont i n)
        1
        (fun w => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => ha_nn i n w)]
          exact Finset.prod_le_one₀ (fun i _ => ha_nn i n w) (fun i _ => ha_le1 i n w))
    have hF_nn (n : ℕ) (w : C(ℝ≥0, ProbabilityMeasure E)) : 0 ≤ F n w := by
      change 0 ≤ ∏ i : Fin m, a i n w
      exact Finset.prod_nonneg fun i _ => ha_nn i n w
    have hF_le1 (n : ℕ) (w : C(ℝ≥0, ProbabilityMeasure E)) : F n w ≤ 1 := by
      change (∏ i : Fin m, a i n w) ≤ 1
      exact Finset.prod_le_one₀ (fun i _ => ha_nn i n w) (fun i _ => ha_le1 i n w)
    have hF_mono : Monotone fun n w => ENNReal.ofReal (F n w) := by
      intro n₁ n₂ hle w
      refine ENNReal.ofReal_le_ofReal ?_
      change (∏ i : Fin m, a i n₁ w) ≤ ∏ i : Fin m, a i n₂ w
      refine Finset.prod_le_prod₀ (fun i _ => ha_nn i n₁ w) fun i _ => ?_
      refine min_le_min_right 1 ?_
      exact mul_le_mul_of_nonneg_right
        (add_le_add (Nat.cast_le.mpr hle) le_rfl) (le_max_right _ _)
    have hF_iSup (w : C(ℝ≥0, ProbabilityMeasure E)) :
        (⨆ n : ℕ, ENNReal.ofReal (F n w)) = s0.indicator 1 w := by
      by_cases hw : w ∈ s0
      · rw [Set.indicator_of_mem hw, Pi.one_apply]
        have hlt (i : Fin m) : 0 < c i - Φ (w (t i)) (q i) :=
          sub_pos.mpr ((Set.mem_iInter.mp hw) i)
        have hex (i : Fin m) : ∃ N : ℕ, (c i - Φ (w (t i)) (q i))⁻¹ ≤ (N : ℝ) :=
          exists_nat_ge _
        choose N hN using hex
        let Nmax : ℕ := Finset.univ.sup N
        have hFN : F Nmax w = 1 := by
          change (∏ i : Fin m, a i Nmax w) = 1
          refine Finset.prod_eq_one fun i _ => ?_
          have hge1 : 1 ≤ ((Nmax : ℝ) + 1) * max (c i - Φ (w (t i)) (q i)) 0 := by
            rw [max_eq_left (hlt i).le]
            have hNi : (N i : ℝ) ≤ (Nmax : ℝ) :=
              Nat.cast_le.mpr (Finset.le_sup (f := N) (Finset.mem_univ i))
            have h1 : (c i - Φ (w (t i)) (q i))⁻¹ ≤ (Nmax : ℝ) + 1 := by linarith [hN i]
            calc (1 : ℝ) = (c i - Φ (w (t i)) (q i))⁻¹ * (c i - Φ (w (t i)) (q i)) :=
                  (inv_mul_cancel₀ (hlt i).ne').symm
              _ ≤ ((Nmax : ℝ) + 1) * (c i - Φ (w (t i)) (q i)) :=
                  mul_le_mul_of_nonneg_right h1 (hlt i).le
          exact min_eq_right hge1
        refine le_antisymm ?_ ?_
        · exact iSup_le fun n => (ENNReal.ofReal_le_ofReal (hF_le1 n w)).trans_eq ENNReal.ofReal_one
        · refine le_iSup_of_le Nmax ?_
          rw [hFN, ENNReal.ofReal_one]
      · rw [Set.indicator_of_notMem hw]
        have hex : ∃ i : Fin m, ¬ Φ (w (t i)) (q i) < c i := by
          by_contra hall; push Not at hall
          exact hw (Set.mem_iInter.mpr hall)
        obtain ⟨i₀, hi₀⟩ := hex
        have hle : c i₀ - Φ (w (t i₀)) (q i₀) ≤ 0 := by linarith
        refine le_antisymm (iSup_le fun n => ?_) bot_le
        have h0 : F n w = 0 := by
          change (∏ i : Fin m, a i n w) = 0
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          simp [a, max_eq_right hle]
        rw [h0, ENNReal.ofReal_zero]
    have hfun : (fun μ : ProbabilityMeasure E =>
        (fvPathLaw hθ ν₀ hσ μ : Measure C(ℝ≥0, ProbabilityMeasure E)) s0) =
        fun μ => ⨆ n : ℕ,
          ENNReal.ofReal (∫ w, F n w ∂(fvPathLaw hθ ν₀ hσ μ : Measure _)) := by
      funext μ
      rw [← lintegral_indicator_one hs0_m]
      have hrew : (fun w => s0.indicator (1 : C(ℝ≥0, ProbabilityMeasure E) → ℝ≥0∞) w) =
          fun w => ⨆ n : ℕ, ENNReal.ofReal (F n w) := funext fun w => (hF_iSup w).symm
      rw [hrew, lintegral_iSup (fun n => (F n).continuous.measurable.ennreal_ofReal) hF_mono]
      refine iSup_congr fun n => ?_
      have hInt : Integrable (F n) (fvPathLaw hθ ν₀ hσ μ : Measure _) :=
        (integrable_const ‖F n‖).mono' (F n).continuous.aestronglyMeasurable
          (Eventually.of_forall fun w => (F n).norm_coe_le_norm w)
      exact (ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall (hF_nn n))).symm
    change Measurable (fun μ : ProbabilityMeasure E =>
      (fvPathLaw hθ ν₀ hσ μ : Measure C(ℝ≥0, ProbabilityMeasure E)) s0)
    rw [hfun]
    exact Measurable.iSup fun n =>
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction (F n)).comp
        hcont).measurable.ennreal_ofReal
  · intro t ht htm
    have hfun : (fun μ : ProbabilityMeasure E =>
        (fvPathLaw hθ ν₀ hσ μ : Measure C(ℝ≥0, ProbabilityMeasure E)) tᶜ) =
        fun μ => 1 - (fvPathLaw hθ ν₀ hσ μ : Measure C(ℝ≥0, ProbabilityMeasure E)) t := by
      funext μ
      rw [measure_compl ht (measure_ne_top _ _), measure_univ]
    rw [hfun]
    exact measurable_const.sub htm
  · intro f hdisj hf hfm
    have hfun : (fun μ : ProbabilityMeasure E =>
        (fvPathLaw hθ ν₀ hσ μ : Measure C(ℝ≥0, ProbabilityMeasure E)) (⋃ n, f n)) =
        fun μ => ⨆ s : Finset ℕ, ∑ n ∈ s,
          (fvPathLaw hθ ν₀ hσ μ : Measure C(ℝ≥0, ProbabilityMeasure E)) (f n) := by
      funext μ
      rw [measure_iUnion hdisj hf, ENNReal.tsum_eq_iSup_sum]
    rw [hfun]
    exact Measurable.iSup fun F => Finset.measurable_sum F fun n _ => hfm n

/-- Source: ethier_kurtz1986, ch. 10, sec. 4; ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem fvPathLawInit_isFVPathLaw {θ : ℝ} (hθ : 0 ≤ θ) (ν₀ : ProbabilityMeasure E)
    {σ : C(E × E, ℝ)} (hσ : ∀ p, 0 ≤ σ p) (Λ₀ : Measure (ProbabilityMeasure E))
    [IsProbabilityMeasure Λ₀] :
    IsFVPathLaw θ ν₀ σ Λ₀ (fvPathLawInit hθ ν₀ hσ Λ₀) := by
  let : BorelSpace (ProbabilityMeasure E) := probabilityMeasure_borelSpace
  let : SecondCountableTopology (ProbabilityMeasure E) :=
    probabilityMeasure_secondCountableTopology
  have hm := measurable_fvPathLaw_coe hθ ν₀ hσ
  have hprob : IsProbabilityMeasure (fvPathLawInit hθ ν₀ hσ Λ₀) := by
    refine ⟨?_⟩
    unfold fvPathLawInit
    rw [Measure.bind_apply MeasurableSet.univ hm.aemeasurable]
    simp
  refine ⟨hprob, ?_, ?_⟩
  · unfold fvPathLawInit
    rw [measure_map_bind Λ₀ hm (ContinuousMap.measurable_eval (0 : ℝ≥0))]
    have hdir : (fun μ : ProbabilityMeasure E =>
        (fvPathLaw hθ ν₀ hσ μ : Measure C(ℝ≥0, ProbabilityMeasure E)).map (fun w => w (0 : ℝ≥0))) =
        Measure.dirac := by
      funext μ; exact (fvPathLaw_isFVPathLaw hθ ν₀ hσ μ).init
    rw [hdir]
    exact Measure.bind_dirac
  · intro k u H s t hu hst m φ
    let G := fvMartingaleTest θ ν₀ σ u H s t hst φ
    change (∫ w, G w ∂Λ₀.bind (fun μ =>
      (fvPathLaw hθ ν₀ hσ μ : Measure C(ℝ≥0, ProbabilityMeasure E)))) = 0
    rw [integral_bind_of_bounded Λ₀ hm (fun μ => (fvPathLaw hθ ν₀ hσ μ).prop)
      G.continuous.measurable (B := ‖G‖) (fun w => by
        rw [← Real.norm_eq_abs]; exact G.norm_coe_le_norm w)]
    have h0 (μ : ProbabilityMeasure E) :
        (∫ w, G w ∂(fvPathLaw hθ ν₀ hσ μ : Measure C(ℝ≥0, ProbabilityMeasure E))) = 0 :=
      (fvPathLaw_isFVPathLaw hθ ν₀ hσ μ).martingale k u H s t hu hst m φ
    simp [h0]

end FVMoranExistence

/-! ## Exact stationarity of Dirichlet and fertility-tilted Dirichlet process laws -/

section FVStationaryDistributions

variable {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Source: ethier_kurtz1986, ch. 10, sec. 4; ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem fvPathLawInit_marginal_stationary {θ : ℝ} (hθ : 0 ≤ θ) (ν₀ : ProbabilityMeasure E)
    {σ : C(E × E, ℝ)} (hσ : ∀ p, 0 ≤ σ p) (Λ : Measure (ProbabilityMeasure E))
    [IsProbabilityMeasure Λ]
    (hinv : ∀ (m : ℕ) (φ : C(Fin m → E, ℝ)), (∫ μ, fvGenerator θ ν₀ σ φ μ ∂Λ) = 0)
    (T : ℝ≥0) :
    (fvPathLawInit hθ ν₀ hσ Λ).map (fun w => w T) = Λ := by
  let : BorelSpace (ProbabilityMeasure E) := probabilityMeasure_borelSpace
  let : SecondCountableTopology (ProbabilityMeasure E) :=
    probabilityMeasure_secondCountableTopology
  let P := fvPathLawInit hθ ν₀ hσ Λ
  have hP : IsFVPathLaw θ ν₀ σ Λ P := fvPathLawInit_isFVPathLaw hθ ν₀ hσ Λ
  let : IsProbabilityMeasure P := hP.prob
  -- Define `D n r ψ = E_P[cylEval ψ (w r)] - E_Λ[cylEval ψ]` and apply `fvMomentDiff_eq_zero`.
  let D (n : ℕ) (r : ℝ) (ψ : C(Fin n → E, ℝ)) : ℝ :=
    (∫ w, cylEval ψ (w r.toNNReal) ∂P) - ∫ μ, cylEval ψ μ ∂Λ
  have hD0 (n : ℕ) (ψ : C(Fin n → E, ℝ)) : D n 0 ψ = 0 := by
    simp only [D, Real.toNNReal_zero]
    have h1 := integral_map (ContinuousMap.measurable_eval (0 : ℝ≥0)).aemeasurable
      (continuous_cylEval ψ).aestronglyMeasurable (μ := P)
    rw [hP.init] at h1
    rw [← h1, sub_self]
  have hD_bd (n : ℕ) (r : ℝ) (ψ : C(Fin n → E, ℝ)) (_ : r ∈ Set.Icc (0 : ℝ) (T : ℝ)) :
      |D n r ψ| ≤ 2 * ‖ψ‖ := by
    have hIntP : Integrable (fun w : C(ℝ≥0, ProbabilityMeasure E) => cylEval ψ (w r.toNNReal)) P :=
      (integrable_const ‖ψ‖).mono'
        ((continuous_cylEval ψ).comp (continuous_eval_const r.toNNReal)).aestronglyMeasurable
        (Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs]
          exact abs_cylEval_le (norm_nonneg ψ) (fun x => by
            rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm ψ x) _)
    have hIntΛ : Integrable (cylEval ψ) Λ :=
      (continuous_cylEval ψ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hPbd : |∫ w, cylEval ψ (w r.toNNReal) ∂P| ≤ ‖ψ‖ :=
      abs_integral_le_integral_abs.trans <|
        (integral_mono hIntP.abs (integrable_const ‖ψ‖) fun w =>
          abs_cylEval_le (norm_nonneg ψ) (fun x => by
            rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm ψ x) _).trans_eq
          (by simp)
    have hΛbd : |∫ μ, cylEval ψ μ ∂Λ| ≤ ‖ψ‖ :=
      abs_integral_le_integral_abs.trans <|
        (integral_mono hIntΛ.abs (integrable_const ‖ψ‖) fun μ =>
          abs_cylEval_le (norm_nonneg ψ) (fun x => by
            rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm ψ x) _).trans_eq
          (by simp)
    calc |D n r ψ| ≤ |∫ w, cylEval ψ (w r.toNNReal) ∂P| + |∫ μ, cylEval ψ μ ∂Λ| := abs_sub _ _
      _ ≤ ‖ψ‖ + ‖ψ‖ := add_le_add hPbd hΛbd
      _ = 2 * ‖ψ‖ := by ring
  have hD_cont (n : ℕ) (ψ : C(Fin n → E, ℝ)) :
      ContinuousOn (fun r => D n r ψ) (Set.Icc (0 : ℝ) (T : ℝ)) := by
    have hc : Continuous (fun r : ℝ => ∫ w, cylEval ψ (w r.toNNReal) ∂P) := by
      refine continuous_of_dominated (bound := fun _ => ‖ψ‖) ?_ ?_ (integrable_const _) ?_
      · intro r
        exact ((continuous_cylEval ψ).comp (continuous_eval_const r.toNNReal)).aestronglyMeasurable
      · intro r
        exact Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs]
          exact abs_cylEval_le (norm_nonneg ψ) (fun x => by
            rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm ψ x) _
      · exact Eventually.of_forall fun w =>
          (continuous_cylEval ψ).comp (w.continuous.comp continuous_real_toNNReal)
    exact (hc.sub continuous_const).continuousOn
  have hD_smul (n : ℕ) (r c : ℝ) (ψ : C(Fin n → E, ℝ)) : D n r (c • ψ) = c * D n r ψ := by
    have hcyl (μ : ProbabilityMeasure E) : cylEval (c • ψ) μ = c * cylEval ψ μ := by
      unfold cylEval; exact integral_const_mul c _
    simp only [D, hcyl, integral_const_mul]; ring
  have hD_eq0 (ψ : C(Fin 0 → E, ℝ)) (r : ℝ) (_ : r ∈ Set.Icc (0 : ℝ) (T : ℝ)) : D 0 r ψ = 0 := by
    have hc (μ : ProbabilityMeasure E) : cylEval ψ μ = ψ Fin.elim0 := by
      unfold cylEval
      have : (fun x : Fin 0 → E => ψ x) = fun _ => ψ Fin.elim0 := by
        funext x; congr 1; funext i; exact Fin.elim0 i
      rw [this, integral_const]; simp [Measure.real]
    simp only [D, hc, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
      sub_self]
  have hD_eq_succ (n : ℕ) (ψ : C(Fin (n + 1) → E, ℝ)) (r : ℝ)
      (hr : r ∈ Set.Icc (0 : ℝ) (T : ℝ)) :
      D (n + 1) r ψ = ∫ v in (0 : ℝ)..r,
        (-(((n + 1 : ℝ) * n + θ * (n + 1 : ℝ)) / 2) * D (n + 1) v ψ +
          ((1 / 2 : ℝ) * ∑ j : Fin (n + 1),
              ∑ i ∈ (Finset.univ.erase j).attach,
                D n v (dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 ψ) +
            (θ / 2) * ∑ j : Fin (n + 1), D n v (dropMutCoord ν₀ j ψ) +
            ∑ j : Fin (n + 1),
              (D (n + 2) v (selAddCoord σ j ψ) -
                D ((n + 1) + 2) v (tensorCyl ψ (pairCyl σ))))) := by
    have hr0 : 0 ≤ r := hr.1
    let r' : ℝ≥0 := r.toNNReal
    have hr'_coe : (r' : ℝ) = r := Real.coe_toNNReal r hr0
    have hm := hP.martingale 0 Fin.elim0 (ContinuousMap.const _ (1 : ℝ)) 0 r'
      (fun j => Fin.elim0 j) bot_le (n + 1) ψ
    simp only [ContinuousMap.const_apply, one_mul, NNReal.coe_zero, hr'_coe] at hm
    let K : ℝ := (((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) + |θ| * (n + 1 : ℕ) +
      2 * (n + 1 : ℕ) * ‖σ‖) * ‖ψ‖
    have hInt_cyl (q : ℝ≥0) : Integrable (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
        cylEval ψ (w q)) P :=
      (integrable_const ‖ψ‖).mono'
        ((continuous_cylEval ψ).comp (continuous_eval_const q)).aestronglyMeasurable
        (Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs]
          exact abs_cylEval_le (norm_nonneg ψ) (fun x => by
            rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm ψ x) _)
    have hjoint_cont : Continuous (fun p : C(ℝ≥0, ProbabilityMeasure E) × ℝ =>
        fvGenerator θ ν₀ σ ψ (p.1 p.2.toNNReal)) :=
      (continuous_fvGenerator θ ν₀ σ ψ).comp
        (continuous_eval.comp (continuous_fst.prodMk
          (continuous_real_toNNReal.comp continuous_snd)))
    have hjoint_Int : Integrable (fun p : C(ℝ≥0, ProbabilityMeasure E) × ℝ =>
        fvGenerator θ ν₀ σ ψ (p.1 p.2.toNNReal))
        (P.prod (volume.restrict (Set.Ioc (0 : ℝ) r))) := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) r)) :=
        isFiniteMeasure_restrict.mpr (by simp)
      exact (integrable_const K).mono' hjoint_cont.aestronglyMeasurable
        (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs]; exact abs_fvGenerator_le θ ν₀ σ ψ _)
    have hInt_gen : Integrable (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
        ∫ v in (0 : ℝ)..r, fvGenerator θ ν₀ σ ψ (w v.toNNReal)) P := by
      have hrew : (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
          ∫ v in (0 : ℝ)..r, fvGenerator θ ν₀ σ ψ (w v.toNNReal)) =
          fun w => ∫ v in Set.Ioc (0 : ℝ) r, fvGenerator θ ν₀ σ ψ (w v.toNNReal) := by
        funext w; exact intervalIntegral.integral_of_le hr0
      rw [hrew]; exact hjoint_Int.integral_prod_left
    have hInt_cyl_sub : Integrable (fun w : C(ℝ≥0, ProbabilityMeasure E) =>
        cylEval ψ (w r') - cylEval ψ (w 0)) P := (hInt_cyl r').sub (hInt_cyl 0)
    rw [integral_sub hInt_cyl_sub hInt_gen, integral_sub (hInt_cyl r') (hInt_cyl 0)] at hm
    have hfub : (∫ w, (∫ v in (0 : ℝ)..r, fvGenerator θ ν₀ σ ψ (w v.toNNReal)) ∂P) =
        ∫ v in (0 : ℝ)..r, ∫ w, fvGenerator θ ν₀ σ ψ (w v.toNNReal) ∂P := by
      simp_rw [intervalIntegral.integral_of_le hr0]
      exact integral_integral_swap hjoint_Int
    have hinit_eq : (∫ w, cylEval ψ (w 0) ∂P) = ∫ μ, cylEval ψ μ ∂Λ := by
      have h1 := integral_map (ContinuousMap.measurable_eval (0 : ℝ≥0)).aemeasurable
        (continuous_cylEval ψ).aestronglyMeasurable (μ := P)
      rw [hP.init] at h1; exact h1.symm
    have hstep : D (n + 1) r ψ = ∫ v in (0 : ℝ)..r,
        ((∫ w, fvGenerator θ ν₀ σ ψ (w v.toNNReal) ∂P) - ∫ μ, fvGenerator θ ν₀ σ ψ μ ∂Λ) := by
      have h0Λ := hinv (n + 1) ψ
      simp_rw [h0Λ, sub_zero]
      change (∫ w, cylEval ψ (w r') ∂P) - ∫ μ, cylEval ψ μ ∂Λ = _
      linarith
    rw [hstep]
    refine intervalIntegral.integral_congr fun v _ => ?_
    have hgen_expand (μ : ProbabilityMeasure E) :
        fvGenerator θ ν₀ σ ψ μ =
          -(((n + 1 : ℝ) * n + θ * (n + 1 : ℝ)) / 2) * cylEval ψ μ +
            ((1 / 2 : ℝ) * ∑ j : Fin (n + 1),
                ∑ i ∈ (Finset.univ.erase j).attach,
                  cylEval (dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 ψ) μ +
              (θ / 2) * ∑ j : Fin (n + 1), cylEval (dropMutCoord ν₀ j ψ) μ +
              ∑ j : Fin (n + 1),
                (cylEval (selAddCoord σ j ψ) μ -
                  cylEval (tensorCyl ψ (pairCyl σ)) μ)) := by
      unfold fvGenerator fvNeutralGen fvCoalGen fvMutGen fvSelGen
      have hcoal :
          (∑ j : Fin (n + 1), ∑ i ∈ Finset.univ.erase j,
              (cylEval (copyCoord i j ψ) μ - cylEval ψ μ)) =
            (∑ j : Fin (n + 1), ∑ i ∈ (Finset.univ.erase j).attach,
              cylEval (dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 ψ) μ) -
            (n + 1 : ℝ) * n * cylEval ψ μ := by
        have h1 : ∀ j : Fin (n + 1),
            (∑ i ∈ Finset.univ.erase j, (cylEval (copyCoord i j ψ) μ - cylEval ψ μ)) =
              (∑ i ∈ (Finset.univ.erase j).attach,
                cylEval (dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 ψ) μ) -
              (n : ℝ) * cylEval ψ μ := fun j => by
          rw [Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ j), nsmul_eq_mul]
          simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
          congr 1
          rw [← Finset.sum_attach (Finset.univ.erase j)]
          refine Finset.sum_congr rfl fun i _ =>
            cylEval_copyCoord_eq_dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 ψ μ
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
        ring
      have hmut :
          (∑ j : Fin (n + 1), (cylEval (mutCoord ν₀ j ψ) μ - cylEval ψ μ)) =
            (∑ j : Fin (n + 1), cylEval (dropMutCoord ν₀ j ψ) μ) -
            (n + 1 : ℝ) * cylEval ψ μ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        simp_rw [cylEval_mutCoord_eq_dropMutCoord]
        simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      have hsel :
          (∑ j : Fin (n + 1), (cylEval (selAddCoord σ j ψ) μ - cylEval ψ μ * pairEval σ μ)) =
            ∑ j : Fin (n + 1),
              (cylEval (selAddCoord σ j ψ) μ - cylEval (tensorCyl ψ (pairCyl σ)) μ) :=
        Finset.sum_congr rfl fun j _ => by rw [cylEval_tensorCyl, cylEval_pairCyl]
      rw [hcoal, hmut, hsel]; ring
    have hexp_int (ρ : Measure (ProbabilityMeasure E)) [IsProbabilityMeasure ρ] :
        (∫ μ, fvGenerator θ ν₀ σ ψ μ ∂ρ) =
          -(((n + 1 : ℝ) * n + θ * (n + 1 : ℝ)) / 2) * (∫ μ, cylEval ψ μ ∂ρ) +
            ((1 / 2 : ℝ) * ∑ j : Fin (n + 1), ∑ i ∈ (Finset.univ.erase j).attach,
                (∫ μ, cylEval (dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 ψ) μ ∂ρ) +
              (θ / 2) * ∑ j : Fin (n + 1), (∫ μ, cylEval (dropMutCoord ν₀ j ψ) μ ∂ρ) +
              ∑ j : Fin (n + 1),
                ((∫ μ, cylEval (selAddCoord σ j ψ) μ ∂ρ) -
                  (∫ μ, cylEval (tensorCyl ψ (pairCyl σ)) μ ∂ρ))) := by
      have hI {d : ℕ} (χ : C(Fin d → E, ℝ)) : Integrable (cylEval χ) ρ :=
        (continuous_cylEval χ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp_rw [hgen_expand]
      have hI1 : Integrable (fun μ => -(((n + 1 : ℝ) * n + θ * (n + 1 : ℝ)) / 2) * cylEval ψ μ)
          ρ := (hI ψ).const_mul _
      have hI2 : Integrable (fun μ => (1 / 2 : ℝ) * ∑ j : Fin (n + 1),
          ∑ i ∈ (Finset.univ.erase j).attach,
            cylEval (dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 ψ) μ) ρ :=
        (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hI _).const_mul _
      have hI3 : Integrable (fun μ => (θ / 2) * ∑ j : Fin (n + 1),
          cylEval (dropMutCoord ν₀ j ψ) μ) ρ :=
        (integrable_finsetSum _ fun j _ => hI _).const_mul _
      have hI4j (j : Fin (n + 1)) : Integrable (fun μ =>
          cylEval (selAddCoord σ j ψ) μ - cylEval (tensorCyl ψ (pairCyl σ)) μ) ρ :=
        (hI _).sub (hI _)
      have hI4 : Integrable (fun μ => ∑ j : Fin (n + 1),
          (cylEval (selAddCoord σ j ψ) μ - cylEval (tensorCyl ψ (pairCyl σ)) μ)) ρ :=
        integrable_finsetSum _ fun j _ => hI4j j
      have hI23 : Integrable (fun μ =>
          ((1 / 2 : ℝ) * ∑ j : Fin (n + 1), ∑ i ∈ (Finset.univ.erase j).attach,
            cylEval (dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 ψ) μ) +
          ((θ / 2) * ∑ j : Fin (n + 1), cylEval (dropMutCoord ν₀ j ψ) μ)) ρ := hI2.add hI3
      have hI234 : Integrable (fun μ =>
          (((1 / 2 : ℝ) * ∑ j : Fin (n + 1), ∑ i ∈ (Finset.univ.erase j).attach,
              cylEval (dropCopyCoord i.1 j (Finset.mem_erase.mp i.2).1 ψ) μ) +
            ((θ / 2) * ∑ j : Fin (n + 1), cylEval (dropMutCoord ν₀ j ψ) μ)) +
          ∑ j : Fin (n + 1),
            (cylEval (selAddCoord σ j ψ) μ - cylEval (tensorCyl ψ (pairCyl σ)) μ)) ρ :=
        hI23.add hI4
      rw [integral_add hI1 hI234, integral_add hI23 hI4, integral_add hI2 hI3,
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun i _ => hI _),
        integral_finsetSum _ (fun j _ => hI _), integral_finsetSum _ (fun j _ => hI4j j)]
      congr 1; congr 1
      · congr 1
        · congr 1
          refine Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun i _ => hI _
      · refine Finset.sum_congr rfl fun j _ => integral_sub (hI _) (hI _)
    have hmap_gen : (∫ w, fvGenerator θ ν₀ σ ψ (w v.toNNReal) ∂P) =
        ∫ μ, fvGenerator θ ν₀ σ ψ μ ∂(P.map (fun w => w v.toNNReal)) :=
      (integral_map (ContinuousMap.measurable_eval v.toNNReal).aemeasurable
        (continuous_fvGenerator θ ν₀ σ ψ).aestronglyMeasurable).symm
    have hmap_cyl {d : ℕ} (χ : C(Fin d → E, ℝ)) :
        (∫ μ, cylEval χ μ ∂(P.map (fun w => w v.toNNReal))) =
          ∫ w, cylEval χ (w v.toNNReal) ∂P :=
      integral_map (ContinuousMap.measurable_eval v.toNNReal).aemeasurable
        (continuous_cylEval χ).aestronglyMeasurable
    have : IsProbabilityMeasure (P.map (fun w => w v.toNNReal)) :=
      (Measure.isProbabilityMeasure_map_iff
        (ContinuousMap.measurable_eval v.toNNReal).aemeasurable).mpr hP.prob
    rw [hmap_gen, hexp_int (P.map (fun w => w v.toNNReal)), hexp_int Λ]
    simp_rw [hmap_cyl]
    simp only [D, mul_sub, Finset.sum_sub_distrib]
    ring
  have hD_zero := fvMomentDiff_eq_zero hθ ν₀ σ T.2 zero_le_two D hD0 hD_bd hD_cont hD_smul
    hD_eq0 hD_eq_succ
  have : IsProbabilityMeasure (P.map (fun w => w T)) :=
    (Measure.isProbabilityMeasure_map_iff
      (ContinuousMap.measurable_eval T).aemeasurable).mpr hP.prob
  refine measure_eq_of_forall_cylProd_eq fun m f => ?_
  let ψ : C(Fin m → E, ℝ) :=
    ⟨fun x => ∏ i : Fin m, f i (x i),
      continuous_finsetProd _ fun i _ => (f i).continuous.comp (continuous_apply i)⟩
  have hcyl_prod (μ : ProbabilityMeasure E) :
      (∏ i : Fin m, ∫ x, f i x ∂(μ : Measure E)) = cylEval ψ μ := by
    change (∏ i : Fin m, ∫ x, f i x ∂(μ : Measure E)) =
      cylEval (fun x => ∏ i : Fin m, f i (x i)) μ
    exact (cylEval_prod (fun i => (f i : E → ℝ)) μ).symm
  simp_rw [hcyl_prod]
  rw [integral_map (ContinuousMap.measurable_eval T).aemeasurable
    (continuous_cylEval ψ).aestronglyMeasurable]
  have hz := hD_zero m (T : ℝ) ψ ⟨T.2, le_rfl⟩
  simpa [D, Real.toNNReal_coe] using sub_eq_zero.mp hz

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.1);
ethier_kurtz1986, ch. 10, sec. 4. -/
theorem neutralFV_dirichletProcess_semigroup_stationary {θ : ℝ} (hθ : 0 < θ)
    (ν₀ : ProbabilityMeasure E) (t : ℝ≥0) :
    (dirichletProcessLaw θ ν₀).bind
        (fvSemigroup hθ.le ν₀ (σ := ContinuousMap.const (E × E) (0 : ℝ)) (fun _ => le_rfl) t) =
      dirichletProcessLaw θ ν₀ := by
  let : IsProbabilityMeasure (dirichletProcessLaw θ ν₀) :=
    dirichletProcessLaw_isProbabilityMeasure hθ ν₀
  let : BorelSpace (ProbabilityMeasure E) := probabilityMeasure_borelSpace
  let : SecondCountableTopology (ProbabilityMeasure E) :=
    probabilityMeasure_secondCountableTopology
  let σ0 : C(E × E, ℝ) := ContinuousMap.const (E × E) (0 : ℝ)
  have hinv (m : ℕ) (φ : C(Fin m → E, ℝ)) :
      (∫ μ, fvGenerator θ ν₀ σ0 φ μ ∂dirichletProcessLaw θ ν₀) = 0 := by
    have hsel0 (μ : ProbabilityMeasure E) : fvGenerator θ ν₀ σ0 φ μ = fvNeutralGen θ ν₀ φ μ := by
      simp [fvGenerator, fvSelGen, selAddCoord, pairEval, cylEval, σ0]
    simp_rw [hsel0]
    exact neutralFV_dirichletProcess_generator_invariant hθ ν₀ φ
  have hmarg := fvPathLawInit_marginal_stationary hθ.le ν₀ (σ := σ0) (fun _ => le_rfl)
    (dirichletProcessLaw θ ν₀) hinv t
  have hbind :
      (fvPathLawInit hθ.le ν₀ (σ := σ0) (fun _ => le_rfl) (dirichletProcessLaw θ ν₀)).map
          (fun w => w t) =
        (dirichletProcessLaw θ ν₀).bind (fvSemigroup hθ.le ν₀ (σ := σ0) (fun _ => le_rfl) t) :=
    measure_map_bind (dirichletProcessLaw θ ν₀)
      (measurable_fvPathLaw_coe hθ.le ν₀ (σ := σ0) (fun _ => le_rfl))
      (ContinuousMap.measurable_eval t)
  rw [← hbind]
  exact hmarg

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.1);
ethier_kurtz1986, ch. 10, sec. 4. -/
theorem neutralFV_dirichletProcess_stationaryPathLaw {θ : ℝ} (hθ : 0 < θ)
    (ν₀ : ProbabilityMeasure E) :
    ∃ P : Measure C(ℝ≥0, ProbabilityMeasure E),
      IsFVPathLaw θ ν₀ (ContinuousMap.const (E × E) (0 : ℝ)) (dirichletProcessLaw θ ν₀) P ∧
      ∀ a : ℝ≥0, P.map (fvShiftPath a) = P := by
  let : IsProbabilityMeasure (dirichletProcessLaw θ ν₀) :=
    dirichletProcessLaw_isProbabilityMeasure hθ ν₀
  let σ0 : C(E × E, ℝ) := ContinuousMap.const (E × E) (0 : ℝ)
  let P := fvPathLawInit hθ.le ν₀ (σ := σ0) (fun _ => le_rfl) (dirichletProcessLaw θ ν₀)
  have hP : IsFVPathLaw θ ν₀ σ0 (dirichletProcessLaw θ ν₀) P :=
    fvPathLawInit_isFVPathLaw hθ.le ν₀ (fun _ => le_rfl) (dirichletProcessLaw θ ν₀)
  refine ⟨P, hP, fun a => ?_⟩
  have hinv (m : ℕ) (φ : C(Fin m → E, ℝ)) :
      (∫ μ, fvGenerator θ ν₀ σ0 φ μ ∂dirichletProcessLaw θ ν₀) = 0 := by
    have hsel0 (μ : ProbabilityMeasure E) : fvGenerator θ ν₀ σ0 φ μ = fvNeutralGen θ ν₀ φ μ := by
      simp [fvGenerator, fvSelGen, selAddCoord, pairEval, cylEval, σ0]
    simp_rw [hsel0]
    exact neutralFV_dirichletProcess_generator_invariant hθ ν₀ φ
  have hmarg : P.map (fun w => w a) = dirichletProcessLaw θ ν₀ :=
    fvPathLawInit_marginal_stationary hθ.le ν₀ (σ := σ0) (fun _ => le_rfl)
      (dirichletProcessLaw θ ν₀) hinv a
  have hshift := hP.timeShift a
  rw [hmarg] at hshift
  exact IsFVPathLaw.unique hθ.le hshift hP

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eqs. (1.2)–(1.3). -/
theorem selectedFV_fertilityTilted_semigroup_stationary {θ : ℝ} (hθ : 0 < θ)
    (ν₀ : ProbabilityMeasure E) {σ : C(E × E, ℝ)} (hσ : ∀ p, 0 ≤ σ p)
    (hσsym : ∀ x y, σ (x, y) = σ (y, x)) (t : ℝ≥0) :
    (fertilityTiltedDirichletLaw θ ν₀ σ).bind (fvSemigroup hθ.le ν₀ hσ t) =
      fertilityTiltedDirichletLaw θ ν₀ σ := by
  let : IsProbabilityMeasure (fertilityTiltedDirichletLaw θ ν₀ σ) :=
    fertilityTiltedDirichletLaw_isProbabilityMeasure hθ ν₀ σ
  let : BorelSpace (ProbabilityMeasure E) := probabilityMeasure_borelSpace
  let : SecondCountableTopology (ProbabilityMeasure E) :=
    probabilityMeasure_secondCountableTopology
  have hinv (m : ℕ) (φ : C(Fin m → E, ℝ)) :
      (∫ μ, fvGenerator θ ν₀ σ φ μ ∂fertilityTiltedDirichletLaw θ ν₀ σ) = 0 :=
    selectedFV_fertilityTilted_generator_invariant hθ ν₀ hσsym φ
  have hmarg := fvPathLawInit_marginal_stationary hθ.le ν₀ hσ
    (fertilityTiltedDirichletLaw θ ν₀ σ) hinv t
  have hbind :
      (fvPathLawInit hθ.le ν₀ hσ (fertilityTiltedDirichletLaw θ ν₀ σ)).map (fun w => w t) =
        (fertilityTiltedDirichletLaw θ ν₀ σ).bind (fvSemigroup hθ.le ν₀ hσ t) :=
    measure_map_bind (fertilityTiltedDirichletLaw θ ν₀ σ) (measurable_fvPathLaw_coe hθ.le ν₀ hσ)
      (ContinuousMap.measurable_eval t)
  rw [← hbind]
  exact hmarg

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eqs. (1.2)–(1.3). -/
theorem selectedFV_fertilityTilted_stationaryPathLaw {θ : ℝ} (hθ : 0 < θ)
    (ν₀ : ProbabilityMeasure E) {σ : C(E × E, ℝ)} (hσ : ∀ p, 0 ≤ σ p)
    (hσsym : ∀ x y, σ (x, y) = σ (y, x)) :
    ∃ P : Measure C(ℝ≥0, ProbabilityMeasure E),
      IsFVPathLaw θ ν₀ σ (fertilityTiltedDirichletLaw θ ν₀ σ) P ∧
      ∀ a : ℝ≥0, P.map (fvShiftPath a) = P := by
  let : IsProbabilityMeasure (fertilityTiltedDirichletLaw θ ν₀ σ) :=
    fertilityTiltedDirichletLaw_isProbabilityMeasure hθ ν₀ σ
  let P := fvPathLawInit hθ.le ν₀ hσ (fertilityTiltedDirichletLaw θ ν₀ σ)
  have hP : IsFVPathLaw θ ν₀ σ (fertilityTiltedDirichletLaw θ ν₀ σ) P :=
    fvPathLawInit_isFVPathLaw hθ.le ν₀ hσ (fertilityTiltedDirichletLaw θ ν₀ σ)
  refine ⟨P, hP, fun a => ?_⟩
  have hinv (m : ℕ) (φ : C(Fin m → E, ℝ)) :
      (∫ μ, fvGenerator θ ν₀ σ φ μ ∂fertilityTiltedDirichletLaw θ ν₀ σ) = 0 :=
    selectedFV_fertilityTilted_generator_invariant hθ ν₀ hσsym φ
  have hmarg : P.map (fun w => w a) = fertilityTiltedDirichletLaw θ ν₀ σ :=
    fvPathLawInit_marginal_stationary hθ.le ν₀ hσ (fertilityTiltedDirichletLaw θ ν₀ σ) hinv a
  have hshift := hP.timeShift a
  rw [hmarg] at hshift
  exact IsFVPathLaw.unique hθ.le hshift hP

end FVStationaryDistributions

end Rhone.Coalescent
