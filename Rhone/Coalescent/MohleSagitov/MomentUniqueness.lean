/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.Tuple.Sort

/-! # Determinacy of the finite-dimensional Möhle--Sagitov measures -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.MohleSagitov
open MeasureTheory Finset Set
open scoped Topology

theorem measure_eq_of_coordinate_moments
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [HasOuterApproxClosed X] {r : ℕ}
    (z : Fin r → C(X, ℝ)) (hz : Function.Injective (fun x i => z i x))
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : ∀ b : Fin r → ℕ,
      ∫ x, ∏ i, z i x ^ b i ∂μ = ∫ x, ∏ i, z i x ^ b i ∂ν) : μ = ν := by
  classical
  let ev : MvPolynomial (Fin r) ℝ →ₐ[ℝ] C(X, ℝ) := MvPolynomial.aeval z
  have hint (ρ : Measure X) [IsFiniteMeasure ρ] (f : C(X, ℝ)) : Integrable f ρ :=
    (BoundedContinuousFunction.mkOfCompact f).integrable ρ
  have hp (p : MvPolynomial (Fin r) ℝ) :
      ∫ x, ev p x ∂μ = ∫ x, ev p x ∂ν := by
    induction p using MvPolynomial.induction_on' with
    | monomial d a =>
      have he (x : X) : ev (MvPolynomial.monomial d a) x =
          a * ∏ i, z i x ^ d i := by
        simp only [ev, MvPolynomial.aeval_monomial]
        simp only [ContinuousMap.mul_apply, algebraMap_apply]
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        simp
      simp only [he, integral_const_mul, hm]
    | add p q ihp ihq =>
      simp only [map_add, ContinuousMap.add_apply]
      rw [integral_add (hint μ _) (hint μ _), integral_add (hint ν _) (hint ν _), ihp, ihq]
  have hsep : ev.range.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ : ∃ i, z i x ≠ z i y := by
      by_contra! h
      exact hxy (hz (funext h))
    exact ⟨z i, ⟨z i, ⟨⟨MvPolynomial.X i, MvPolynomial.aeval_X z i⟩, rfl⟩⟩, hi⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  apply eq_of_forall_dist_le
  intro ε hε
  let C := μ.real univ + ν.real univ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨g, hg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      ev.range hsep ⟨f, f.continuous⟩ (ε / C) (by positivity)
  obtain ⟨p, hp'⟩ := g.property
  have hgp : ∫ x, g.val x ∂μ = ∫ x, g.val x ∂ν := by rw [← hp']; exact hp p
  have hclose (ρ : Measure X) [IsFiniteMeasure ρ] :
      |∫ x, g.val x ∂ρ - ∫ x, f x ∂ρ| ≤ ε / C * ρ.real univ := by
    rw [← integral_sub (hint ρ _) (f.integrable ρ), ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le_const
    filter_upwards [] with x
    change ‖(g.val - (⟨f, f.continuous⟩ : C(X, ℝ))) x‖ ≤ ε / C
    have hb : ‖g.val - (⟨f, f.continuous⟩ : C(X, ℝ))‖ ≤ ε / C := hg.le
    exact (ContinuousMap.norm_coe_le_norm _ x).trans hb
  rw [Real.dist_eq]
  calc |∫ x, f x ∂μ - ∫ x, f x ∂ν|
      = |(∫ x, g.val x ∂ν - ∫ x, f x ∂ν) -
          (∫ x, g.val x ∂μ - ∫ x, f x ∂μ)| := by rw [hgp]; ring_nf
    _ ≤ |∫ x, g.val x ∂ν - ∫ x, f x ∂ν| +
        |∫ x, g.val x ∂μ - ∫ x, f x ∂μ| := abs_sub _ _
    _ ≤ ε / C * ν.real univ + ε / C * μ.real univ := add_le_add (hclose ν) (hclose μ)
    _ = ε * ((μ.real univ + ν.real univ) / C) := by ring
    _ ≤ ε * 1 := by
      gcongr
      apply (div_le_one hC).mpr
      dsimp [C]
      linarith
    _ = ε := mul_one ε

/-- Source: mohle_sagitov1999_preprint, eq. (10), p. 3. -/
abbrev FiniteCoalescentSimplex (r : ℕ) :=
  {x : Fin r → Icc (0 : ℝ) 1 // ∑ i, (x i : ℝ) ≤ 1}

/-- Source: mohle_sagitov1999_preprint, eq. (10), p. 3. -/
instance finiteCoalescentSimplex_compact (r : ℕ) : CompactSpace (FiniteCoalescentSimplex r) :=
  isCompact_iff_compactSpace.mp
    ((isClosed_le (continuous_finsetSum _ (fun i _ =>
      continuous_subtype_val.comp (continuous_apply i))) continuous_const).isCompact)

def simplexCoordinate {r : ℕ} (i : Fin r) : C(FiniteCoalescentSimplex r, ℝ) :=
  ⟨fun x => x.val i, continuous_subtype_val.comp
    ((continuous_apply i).comp continuous_subtype_val)⟩

/-- Source: mohle_sagitov1999_preprint, eq. (19), p. 5. -/
def simplexMonomial {r : ℕ} (b : Fin r → ℕ) (x : FiniteCoalescentSimplex r) : ℝ :=
  ∏ i, simplexCoordinate i x ^ b i

theorem continuous_simplexMonomial {r : ℕ} (b : Fin r → ℕ) :
    Continuous (simplexMonomial b) := by
  exact continuous_finsetProd _ (fun i _ => (simplexCoordinate i).continuous.pow _)

/-- Source: mohle_sagitov1999_preprint, eq. (19), p. 5. -/
theorem simplex_measure_eq_of_monomials {r : ℕ}
    (μ ν : Measure (FiniteCoalescentSimplex r)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : ∀ b : Fin r → ℕ, ∫ x, simplexMonomial b x ∂μ =
      ∫ x, simplexMonomial b x ∂ν) : μ = ν := by
  apply measure_eq_of_coordinate_moments simplexCoordinate ?_ μ ν hm
  intro x y h
  apply Subtype.ext
  funext i
  apply Subtype.ext
  exact congrFun h i

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
def simplexPermute {r : ℕ} (τ : Equiv.Perm (Fin r))
    (x : FiniteCoalescentSimplex r) : FiniteCoalescentSimplex r :=
  ⟨fun i => x.val (τ i),
    (Equiv.sum_comp τ (fun i => (x.val i : ℝ))).trans_le x.property⟩

theorem continuous_simplexPermute {r : ℕ} (τ : Equiv.Perm (Fin r)) :
    Continuous (simplexPermute τ) := by
  unfold simplexPermute
  apply Continuous.subtype_mk
  exact continuous_pi (fun i => (continuous_apply (τ i)).comp continuous_subtype_val)

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
def SymmetricSimplexMeasure {r : ℕ} (μ : Measure (FiniteCoalescentSimplex r)) : Prop :=
  ∀ τ : Equiv.Perm (Fin r), μ.map (simplexPermute τ) = μ

theorem simplexMonomial_perm {r : ℕ} (b : Fin r → ℕ) (τ : Equiv.Perm (Fin r))
    (x : FiniteCoalescentSimplex r) :
    simplexMonomial b (simplexPermute τ.symm x) =
      simplexMonomial (fun i => b (τ i)) x := by
  simpa only [simplexMonomial, simplexCoordinate, simplexPermute,
    ContinuousMap.coe_mk, Equiv.symm_apply_apply] using
    (Equiv.prod_comp τ (fun i => (x.val (τ.symm i) : ℝ) ^ b i)).symm

theorem integral_simplexMonomial_perm {r : ℕ}
    (μ : Measure (FiniteCoalescentSimplex r)) (hs : SymmetricSimplexMeasure μ)
    (b : Fin r → ℕ) (τ : Equiv.Perm (Fin r)) :
    ∫ x, simplexMonomial (fun i => b (τ i)) x ∂μ =
      ∫ x, simplexMonomial b x ∂μ := by
  have h := integral_map (continuous_simplexPermute τ.symm).measurable.aemeasurable
    (continuous_simplexMonomial b).measurable.aestronglyMeasurable (μ := μ)
  rw [hs τ.symm] at h
  simpa only [simplexMonomial_perm] using h.symm

/-- Source: mohle_sagitov1999_preprint, Thm. 2.1, eq. (19), p. 5. -/
theorem simplex_measure_eq_of_ordered_central_moments {r : ℕ}
    (μ ν : Measure (FiniteCoalescentSimplex r)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : SymmetricSimplexMeasure μ) (hν : SymmetricSimplexMeasure ν)
    (hm : ∀ k : Fin r → ℕ, (∀ i, 2 ≤ k i) → Antitone k →
      ∫ x, simplexMonomial (fun i => k i - 2) x ∂μ =
        ∫ x, simplexMonomial (fun i => k i - 2) x ∂ν) : μ = ν := by
  apply simplex_measure_eq_of_monomials
  intro b
  let τ := Tuple.sort (α := OrderDual ℕ) b
  have ha : Antitone (fun i => b (τ i)) :=
    Tuple.monotone_sort (α := OrderDual ℕ) b
  have hk : Antitone (fun i => b (τ i) + 2) := by
    intro i j hij
    exact Nat.add_le_add_right (ha hij) 2
  have h := hm (fun i => b (τ i) + 2) (fun i => by omega) hk
  simpa only [Nat.add_sub_cancel, integral_simplexMonomial_perm μ hμ,
    integral_simplexMonomial_perm ν hν] using h

end Rhone.Coalescent.MohleSagitov
