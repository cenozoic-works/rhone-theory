/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance

/-! # Epistatic fitness landscapes, Walsh–Hadamard spectra, and ruggedness -/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.Statistics.EpistaticLandscapes

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

abbrev Hypercube (L : ℕ) : Type := Fin L → Bool

def flip {L : ℕ} (x : Hypercube L) (i : Fin L) : Hypercube L :=
  Function.update x i (!x i)

/-- Source: weinberger1991, sec. 2. -/
def walshChar {L : ℕ} (S : Finset (Fin L)) (x : Hypercube L) : ℝ :=
  ∏ i ∈ S, if x i then (-1 : ℝ) else 1

/-- Source: weinberger1991, sec. 2. -/
noncomputable def walshCoeff {L : ℕ} (f : Hypercube L → ℝ) (S : Finset (Fin L)) : ℝ :=
  (∑ x : Hypercube L, f x * walshChar S x) / (2 : ℝ) ^ L

noncomputable def landscapeMean {L : ℕ} (f : Hypercube L → ℝ) : ℝ :=
  (∑ x : Hypercube L, f x) / (2 : ℝ) ^ L

/-- Source: weinberger1991, sec. 2. -/
noncomputable def landscapeVar {L : ℕ} (f : Hypercube L → ℝ) : ℝ :=
  (∑ x : Hypercube L, (f x - landscapeMean f) ^ 2) / (2 : ℝ) ^ L

/-- Source: weinberger1991, sec. 2. -/
noncomputable def epistaticVarOrder {L : ℕ} (f : Hypercube L → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin L) => S.card = k), walshCoeff f S ^ 2

/-- Source: weinberger1991, sec. 2. -/
theorem epistasis_variance_decomposition {L : ℕ} (f : Hypercube L → ℝ) :
    landscapeVar f = ∑ k ∈ Finset.Icc 1 L, epistaticVarOrder f k := by
  sorry

/-- Source: weinberger1991, sec. 2–3. -/
noncomputable def neighborCov {L : ℕ} (f : Hypercube L → ℝ) : ℝ :=
  (∑ x : Hypercube L, ∑ i : Fin L,
    (f x - landscapeMean f) * (f (flip x i) - landscapeMean f)) /
      ((2 : ℝ) ^ L * (L : ℝ))

/-- Source: weinberger1991, sec. 2–3. -/
theorem landscape_autocorrelation_walsh {L : ℕ} (f : Hypercube L → ℝ) :
    neighborCov f =
      ∑ k ∈ Finset.Icc 1 L, (1 - 2 * (k : ℝ) / (L : ℝ)) * epistaticVarOrder f k := by
  sorry

/-- Source: poelwijk_tanase_nicola2011, sec. 2. -/
def IsStrictLocalMax {L : ℕ} (f : Hypercube L → ℝ) (x : Hypercube L) : Prop :=
  ∀ i : Fin L, f (flip x i) < f x

/-- Source: poelwijk_tanase_nicola2011, sec. 2. -/
def HasReciprocalSignEpistasis {L : ℕ} (f : Hypercube L → ℝ) : Prop :=
  ∃ (x : Hypercube L) (i j : Fin L), i ≠ j ∧
    f (flip x i) < f x ∧ f (flip x j) < f x ∧
    f (flip x i) < f (flip (flip x i) j) ∧ f (flip x j) < f (flip (flip x i) j)

/-- Source: poelwijk_tanase_nicola2011, sec. 2. -/
theorem reciprocal_sign_epistasis_of_two_local_maxima {L : ℕ} {f : Hypercube L → ℝ}
    (hf : Function.Injective f) {p q : Hypercube L} (hpq : p ≠ q)
    (hp : IsStrictLocalMax f p) (hq : IsStrictLocalMax f q) :
    HasReciprocalSignEpistasis f := by
  sorry

/-- Source: poelwijk_tanase_nicola2011, sec. 2. -/
theorem two_locus_multipeak_iff_rse {f : Hypercube 2 → ℝ} (hf : Function.Injective f) :
    (∃ p q : Hypercube 2, p ≠ q ∧ IsStrictLocalMax f p ∧ IsStrictLocalMax f q) ↔
      HasReciprocalSignEpistasis f := by
  sorry

/-- Source: kingman1978_selection, sec. 1; kauffman_levin1987, p. 17. -/
noncomputable def localMaxCount {L : ℕ} (f : Hypercube L → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x : Hypercube L => IsStrictLocalMax f x)).card

/-- Source: kingman1978_selection, sec. 1; kauffman_levin1987, p. 17. -/
theorem house_of_cards_expected_optima_perm {L : ℕ} {r : Hypercube L → ℝ}
    (hr : Function.Injective r) :
    (∑ σ : Equiv.Perm (Hypercube L), (localMaxCount (r ∘ σ) : ℝ)) /
        (Fintype.card (Equiv.Perm (Hypercube L)) : ℝ) =
      (2 : ℝ) ^ L / ((L : ℝ) + 1) := by
  sorry

/-- Source: kingman1978_selection, sec. 1; kauffman_levin1987, p. 17. -/
theorem house_of_cards_expected_optima_iid {L : ℕ}
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∫ f, (localMaxCount f : ℝ) ∂(Measure.pi fun _ : Hypercube L => ν) =
      (2 : ℝ) ^ L / ((L : ℝ) + 1) := by
  sorry

/-- Source: kauffman_weinberger1989, sec. 2; weinberger1991, sec. 3. -/
structure NKStructure (L K : ℕ) where
  N : Fin L → Finset (Fin L)
  self_mem : ∀ i, i ∈ N i
  card_eq : ∀ i, (N i).card = K + 1

def nkRestrict {L K : ℕ} (S : NKStructure L K) (i : Fin L) (x : Hypercube L) :
    {j // j ∈ S.N i} → Bool :=
  fun j => x j.1

/-- Source: kauffman_weinberger1989, sec. 2; weinberger1991, sec. 3. -/
noncomputable def nkFitness {L K : ℕ} (S : NKStructure L K)
    (W : (i : Fin L) → ({j // j ∈ S.N i} → Bool) → ℝ) (x : Hypercube L) : ℝ :=
  (∑ i : Fin L, W i (nkRestrict S i x)) / (L : ℝ)

/-- Source: kauffman_weinberger1989, sec. 2; weinberger1991, sec. 3. -/
noncomputable def nkVar {L K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : NKStructure L K)
    (W : (i : Fin L) → ({j // j ∈ S.N i} → Bool) → Ω → ℝ) (μ : Measure Ω) : ℝ :=
  (∑ x : Hypercube L, Var[fun ω => nkFitness S (fun i u => W i u ω) x; μ]) / (2 : ℝ) ^ L

/-- Source: kauffman_weinberger1989, sec. 2; weinberger1991, sec. 3. -/
noncomputable def nkNeighborCov {L K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : NKStructure L K)
    (W : (i : Fin L) → ({j // j ∈ S.N i} → Bool) → Ω → ℝ) (μ : Measure Ω) : ℝ :=
  (∑ x : Hypercube L, ∑ j : Fin L,
    cov[fun ω => nkFitness S (fun i u => W i u ω) x,
        fun ω => nkFitness S (fun i u => W i u ω) (flip x j); μ]) /
    ((2 : ℝ) ^ L * (L : ℝ))

theorem nkVar_eq {L K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hL : 0 < L)
    (S : NKStructure L K)
    (W : (i : Fin L) → ({j // j ∈ S.N i} → Bool) → Ω → ℝ)
    (σ2 : ℝ)
    (hLp : ∀ i u, MemLp (W i u) 2 μ)
    (hVar : ∀ i u, Var[W i u; μ] = σ2)
    (hCov0 : ∀ i₁ u₁ i₂ u₂, (⟨i₁, u₁⟩ : Σ i, {j // j ∈ S.N i} → Bool) ≠ ⟨i₂, u₂⟩ →
      cov[W i₁ u₁, W i₂ u₂; μ] = 0) :
    nkVar S W μ = σ2 / (L : ℝ) := by
  sorry

/-- Source: kauffman_weinberger1989, sec. 2; weinberger1991, sec. 3. -/
theorem nk_autocorrelation {L K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hL : 0 < L)
    (S : NKStructure L K)
    (W : (i : Fin L) → ({j // j ∈ S.N i} → Bool) → Ω → ℝ)
    (σ2 : ℝ) (hσ : σ2 ≠ 0)
    (hLp : ∀ i u, MemLp (W i u) 2 μ)
    (hVar : ∀ i u, Var[W i u; μ] = σ2)
    (hCov0 : ∀ i₁ u₁ i₂ u₂, (⟨i₁, u₁⟩ : Σ i, {j // j ∈ S.N i} → Bool) ≠ ⟨i₂, u₂⟩ →
      cov[W i₁ u₁, W i₂ u₂; μ] = 0) :
    nkNeighborCov S W μ / nkVar S W μ = 1 - ((K : ℝ) + 1) / (L : ℝ) := by
  sorry

end Rhone.Statistics.EpistaticLandscapes
