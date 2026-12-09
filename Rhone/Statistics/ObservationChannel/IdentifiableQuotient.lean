/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.ObservationChannel.BlackwellOrder
public import Rhone.Statistics.NullClosureTesting.Testing

/-! # Identifiable quotients, fibre monotonicity, and unseparability certificates -/

@[expose] public section

open scoped BigOperators
namespace Rhone.Statistics.ObservationChannel

open Rhone.Statistics.DependenceBudget

def ObsEquiv {M X : Type*} [Fintype X] (Φ : ObsChannel M X) (m₁ m₂ : M) : Prop :=
  Φ.law m₁ = Φ.law m₂

def obsSetoid {M X : Type*} [Fintype X] (Φ : ObsChannel M X) : Setoid M where
  r := ObsEquiv Φ
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

def Fiber {M X : Type*} [Fintype X] (Φ : ObsChannel M X) (m : M) : Set M :=
  {m' | Φ.law m' = Φ.law m}

def IdentifiableQuotient {M X : Type*} [Fintype X] (Φ : ObsChannel M X) : Type _ :=
  Quotient (obsSetoid Φ)

def quotientMap {M X : Type*} [Fintype X] (Φ : ObsChannel M X) :
    M → IdentifiableQuotient Φ :=
  Quotient.mk (obsSetoid Φ)

def SplitsFiber {M X : Type*} [Fintype X] (Φ : ObsChannel M X) (F : Set M) : Prop :=
  ∃ m₁ ∈ F, ∃ m₂ ∈ F, Φ.law m₁ ≠ Φ.law m₂

theorem quotientMap_eq_iff {M X : Type*} [Fintype X] (Φ : ObsChannel M X) (m₁ m₂ : M) :
    quotientMap Φ m₁ = quotientMap Φ m₂ ↔ ObsEquiv Φ m₁ m₂ :=
  Quotient.eq (r := obsSetoid Φ)

def quotientLaw {M X : Type*} [Fintype X] (Φ : ObsChannel M X) :
    IdentifiableQuotient Φ → Law X :=
  Quotient.lift Φ.law fun _ _ h => h

theorem quotientLaw_comp {M X : Type*} [Fintype X] (Φ : ObsChannel M X) (m : M) :
    quotientLaw Φ (quotientMap Φ m) = Φ.law m :=
  rfl

theorem universal_factorization {M X α : Type*} [Fintype X] (Φ : ObsChannel M X)
    (g : M → α) (hg : ∀ m₁ m₂, ObsEquiv Φ m₁ m₂ → g m₁ = g m₂) :
    ∃! gbar : IdentifiableQuotient Φ → α, ∀ m, gbar (quotientMap Φ m) = g m := by
  refine ⟨Quotient.lift g hg, fun _ => rfl, ?_⟩
  intro h hh
  funext q
  exact Quotient.inductionOn q hh

theorem refines_obsEquiv {M X Y : Type*} [Fintype X] [Fintype Y]
    {Φ₁ : ObsChannel M X} {Φ₂ : ObsChannel M Y}
    (h : Refines Φ₁ Φ₂) {m₁ m₂ : M} (heq : ObsEquiv Φ₁ m₁ m₂) :
    ObsEquiv Φ₂ m₁ m₂ := by
  obtain ⟨K, hK⟩ := h
  change Φ₂.law m₁ = Φ₂.law m₂
  rw [← hK m₁, ← hK m₂, heq]

theorem refines_fiber_subset {M X Y : Type*} [Fintype X] [Fintype Y]
    {Φ₁ : ObsChannel M X} {Φ₂ : ObsChannel M Y}
    (h : Refines Φ₁ Φ₂) (m : M) :
    Fiber Φ₁ m ⊆ Fiber Φ₂ m :=
  fun _ hm' => refines_obsEquiv h hm'

theorem refines_splitsFiber {M X Y : Type*} [Fintype X] [Fintype Y]
    {Φ₁ : ObsChannel M X} {Φ₂ : ObsChannel M Y}
    (h : Refines Φ₁ Φ₂) {F : Set M} (hs : SplitsFiber Φ₂ F) :
    SplitsFiber Φ₁ F := by
  obtain ⟨m₁, hm₁, m₂, hm₂, hne⟩ := hs
  exact ⟨m₁, hm₁, m₂, hm₂, fun heq => hne (refines_obsEquiv h heq)⟩

def quotientTransfer {M X Y : Type*} [Fintype X] [Fintype Y]
    {Φ₁ : ObsChannel M X} {Φ₂ : ObsChannel M Y}
    (h : Refines Φ₁ Φ₂) :
    IdentifiableQuotient Φ₁ → IdentifiableQuotient Φ₂ :=
  Quotient.lift (quotientMap Φ₂) fun _ _ heq =>
    (quotientMap_eq_iff Φ₂ _ _).mpr (refines_obsEquiv h heq)

theorem quotientTransfer_comp {M X Y : Type*} [Fintype X] [Fintype Y]
    {Φ₁ : ObsChannel M X} {Φ₂ : ObsChannel M Y}
    (h : Refines Φ₁ Φ₂) (m : M) :
    quotientTransfer h (quotientMap Φ₁ m) = quotientMap Φ₂ m :=
  rfl

structure StructuralNonidentifiability {M X : Type*} [Fintype X]
    (Φ : ObsChannel M X) (H₀ H₁ : Set M) where
  m₀ : M
  hm₀ : m₀ ∈ H₀
  m₁ : M
  hm₁ : m₁ ∈ H₁
  eq_law : Φ.law m₀ = Φ.law m₁

structure TVNullClosure {M X : Type*} [Fintype X]
    (Φ : ObsChannel M X) (H₀ H₁ : Set M) where
  m₁ : M
  hm₁ : m₁ ∈ H₁
  approx : ∀ ε : ℝ, 0 < ε → ∃ m₀ ∈ H₀, totalVariation (Φ.law m₁) (Φ.law m₀) < ε

structure FiniteInfoHorizon {M X : Type*} [Fintype X]
    (Φ : ObsChannel M X) (H₀ H₁ : Set M) (N : ℕ) (δ : ℝ) where
  m₀ : M
  hm₀ : m₀ ∈ H₀
  m₁ : M
  hm₁ : m₁ ∈ H₁
  tv_bound : totalVariation (DependentPairedTest.iid (Φ.law m₁) N)
    (DependentPairedTest.iid (Φ.law m₀) N) ≤ δ

inductive UnseparabilityCert {M X : Type*} [Fintype X]
    (Φ : ObsChannel M X) (H₀ H₁ : Set M) where
  | structural (c : StructuralNonidentifiability Φ H₀ H₁)
  | tvClosure (c : TVNullClosure Φ H₀ H₁)
  | finiteHorizon (N : ℕ) (δ : ℝ) (c : FiniteInfoHorizon Φ H₀ H₁ N δ)

theorem structural_one_sample_power_le_size {M X : Type*} [Fintype X]
    {Φ : ObsChannel M X} {H₀ H₁ : Set M}
    (c : StructuralNonidentifiability Φ H₀ H₁)
    (φ : X → ℝ) {α : ℝ}
    (hsize : ∀ m₀ ∈ H₀, rejection (Φ.law m₀) φ ≤ α) :
    rejection (Φ.law c.m₁) φ ≤ α := by
  rw [← c.eq_law]
  exact hsize c.m₀ c.hm₀

theorem structural_test_power_le_size {M X : Type*} [Fintype X]
    {Φ : ObsChannel M X} {H₀ H₁ : Set M}
    (c : StructuralNonidentifiability Φ H₀ H₁)
    (N : ℕ) (φ : (Fin N → X) → ℝ) {α : ℝ}
    (hsize : ∀ m₀ ∈ H₀, rejection (DependentPairedTest.iid (Φ.law m₀) N) φ ≤ α) :
    rejection (DependentPairedTest.iid (Φ.law c.m₁) N) φ ≤ α := by
  rw [← c.eq_law]
  exact hsize c.m₀ c.hm₀

theorem tvNullClosure_iid_power_le_size {M X : Type*} [Fintype X]
    {Φ : ObsChannel M X} {H₀ H₁ : Set M}
    (c : TVNullClosure Φ H₀ H₁)
    (N : ℕ) (φ : (Fin N → X) → ℝ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) {α : ℝ}
    (hsize : ∀ m₀ ∈ H₀, rejection (DependentPairedTest.iid (Φ.law m₀) N) φ ≤ α) :
    rejection (DependentPairedTest.iid (Φ.law c.m₁) N) φ ≤ α := by
  apply NullClosureTesting.approximable_test_power_le_size
    (Φ.law c.m₁) (Φ.law '' H₀) N φ hφ
  · intro Q hQ
    rcases hQ with ⟨m₀, hm₀, rfl⟩
    exact hsize m₀ hm₀
  · intro ε hε
    obtain ⟨m₀, hm₀, hlt⟩ := c.approx ε hε
    exact ⟨Φ.law m₀, ⟨m₀, hm₀, rfl⟩, hlt⟩

theorem finiteInfoHorizon_leCam_sum_errors {M X : Type*} [Fintype X]
    {Φ : ObsChannel M X} {H₀ H₁ : Set M} {N : ℕ} {δ : ℝ}
    (c : FiniteInfoHorizon Φ H₀ H₁ N δ)
    (φ : (Fin N → X) → ℝ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    rejection (DependentPairedTest.iid (Φ.law c.m₀) N) φ +
      (1 - rejection (DependentPairedTest.iid (Φ.law c.m₁) N) φ) ≥ 1 - δ := by
  have hdiff := rejection_difference_le
    (DependentPairedTest.iid (Φ.law c.m₁) N)
    (DependentPairedTest.iid (Φ.law c.m₀) N) φ hφ
  have hbound : rejection (DependentPairedTest.iid (Φ.law c.m₁) N) φ -
      rejection (DependentPairedTest.iid (Φ.law c.m₀) N) φ ≤ δ :=
    (abs_le.mp (hdiff.trans c.tv_bound)).2
  linarith

noncomputable def hellingerHorizon_of_affinity {M X : Type*} [Fintype X]
    {Φ : ObsChannel M X} {H₀ H₁ : Set M}
    {m₀ m₁ : M} (hm₀ : m₀ ∈ H₀) (hm₁ : m₁ ∈ H₁)
    (N : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ hellingerAffinity (Φ.law m₁) (Φ.law m₀)) :
    FiniteInfoHorizon Φ H₀ H₁ N (Real.sqrt (1 - ρ ^ (2 * N))) where
  m₀ := m₀
  hm₀ := hm₀
  m₁ := m₁
  hm₁ := hm₁
  tv_bound := by
    have hle := tv_le_sqrt_one_sub_affinity_sq
      (DependentPairedTest.iid (Φ.law m₁) N)
      (DependentPairedTest.iid (Φ.law m₀) N)
    rw [hellingerAffinity_iid, ← pow_mul, mul_comm N 2] at hle
    have hpow : ρ ^ (2 * N) ≤ hellingerAffinity (Φ.law m₁) (Φ.law m₀) ^ (2 * N) :=
      pow_le_pow_left₀ hρ0 hρ (2 * N)
    exact hle.trans (Real.sqrt_le_sqrt (by linarith))

theorem hellingerHorizon_leCam_sum_errors {M X : Type*} [Fintype X]
    {Φ : ObsChannel M X} {H₀ H₁ : Set M}
    {m₀ m₁ : M} (hm₀ : m₀ ∈ H₀) (hm₁ : m₁ ∈ H₁)
    (N : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ hellingerAffinity (Φ.law m₁) (Φ.law m₀))
    (φ : (Fin N → X) → ℝ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    rejection (DependentPairedTest.iid (Φ.law m₀) N) φ +
      (1 - rejection (DependentPairedTest.iid (Φ.law m₁) N) φ) ≥
      1 - Real.sqrt (1 - ρ ^ (2 * N)) :=
  finiteInfoHorizon_leCam_sum_errors
    (hellingerHorizon_of_affinity hm₀ hm₁ N hρ0 hρ) φ hφ

def unseparability_refines_transfer {M X Y : Type*} [Fintype X] [Fintype Y]
    {Φ₁ : ObsChannel M X} {Φ₂ : ObsChannel M Y} {H₀ H₁ : Set M}
    (h : Refines Φ₁ Φ₂) :
    UnseparabilityCert Φ₁ H₀ H₁ → UnseparabilityCert Φ₂ H₀ H₁
  | .structural c =>
      .structural
        { m₀ := c.m₀
          hm₀ := c.hm₀
          m₁ := c.m₁
          hm₁ := c.hm₁
          eq_law := refines_obsEquiv h c.eq_law }
  | .tvClosure c =>
      .tvClosure
        { m₁ := c.m₁
          hm₁ := c.hm₁
          approx := fun ε hε => by
            obtain ⟨m₀, hm₀, hlt⟩ := c.approx ε hε
            exact ⟨m₀, hm₀, (refines_tv_le h c.m₁ m₀).trans_lt hlt⟩ }
  | .finiteHorizon N δ c =>
      .finiteHorizon N δ
        { m₀ := c.m₀
          hm₀ := c.hm₀
          m₁ := c.m₁
          hm₁ := c.hm₁
          tv_bound := (refines_iid_tv_le h c.m₁ c.m₀ N).trans c.tv_bound }

end Rhone.Statistics.ObservationChannel
