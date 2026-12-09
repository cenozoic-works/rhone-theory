/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocusStationary
public import Rhone.Statistics.SamplingFormulas.IslandPairAllelicIdentity
public import Rhone.Statistics.SamplingFormulas.VariableSizeThreeAllelicIdentity

/-!
# Refutation of universal Ewens sampling probabilities for the island Wright–Fisher diffusion

On the two-deme `K`-allele product simplex `islandSimplex K` (`Δ_{K-1} × Δ_{K-1}`), the symmetric
island Wright–Fisher diffusion with within-deme pair coalescence rate `1`, parent-independent
uniform mutation rate `θ / 2` per lineage, and per-lineage migration rate `γ / 2` (pair total `γ`,
matching `Rhone.Statistics.IslandPairAllelicIdentity`) admits a stationary
probability measure `ν_K` for every `K ≥ 1`, `γ ≥ 0`, `θ ≥ 0`.

For every stationary law `ν_K`, the exact equilibrium same-deme and between-deme pair homozygosities
are
  `h_S^{(K)} = (γ + θ + (θ + 2γ) θ / K) / (2γθ + γ + θ² + θ)`,
  `h_D^{(K)} = (γ + (1 + θ + 2γ) θ / K) / (2γθ + γ + θ² + θ)`.
As `K → ∞`, these converge to `(γ + θ) / (2γθ + γ + θ² + θ)` and `γ / (2γθ + γ + θ² + θ)`.
At `γ = 1, θ = 1`, the infinite-alleles diffusion yields same-deme pair agreement `2/5`, split-deme
pair agreement `1/5` (neither equal to ESF `1/2`, and strictly distinct so no single Ewens
parameter fits both), and same-deme triple agreement `26/115`, whose `θ`-free ESF-relation defect
`26/115 - 2 (2/5)² / (1 + 2/5) = -2/805 ≠ 0` rules out any Ewens parameter even within a single
deme.

Source: durrett2008, sec. 4.6.1, Thm 4.12, eq. (4.10), p. 150; ewens1972, eqs. (29)–(30).
-/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Finset Set Filter Topology MvPolynomial
open Rhone.Statistics.IslandPairAllelicIdentity Rhone.Statistics.VariableSizeThreeAllelicIdentity

/-- Swap the two demes `0 ↔ 1`. -/
def otherDeme (d : Fin 2) : Fin 2 := if d = 0 then 1 else 0

@[simp] theorem otherDeme_zero : otherDeme 0 = 1 := rfl
@[simp] theorem otherDeme_one : otherDeme 1 = 0 := rfl

theorem otherDeme_otherDeme (d : Fin 2) : otherDeme (otherDeme d) = d := by
  fin_cases d <;> rfl

theorem otherDeme_ne (d : Fin 2) : otherDeme d ≠ d := by
  fin_cases d <;> decide

/-- Product of two `K`-allele simplices representing allele frequencies in two demes. -/
def islandSimplex (K : ℕ) : Set (Fin 2 × Fin K → ℝ) :=
  {x | (∀ d i, 0 ≤ x (d, i)) ∧ ∀ d : Fin 2, ∑ i : Fin K, x (d, i) = 1}

theorem isCompact_islandSimplex (K : ℕ) : IsCompact (islandSimplex K) := by
  have hsub : islandSimplex K ⊆ Set.Icc (0 : Fin 2 × Fin K → ℝ) 1 := by
    intro x hx
    refine ⟨fun p => hx.1 p.1 p.2, fun p => ?_⟩
    have h := single_le_sum (fun i _ => hx.1 p.1 i) (mem_univ p.2)
    rw [hx.2 p.1] at h
    exact h
  have hclosed : IsClosed (islandSimplex K) := by
    have heq : islandSimplex K =
        (⋂ p : Fin 2 × Fin K, {x : Fin 2 × Fin K → ℝ | 0 ≤ x p}) ∩
        (⋂ d : Fin 2, {x : Fin 2 × Fin K → ℝ | ∑ i : Fin K, x (d, i) = 1}) := by
      ext x
      simp [islandSimplex]
    rw [heq]
    exact (isClosed_iInter fun p => isClosed_le continuous_const (continuous_apply p)).inter
      (isClosed_iInter fun d =>
        isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply (d, i)) continuous_const)
  exact isCompact_Icc.of_isClosed_subset hclosed hsub

instance instCompactSpaceIslandSimplex (K : ℕ) : CompactSpace (islandSimplex K) :=
  isCompact_iff_compactSpace.mp (isCompact_islandSimplex K)

/-- Per-coordinate mutation + migration drift of the two-deme `K`-allele island diffusion. -/
noncomputable def ewensIslandDrift (γ θ : ℝ) (K : ℕ) (d : Fin 2) (i : Fin K) :
    MvPolynomial (Fin 2 × Fin K) ℝ :=
  C (θ / 2) * (C ((1 : ℝ) / K) - X (d, i)) + C (γ / 2) * (X (otherDeme d, i) - X (d, i))

/-- Polynomial generator of the symmetric two-deme `K`-allele island Wright–Fisher diffusion:
within-deme pair coalescence rate `1`, parent-independent uniform mutation `θ / 2` per lineage,
and symmetric per-lineage migration `γ / 2`. -/
noncomputable def islandGenerator (γ θ : ℝ) (K : ℕ) (f : MvPolynomial (Fin 2 × Fin K) ℝ) :
    MvPolynomial (Fin 2 × Fin K) ℝ :=
  C (1 / 2 : ℝ) *
      (∑ d : Fin 2, ∑ i : Fin K, ∑ j : Fin K,
        X (d, i) * (C (if i = j then (1 : ℝ) else 0) - X (d, j)) *
          pderiv (d, i) (pderiv (d, j) f)) +
    ∑ d : Fin 2, ∑ i : Fin K, ewensIslandDrift γ θ K d i * pderiv (d, i) f

noncomputable def islandGeneratorLin (γ θ : ℝ) (K : ℕ) :
    MvPolynomial (Fin 2 × Fin K) ℝ →ₗ[ℝ] MvPolynomial (Fin 2 × Fin K) ℝ where
  toFun := islandGenerator γ θ K
  map_add' f g := by
    simp only [islandGenerator, map_add, mul_add, sum_add_distrib]
    abel
  map_smul' c f := by
    simp only [islandGenerator, Derivation.map_smul, RingHom.id_apply, mul_smul_comm,
      ← Finset.smul_sum, ← smul_add]

/-- A stationary probability measure on `islandSimplex K` annihilates `islandGenerator γ θ K`
on all polynomials. -/
def IsIslandStationaryLaw (γ θ : ℝ) (K : ℕ) (ν : Measure (islandSimplex K)) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ f : MvPolynomial (Fin 2 × Fin K) ℝ,
    ∫ x, eval (x : Fin 2 × Fin K → ℝ) (islandGenerator γ θ K f) ∂ν = 0

section PositiveMaximumPrinciple

private noncomputable def demeSliceHom {K : ℕ} (d : Fin 2) (x : Fin 2 × Fin K → ℝ) :
    MvPolynomial (Fin 2 × Fin K) ℝ →ₐ[ℝ] MvPolynomial (Fin K) ℝ :=
  MvPolynomial.aeval fun p => if p.1 = d then X p.2 else C (x p)

private def replaceDeme {K : ℕ} (d : Fin 2) (x : Fin 2 × Fin K → ℝ) (y : Fin K → ℝ) :
    Fin 2 × Fin K → ℝ :=
  fun p => if p.1 = d then y p.2 else x p

private theorem demeSliceHom_X {K : ℕ} (d : Fin 2) (x : Fin 2 × Fin K → ℝ) (p : Fin 2 × Fin K) :
    demeSliceHom d x (X p) = if p.1 = d then X p.2 else C (x p) := by
  simp [demeSliceHom]

private theorem eval_demeSliceHom {K : ℕ} (d : Fin 2) (x : Fin 2 × Fin K → ℝ) (y : Fin K → ℝ)
    (f : MvPolynomial (Fin 2 × Fin K) ℝ) :
    eval y (demeSliceHom d x f) = eval (replaceDeme d x y) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [demeSliceHom]
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    rw [map_mul, map_mul, map_mul, hp, demeSliceHom_X, eval_X]
    by_cases h : k.1 = d
    · simp [replaceDeme, h]
    · simp [replaceDeme, h]

private theorem eval_demeSliceHom_self {K : ℕ} (d : Fin 2) (x : Fin 2 × Fin K → ℝ)
    (f : MvPolynomial (Fin 2 × Fin K) ℝ) :
    eval (fun i => x (d, i)) (demeSliceHom d x f) = eval x f := by
  have hrep : replaceDeme d x (fun i => x (d, i)) = x := by
    funext ⟨d', i⟩
    by_cases h : d' = d <;> simp [replaceDeme, h]
  rw [eval_demeSliceHom, hrep]

private theorem pderiv_demeSliceHom {K : ℕ} (d : Fin 2) (x : Fin 2 × Fin K → ℝ) (i : Fin K)
    (f : MvPolynomial (Fin 2 × Fin K) ℝ) :
    pderiv i (demeSliceHom d x f) = demeSliceHom d x (pderiv (d, i) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [demeSliceHom]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    rcases k with ⟨d', j⟩
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp, demeSliceHom_X]
    by_cases hd : d' = d
    · subst hd
      by_cases hij : j = i
      · subst hij; simp [pderiv_X]
      · simp [pderiv_X, hij]
    · simp [pderiv_X, hd]

private theorem eval_islandGenerator_nonpos_of_isMax {K : ℕ} (hK : 0 < K)
    {γ θ : ℝ} (hγ : 0 ≤ γ) (hθ : 0 ≤ θ) {f : MvPolynomial (Fin 2 × Fin K) ℝ}
    {x : Fin 2 × Fin K → ℝ} (hx : x ∈ islandSimplex K)
    (hmax : ∀ y ∈ islandSimplex K, eval y f ≤ eval x f) :
    eval x (islandGenerator γ θ K f) ≤ 0 := by
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hdeme : ∀ d : Fin 2,
      eval x (C (1 / 2 : ℝ) *
        (∑ i : Fin K, ∑ j : Fin K,
          X (d, i) * (C (if i = j then (1 : ℝ) else 0) - X (d, j)) *
            pderiv (d, i) (pderiv (d, j) f)) +
        ∑ i : Fin K, ewensIslandDrift γ θ K d i * pderiv (d, i) f) ≤ 0 := by
    intro d
    let bd : Fin K → MvPolynomial (Fin K) ℝ := fun i =>
      C θ * (C ((1 : ℝ) / K) - X i) + C γ * (C (x (otherDeme d, i)) - X i)
    have hbd0 : ∑ i : Fin K, eval (fun k => x (d, k)) (bd i) = 0 := by
      simp only [bd, map_add, map_mul, map_sub, eval_C, eval_X, sum_add_distrib, ← mul_sum,
        sum_sub_distrib, hx.2 d, hx.2 (otherDeme d), sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hKr]
      ring
    have hbdpos : ∀ i : Fin K, x (d, i) = 0 → 0 ≤ eval (fun k => x (d, k)) (bd i) := by
      intro i hi
      simp only [bd, map_add, map_mul, map_sub, eval_C, eval_X, hi, sub_zero]
      have hxoth : 0 ≤ x (otherDeme d, i) := hx.1 (otherDeme d) i
      positivity
    have hmaxd : ∀ y : Fin K → ℝ, (∀ i, 0 ≤ y i) → ∑ i, y i = 1 →
        eval y (demeSliceHom d x f) ≤ eval (fun i => x (d, i)) (demeSliceHom d x f) := by
      intro y hy0 hy1
      rw [eval_demeSliceHom, eval_demeSliceHom_self]
      refine hmax (replaceDeme d x y) ⟨?_, ?_⟩
      · intro d' i
        by_cases h : d' = d
        · simp [replaceDeme, h, hy0 i]
        · simp [replaceDeme, h, hx.1 d' i]
      · intro d'
        by_cases h : d' = d
        · simp [replaceDeme, h, hy1]
        · simp [replaceDeme, h, hx.2 d']
    have hOp := eval_simplexDiffusionOp_nonpos_of_isMax (b := bd) (f := demeSliceHom d x f)
      (x := fun i => x (d, i)) (hx.1 d) (hx.2 d) hmaxd hbd0 hbdpos
    have hident :
        eval x (C (1 / 2 : ℝ) *
          (∑ i : Fin K, ∑ j : Fin K,
            X (d, i) * (C (if i = j then (1 : ℝ) else 0) - X (d, j)) *
              pderiv (d, i) (pderiv (d, j) f)) +
          ∑ i : Fin K, ewensIslandDrift γ θ K d i * pderiv (d, i) f) =
        (1 / 2 : ℝ) * eval (fun k => x (d, k)) (simplexDiffusionOp bd (demeSliceHom d x f)) := by
      simp only [simplexDiffusionOp, map_add, map_mul, map_sum, map_sub, eval_C, eval_X,
        pderiv_demeSliceHom, eval_demeSliceHom_self, bd, ewensIslandDrift]
      rw [mul_add]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hident]
    linarith
  have hsplit : eval x (islandGenerator γ θ K f) =
      ∑ d : Fin 2, eval x (C (1 / 2 : ℝ) *
        (∑ i : Fin K, ∑ j : Fin K,
          X (d, i) * (C (if i = j then (1 : ℝ) else 0) - X (d, j)) *
            pderiv (d, i) (pderiv (d, j) f)) +
        ∑ i : Fin K, ewensIslandDrift γ θ K d i * pderiv (d, i) f) := by
    simp only [islandGenerator, map_add, map_mul, map_sum, eval_C, mul_sum, sum_add_distrib]
  rw [hsplit]
  exact Finset.sum_nonpos fun d _ => hdeme d

private theorem exists_nonneg_eval_islandGenerator {K : ℕ} (hK : 0 < K)
    {γ θ : ℝ} (hγ : 0 ≤ γ) (hθ : 0 ≤ θ) (f : MvPolynomial (Fin 2 × Fin K) ℝ) :
    ∃ x ∈ islandSimplex K, 0 ≤ eval x (islandGenerator γ θ K f) := by
  have hne : (islandSimplex K).Nonempty := by
    refine ⟨fun _ => (1 : ℝ) / K, fun _ _ => by positivity, fun _ => ?_⟩
    have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    simp [hKr]
  obtain ⟨x, hx, hxmax⟩ := (isCompact_islandSimplex K).exists_isMaxOn hne
    (MvPolynomial.continuous_eval (-f)).continuousOn
  have h := eval_islandGenerator_nonpos_of_isMax hK hγ hθ hx (fun y hy => hxmax hy)
  have hneg : islandGenerator γ θ K (-f) = -islandGenerator γ θ K f := by
    change islandGeneratorLin γ θ K (-f) = -islandGeneratorLin γ θ K f
    exact map_neg _ f
  rw [hneg, map_neg] at h
  exact ⟨x, hx, by linarith⟩

private noncomputable def polyOnIslandSimplex (K : ℕ) :
    MvPolynomial (Fin 2 × Fin K) ℝ →ₗ[ℝ] C(islandSimplex K, ℝ) where
  toFun f := ⟨fun x => eval (x : Fin 2 × Fin K → ℝ) f,
    (MvPolynomial.continuous_eval f).comp continuous_subtype_val⟩
  map_add' f g := by ext x; simp
  map_smul' c f := by ext x; simp

/-- Existence of a stationary probability law for the two-deme `K`-allele island Wright–Fisher
diffusion for every `K ≥ 1`, `γ ≥ 0`, `θ ≥ 0`. -/
theorem exists_isIslandStationaryLaw {K : ℕ} (hK : 0 < K) {γ θ : ℝ} (hγ : 0 ≤ γ) (hθ : 0 ≤ θ) :
    ∃ ν : Measure (islandSimplex K), IsIslandStationaryLaw γ θ K ν := by
  set S := islandSimplex K
  set Gen := (polyOnIslandSimplex K).comp (islandGeneratorLin γ θ K) with hGen
  set M : Set C(S, ℝ) := (LinearMap.range Gen : Set C(S, ℝ))
  set s : Set C(S, ℝ) := {g | MapsTo (⇑g) univ (Iio 0)} with hs
  have hs_open : IsOpen s := ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_Iio
  have hs_mem : ∀ g : C(S, ℝ), g ∈ s ↔ ∀ x, g x < 0 := fun g => by simp [hs, MapsTo]
  have hs_conv : Convex ℝ s := by
    intro g hg h hh a b ha hb hab
    rw [hs_mem] at hg hh ⊢
    intro x
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab; subst hab; linarith [hh x]
    · nlinarith [mul_neg_of_pos_of_neg ha' (hg x), mul_nonpos_of_nonneg_of_nonpos hb (hh x).le]
  have hdisj : Disjoint s M := by
    rw [Set.disjoint_left]
    rintro g hgs ⟨f, rfl⟩
    obtain ⟨x, hx, hx0⟩ := exists_nonneg_eval_islandGenerator hK hγ hθ f
    have hlt := (hs_mem _).1 hgs ⟨x, hx⟩
    exact absurd hx0 (not_le.2 hlt)
  obtain ⟨Λ, u, hΛs, hΛM⟩ :=
    geometric_hahn_banach_open hs_conv hs_open (LinearMap.range Gen).convex hdisj
  have hu0 : u ≤ 0 := by simpa using hΛM 0 (LinearMap.range Gen).zero_mem
  have hΛM0 : ∀ f, Λ (Gen f) = 0 := by
    intro f
    by_contra hne
    have h1 := hΛM (((u - 1) / Λ (Gen f)) • Gen f) ⟨((u - 1) / Λ (Gen f)) • f, by rw [map_smul]⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h1
    linarith
  have hneg : ∀ g : C(S, ℝ), (∀ x, g x < 0) → Λ g < 0 := fun g hg =>
    (hΛs g ((hs_mem g).2 hg)).trans_le hu0
  have hpos : ∀ g : C(S, ℝ), (∀ x, 0 ≤ g x) → 0 ≤ Λ g := fun g hg =>
    nonneg_of_neg_on_neg Λ hneg hg
  have hΛ1 : 0 < Λ 1 := by
    have h := hneg (-1) fun x => by simp
    rw [map_neg] at h
    linarith
  set c : ℝ := (Λ 1)⁻¹ with hc
  let L : CompactlySupportedContinuousMap S ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun h => c * Λ h.toContinuousMap
      map_add' := fun h₁ h₂ => by
        have : (h₁ + h₂).toContinuousMap = h₁.toContinuousMap + h₂.toContinuousMap := by
          ext x; simp
        rw [this, map_add, mul_add]
      map_smul' := fun a h => by
        have : (a • h).toContinuousMap = a • h.toContinuousMap := by ext x; simp
        rw [this, map_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul]
        ring }
  let Lp := PositiveLinearMap.mk₀ L fun h hh => mul_nonneg (inv_nonneg.2 hΛ1.le)
    (hpos _ fun x => by simpa using (CompactlySupportedContinuousMap.le_def.1 hh x))
  set μ := RealRMK.rieszMeasure Lp
  have hint : ∀ g : C(S, ℝ), ∫ x, g x ∂μ = c * Λ g := fun g =>
    RealRMK.integral_rieszMeasure Lp (CompactlySupportedContinuousMap.continuousMapEquiv g)
  have hprob : IsProbabilityMeasure μ := by
    have h1 := hint 1
    simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one] at h1
    rw [hc, inv_mul_cancel₀ hΛ1.ne'] at h1
    refine ⟨?_⟩
    rw [measureReal_def, ENNReal.toReal_eq_one_iff] at h1
    exact h1
  refine ⟨μ, hprob, fun f => ?_⟩
  have h := hint (Gen f)
  rw [hΛM0 f, mul_zero] at h
  exact h

end PositiveMaximumPrinciple

section StationaryMoments

/-- Same-deme pair homozygosity polynomial `(1/2) ∑_d ∑_i x_{d,i}^2`. -/
noncomputable def sameDemePairPoly (K : ℕ) : MvPolynomial (Fin 2 × Fin K) ℝ :=
  C (1 / 2 : ℝ) * ∑ d : Fin 2, ∑ i : Fin K, X (d, i) ^ 2

/-- Between-deme pair homozygosity polynomial `∑_i x_{0,i} x_{1,i}`. -/
noncomputable def diffDemePairPoly (K : ℕ) : MvPolynomial (Fin 2 × Fin K) ℝ :=
  ∑ i : Fin K, X (0, i) * X (1, i)

/-- Same-deme triple homozygosity polynomial `(1/2) ∑_d ∑_i x_{d,i}^3`. -/
noncomputable def sameDemeTriplePoly (K : ℕ) : MvPolynomial (Fin 2 × Fin K) ℝ :=
  C (1 / 2 : ℝ) * ∑ d : Fin 2, ∑ i : Fin K, X (d, i) ^ 3

/-- Mixed `(2,1)` triple homozygosity polynomial `(1/2) ∑_d ∑_i x_{d,i}^2 x_{other d, i}`. -/
noncomputable def mixedTriplePoly (K : ℕ) : MvPolynomial (Fin 2 × Fin K) ℝ :=
  C (1 / 2 : ℝ) * ∑ d : Fin 2, ∑ i : Fin K, X (d, i) ^ 2 * X (otherDeme d, i)

/-- Stationary same-deme pair homozygosity `h_S^{(K)}`. -/
noncomputable def islandSamePair {K : ℕ} (ν : Measure (islandSimplex K)) : ℝ :=
  ∫ x, eval (x : Fin 2 × Fin K → ℝ) (sameDemePairPoly K) ∂ν

/-- Stationary between-deme pair homozygosity `h_D^{(K)}`. -/
noncomputable def islandDiffPair {K : ℕ} (ν : Measure (islandSimplex K)) : ℝ :=
  ∫ x, eval (x : Fin 2 × Fin K → ℝ) (diffDemePairPoly K) ∂ν

/-- Stationary same-deme triple homozygosity `s_3^{(K)}`. -/
noncomputable def islandSameTriple {K : ℕ} (ν : Measure (islandSimplex K)) : ℝ :=
  ∫ x, eval (x : Fin 2 × Fin K → ℝ) (sameDemeTriplePoly K) ∂ν

/-- Stationary mixed `(2,1)` triple homozygosity `m_{21}^{(K)}`. -/
noncomputable def islandMixedTriple {K : ℕ} (ν : Measure (islandSimplex K)) : ℝ :=
  ∫ x, eval (x : Fin 2 × Fin K → ℝ) (mixedTriplePoly K) ∂ν

private theorem integrable_eval_island {K : ℕ} (ν : Measure (islandSimplex K)) [IsFiniteMeasure ν]
    (p : MvPolynomial (Fin 2 × Fin K) ℝ) :
    Integrable (fun x : islandSimplex K => eval (x : Fin 2 × Fin K → ℝ) p) ν :=
  ((MvPolynomial.continuous_eval p).comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem c_half_mul_two {K : ℕ} :
    C (1 / 2 : ℝ) * (2 : MvPolynomial (Fin 2 × Fin K) ℝ) = 1 := by
  rw [← map_ofNat C 2, ← map_mul]
  norm_num

private theorem c_half_mul_three {K : ℕ} :
    C (1 / 2 : ℝ) * (3 : MvPolynomial (Fin 2 × Fin K) ℝ) = C (3 / 2 : ℝ) := by
  rw [← map_ofNat C 3, ← map_mul]
  norm_num

private theorem c_three_halves_mul_two {K : ℕ} :
    C (3 / 2 : ℝ) * (2 : MvPolynomial (Fin 2 × Fin K) ℝ) = C (3 : ℝ) := by
  rw [← map_ofNat C 2, ← map_mul]
  norm_num

private theorem pderiv_sameDemePairPoly {K : ℕ} (d : Fin 2) (i : Fin K) :
    pderiv (d, i) (sameDemePairPoly K) = X (d, i) := by
  rw [sameDemePairPoly, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero,
    add_zero, map_sum]
  rw [Finset.sum_eq_single d]
  · rw [map_sum, Finset.sum_eq_single i]
    · simp only [Derivation.leibniz_pow, pderiv_X, Pi.single_apply, ↓reduceIte, nsmul_eq_mul,
        smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
      calc C (1 / 2 : ℝ) * (2 * X (d, i)) = (C (1 / 2 : ℝ) * 2) * X (d, i) := by ring
        _ = X (d, i) := by rw [c_half_mul_two, one_mul]
    · intro j _ hji
      simp [Derivation.leibniz_pow, pderiv_X, hji]
    · simp
  · intro d' _ hd'
    rw [map_sum]
    exact Finset.sum_eq_zero fun j _ => by
      simp [Derivation.leibniz_pow, pderiv_X, hd']
  · simp

private theorem pderiv_diffDemePairPoly {K : ℕ} (d : Fin 2) (i : Fin K) :
    pderiv (d, i) (diffDemePairPoly K) = X (otherDeme d, i) := by
  rw [diffDemePairPoly, map_sum, Finset.sum_eq_single i]
  · fin_cases d <;> simp [Derivation.leibniz, pderiv_X]
  · intro j _ hji
    simp [Derivation.leibniz, pderiv_X, hji]
  · simp

private theorem pderiv_sameDemeTriplePoly {K : ℕ} (d : Fin 2) (i : Fin K) :
    pderiv (d, i) (sameDemeTriplePoly K) = C (3 / 2 : ℝ) * X (d, i) ^ 2 := by
  rw [sameDemeTriplePoly, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero,
    add_zero, map_sum]
  rw [Finset.sum_eq_single d]
  · rw [map_sum, Finset.sum_eq_single i]
    · simp only [Derivation.leibniz_pow, pderiv_X, Pi.single_apply, ↓reduceIte, nsmul_eq_mul,
        smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, mul_one]
      calc C (1 / 2 : ℝ) * (3 * X (d, i) ^ 2) = (C (1 / 2 : ℝ) * 3) * X (d, i) ^ 2 := by ring
        _ = C (3 / 2 : ℝ) * X (d, i) ^ 2 := by rw [c_half_mul_three]
    · intro j _ hji
      simp [Derivation.leibniz_pow, pderiv_X, hji]
    · simp
  · intro d' _ hd'
    rw [map_sum]
    exact Finset.sum_eq_zero fun j _ => by
      simp [Derivation.leibniz_pow, pderiv_X, hd']
  · simp

private theorem pderiv_mixedTriplePoly {K : ℕ} (d : Fin 2) (i : Fin K) :
    pderiv (d, i) (mixedTriplePoly K) =
      X (d, i) * X (otherDeme d, i) + C (1 / 2 : ℝ) * X (otherDeme d, i) ^ 2 := by
  rw [mixedTriplePoly, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero,
    add_zero, map_sum]
  have hinner : ∀ d' : Fin 2,
      pderiv (d, i) (∑ j : Fin K,
        (X (d', j) : MvPolynomial (Fin 2 × Fin K) ℝ) ^ 2 * X (otherDeme d', j)) =
      pderiv (d, i)
        ((X (d', i) : MvPolynomial (Fin 2 × Fin K) ℝ) ^ 2 * X (otherDeme d', i)) := by
    intro d'
    rw [map_sum, Finset.sum_eq_single i]
    · intro j _ hji
      simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, hji]
    · simp
  simp_rw [hinner, Fin.sum_univ_two, otherDeme_zero, otherDeme_one]
  fin_cases d
  · change C (1 / 2 : ℝ) *
        (pderiv ((0 : Fin 2), i)
            ((X (0, i) : MvPolynomial (Fin 2 × Fin K) ℝ) ^ 2 * X (1, i)) +
          pderiv ((0 : Fin 2), i)
            ((X (1, i) : MvPolynomial (Fin 2 × Fin K) ℝ) ^ 2 * X (0, i))) =
      X ((0 : Fin 2), i) * X (otherDeme 0, i) + C (1 / 2 : ℝ) * X (otherDeme 0, i) ^ 2
    have hsum : pderiv ((0 : Fin 2), i)
          ((X (0, i) : MvPolynomial (Fin 2 × Fin K) ℝ) ^ 2 * X (1, i)) +
        pderiv ((0 : Fin 2), i)
          ((X (1, i) : MvPolynomial (Fin 2 × Fin K) ℝ) ^ 2 * X (0, i)) =
        2 * (X (0, i) * X (1, i)) + X (1, i) ^ 2 := by
      simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
      ring
    rw [otherDeme_zero, hsum]
    have h2 : (C (1 / 2 : ℝ) : MvPolynomial (Fin 2 × Fin K) ℝ) * 2 = 1 := c_half_mul_two
    linear_combination (X ((0 : Fin 2), i) * X ((1 : Fin 2), i)) * h2
  · change C (1 / 2 : ℝ) *
        (pderiv ((1 : Fin 2), i)
            ((X (0, i) : MvPolynomial (Fin 2 × Fin K) ℝ) ^ 2 * X (1, i)) +
          pderiv ((1 : Fin 2), i)
            ((X (1, i) : MvPolynomial (Fin 2 × Fin K) ℝ) ^ 2 * X (0, i))) =
      X ((1 : Fin 2), i) * X (otherDeme 1, i) + C (1 / 2 : ℝ) * X (otherDeme 1, i) ^ 2
    have hsum : pderiv ((1 : Fin 2), i)
          ((X (0, i) : MvPolynomial (Fin 2 × Fin K) ℝ) ^ 2 * X (1, i)) +
        pderiv ((1 : Fin 2), i)
          ((X (1, i) : MvPolynomial (Fin 2 × Fin K) ℝ) ^ 2 * X (0, i)) =
        2 * (X (1, i) * X (0, i)) + X (0, i) ^ 2 := by
      simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
      ring
    rw [otherDeme_one, hsum]
    have h2 : (C (1 / 2 : ℝ) : MvPolynomial (Fin 2 × Fin K) ℝ) * 2 = 1 := c_half_mul_two
    linear_combination (X ((1 : Fin 2), i) * X ((0 : Fin 2), i)) * h2

private theorem pderiv_pderiv_sameDemeTriplePoly {K : ℕ} (d : Fin 2) (i j : Fin K) :
    pderiv (d, i) (pderiv (d, j) (sameDemeTriplePoly K)) =
      if i = j then C (3 : ℝ) * X (d, i) else 0 := by
  rw [pderiv_sameDemeTriplePoly]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero,
      Derivation.leibniz_pow, pderiv_X, Pi.single_apply, nsmul_eq_mul, Nat.cast_ofNat,
      Nat.reduceSub, pow_one, mul_one]
    calc C (3 / 2 : ℝ) * (2 * X (d, i)) = (C (3 / 2 : ℝ) * 2) * X (d, i) := by ring
      _ = C (3 : ℝ) * X (d, i) := by rw [c_three_halves_mul_two]
  · simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, h, Ne.symm h]

private theorem pderiv_pderiv_mixedTriplePoly {K : ℕ} (d : Fin 2) (i j : Fin K) :
    pderiv (d, i) (pderiv (d, j) (mixedTriplePoly K)) =
      if i = j then X (otherDeme d, i) else 0 := by
  rw [pderiv_mixedTriplePoly]
  have hne : otherDeme d ≠ d := otherDeme_ne d
  by_cases h : i = j
  · subst h
    simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, hne]
  · simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, hne, h, Ne.symm h]

/-- Exact generator identity for `sameDemePairPoly` on `islandSimplex K`. -/
theorem eval_islandGenerator_sameDemePairPoly {K : ℕ} (γ θ : ℝ) {x : Fin 2 × Fin K → ℝ}
    (hx : x ∈ islandSimplex K) :
    eval x (islandGenerator γ θ K (sameDemePairPoly K)) =
      (1 + θ / K) - (1 + θ + γ) * eval x (sameDemePairPoly K) +
        γ * eval x (diffDemePairPoly K) := by
  have h2nd : ∀ d : Fin 2, ∀ i j : Fin K,
      pderiv (d, i) (pderiv (d, j) (sameDemePairPoly K)) =
        if i = j then 1 else 0 := fun d i j => by
    rw [pderiv_sameDemePairPoly, pderiv_X, Pi.single_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [islandGenerator]
  simp_rw [h2nd, pderiv_sameDemePairPoly]
  simp only [map_add, map_mul, map_sum, map_sub, eval_C, eval_X, ewensIslandDrift]
  have hS : eval x (sameDemePairPoly K) = (1 / 2 : ℝ) *
      (∑ i : Fin K, x (0, i) ^ 2 + ∑ i : Fin K, x (1, i) ^ 2) := by
    simp [sameDemePairPoly, Fin.sum_univ_two]
  have hD : eval x (diffDemePairPoly K) = ∑ i : Fin K, x (0, i) * x (1, i) := by
    simp [diffDemePairPoly]
  have hsec : ∀ d : Fin 2,
      ∑ i : Fin K, ∑ j : Fin K,
        x (d, i) * ((if i = j then (1 : ℝ) else 0) - x (d, j)) *
          (eval x (if i = j then (1 : MvPolynomial (Fin 2 × Fin K) ℝ) else 0)) =
      1 - ∑ i : Fin K, x (d, i) ^ 2 := by
    intro d
    have hinner : ∀ i : Fin K,
        ∑ j : Fin K, x (d, i) * ((if i = j then (1 : ℝ) else 0) - x (d, j)) *
          (eval x (if i = j then (1 : MvPolynomial (Fin 2 × Fin K) ℝ) else 0)) =
        x (d, i) - x (d, i) ^ 2 := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro j _ hji; simp [Ne.symm hji]
      · simp
    simp_rw [hinner, sum_sub_distrib, hx.2 d]
  have hdrift : ∀ d : Fin 2,
      ∑ i : Fin K, (θ / 2 * (1 / (K : ℝ) - x (d, i)) +
          γ / 2 * (x (otherDeme d, i) - x (d, i))) * x (d, i) =
      θ / 2 * (1 / (K : ℝ) - ∑ i : Fin K, x (d, i) ^ 2) +
        γ / 2 * (∑ i : Fin K, x (0, i) * x (1, i) - ∑ i : Fin K, x (d, i) ^ 2) := by
    intro d
    have hcross : ∑ i : Fin K, x (otherDeme d, i) * x (d, i) =
        ∑ i : Fin K, x (0, i) * x (1, i) := by
      fin_cases d
      · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      · rfl
    have hterm : ∀ i : Fin K,
        (θ / 2 * (1 / (K : ℝ) - x (d, i)) +
          γ / 2 * (x (otherDeme d, i) - x (d, i))) * x (d, i) =
        (θ / 2 / (K : ℝ)) * x (d, i) - (θ / 2) * x (d, i) ^ 2 +
          (γ / 2) * (x (otherDeme d, i) * x (d, i)) - (γ / 2) * x (d, i) ^ 2 :=
      fun i => by ring
    simp only [hterm, sum_sub_distrib, sum_add_distrib, ← mul_sum, hx.2 d, hcross]
    ring
  simp_rw [hsec, hdrift, Fin.sum_univ_two, hS, hD]
  ring

/-- Exact generator identity for `diffDemePairPoly` on `islandSimplex K`. -/
theorem eval_islandGenerator_diffDemePairPoly {K : ℕ} (γ θ : ℝ) {x : Fin 2 × Fin K → ℝ}
    (hx : x ∈ islandSimplex K) :
    eval x (islandGenerator γ θ K (diffDemePairPoly K)) =
      θ / K + γ * eval x (sameDemePairPoly K) - (θ + γ) * eval x (diffDemePairPoly K) := by
  have h2nd : ∀ d : Fin 2, ∀ i j : Fin K,
      pderiv (d, i) (pderiv (d, j) (diffDemePairPoly K)) = 0 := fun d i j => by
    rw [pderiv_diffDemePairPoly, pderiv_X, Pi.single_apply]
    simp [otherDeme_ne d]
  rw [islandGenerator]
  simp_rw [h2nd, pderiv_diffDemePairPoly]
  simp only [mul_zero, sum_const_zero, zero_add, map_add, map_mul, map_sum, map_sub,
    eval_C, eval_X, ewensIslandDrift]
  have hS : eval x (sameDemePairPoly K) = (1 / 2 : ℝ) *
      (∑ i : Fin K, x (0, i) ^ 2 + ∑ i : Fin K, x (1, i) ^ 2) := by
    simp [sameDemePairPoly, Fin.sum_univ_two]
  have hD : eval x (diffDemePairPoly K) = ∑ i : Fin K, x (0, i) * x (1, i) := by
    simp [diffDemePairPoly]
  have hdrift : ∀ d : Fin 2,
      ∑ i : Fin K, (θ / 2 * (1 / (K : ℝ) - x (d, i)) +
          γ / 2 * (x (otherDeme d, i) - x (d, i))) * x (otherDeme d, i) =
      θ / 2 * (1 / (K : ℝ) - ∑ i : Fin K, x (0, i) * x (1, i)) +
        γ / 2 * (∑ i : Fin K, x (otherDeme d, i) ^ 2 - ∑ i : Fin K, x (0, i) * x (1, i)) := by
    intro d
    have hcross : ∑ i : Fin K, x (d, i) * x (otherDeme d, i) =
        ∑ i : Fin K, x (0, i) * x (1, i) := by
      fin_cases d
      · rfl
      · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hterm : ∀ i : Fin K,
        (θ / 2 * (1 / (K : ℝ) - x (d, i)) +
          γ / 2 * (x (otherDeme d, i) - x (d, i))) * x (otherDeme d, i) =
        (θ / 2 / (K : ℝ)) * x (otherDeme d, i) -
          (θ / 2) * (x (d, i) * x (otherDeme d, i)) +
          (γ / 2) * x (otherDeme d, i) ^ 2 -
          (γ / 2) * (x (d, i) * x (otherDeme d, i)) :=
      fun i => by ring
    simp only [hterm, sum_sub_distrib, sum_add_distrib, ← mul_sum, hx.2 (otherDeme d), hcross]
    ring
  simp_rw [hdrift, Fin.sum_univ_two, otherDeme_zero, otherDeme_one, hS, hD]
  ring

/-- Exact generator identity for `sameDemeTriplePoly` on `islandSimplex K`. -/
theorem eval_islandGenerator_sameDemeTriplePoly {K : ℕ} (γ θ : ℝ) :
    ∀ x : Fin 2 × Fin K → ℝ,
    eval x (islandGenerator γ θ K (sameDemeTriplePoly K)) =
      (3 + 3 * θ / (2 * K)) * eval x (sameDemePairPoly K) +
        (3 * γ / 2) * eval x (mixedTriplePoly K) -
        (3 + 3 * θ / 2 + 3 * γ / 2) * eval x (sameDemeTriplePoly K) := by
  intro x
  rw [islandGenerator]
  simp_rw [pderiv_pderiv_sameDemeTriplePoly, pderiv_sameDemeTriplePoly]
  simp only [map_add, map_mul, map_pow, map_sum, map_sub, eval_C, eval_X, ewensIslandDrift]
  have hS2 : eval x (sameDemePairPoly K) = (1 / 2 : ℝ) *
      ∑ d : Fin 2, ∑ i : Fin K, x (d, i) ^ 2 := by simp [sameDemePairPoly]
  have hS3 : eval x (sameDemeTriplePoly K) = (1 / 2 : ℝ) *
      ∑ d : Fin 2, ∑ i : Fin K, x (d, i) ^ 3 := by simp [sameDemeTriplePoly]
  have hM : eval x (mixedTriplePoly K) = (1 / 2 : ℝ) *
      ∑ d : Fin 2, ∑ i : Fin K, x (d, i) ^ 2 * x (otherDeme d, i) := by simp [mixedTriplePoly]
  have hsec : ∀ d : Fin 2,
      ∑ i : Fin K, ∑ j : Fin K,
        x (d, i) * ((if i = j then (1 : ℝ) else 0) - x (d, j)) *
          eval x (if i = j then C (3 : ℝ) * X (d, i) else 0) =
      3 * (∑ i : Fin K, x (d, i) ^ 2 - ∑ i : Fin K, x (d, i) ^ 3) := by
    intro d
    have hinner : ∀ i : Fin K,
        ∑ j : Fin K, x (d, i) * ((if i = j then (1 : ℝ) else 0) - x (d, j)) *
          eval x (if i = j then C (3 : ℝ) * X (d, i) else 0) =
        3 * (x (d, i) ^ 2 - x (d, i) ^ 3) := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro j _ hji; simp [Ne.symm hji]
      · simp
    simp_rw [hinner, ← mul_sum, sum_sub_distrib]
  have hdrift : ∀ d : Fin 2,
      ∑ i : Fin K, (θ / 2 * (1 / (K : ℝ) - x (d, i)) +
          γ / 2 * (x (otherDeme d, i) - x (d, i))) * (3 / 2 * x (d, i) ^ 2) =
      3 * θ / 4 * (1 / (K : ℝ) * ∑ i : Fin K, x (d, i) ^ 2 - ∑ i : Fin K, x (d, i) ^ 3) +
        3 * γ / 4 * (∑ i : Fin K, x (d, i) ^ 2 * x (otherDeme d, i) -
          ∑ i : Fin K, x (d, i) ^ 3) := by
    intro d
    have hterm : ∀ i : Fin K,
        (θ / 2 * (1 / (K : ℝ) - x (d, i)) +
          γ / 2 * (x (otherDeme d, i) - x (d, i))) * (3 / 2 * x (d, i) ^ 2) =
        (3 * θ / 4 / (K : ℝ)) * x (d, i) ^ 2 - (3 * θ / 4) * x (d, i) ^ 3 +
          (3 * γ / 4) * (x (d, i) ^ 2 * x (otherDeme d, i)) - (3 * γ / 4) * x (d, i) ^ 3 :=
      fun i => by ring
    simp only [hterm, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    ring
  simp only [hsec, hdrift, sum_add_distrib, sum_sub_distrib, ← mul_sum, hS2, hS3, hM]
  ring

/-- Exact generator identity for `mixedTriplePoly` on `islandSimplex K`. -/
theorem eval_islandGenerator_mixedTriplePoly {K : ℕ} (γ θ : ℝ) :
    ∀ x : Fin 2 × Fin K → ℝ,
    eval x (islandGenerator γ θ K (mixedTriplePoly K)) =
      (1 + θ / K) * eval x (diffDemePairPoly K) +
        (θ / (2 * K)) * eval x (sameDemePairPoly K) +
        (γ / 2) * eval x (sameDemeTriplePoly K) -
        (1 + 3 * θ / 2 + γ / 2) * eval x (mixedTriplePoly K) := by
  intro x
  rw [islandGenerator]
  simp_rw [pderiv_pderiv_mixedTriplePoly, pderiv_mixedTriplePoly]
  simp only [map_add, map_mul, map_pow, map_sum, map_sub, eval_C, eval_X, ewensIslandDrift]
  have hS2 : eval x (sameDemePairPoly K) = (1 / 2 : ℝ) *
      (∑ i : Fin K, x (0, i) ^ 2 + ∑ i : Fin K, x (1, i) ^ 2) := by
    simp [sameDemePairPoly, Fin.sum_univ_two]
  have hD2 : eval x (diffDemePairPoly K) = ∑ i : Fin K, x (0, i) * x (1, i) := by
    simp [diffDemePairPoly]
  have hS3 : eval x (sameDemeTriplePoly K) = (1 / 2 : ℝ) *
      (∑ i : Fin K, x (0, i) ^ 3 + ∑ i : Fin K, x (1, i) ^ 3) := by
    simp [sameDemeTriplePoly, Fin.sum_univ_two]
  have hM : eval x (mixedTriplePoly K) = (1 / 2 : ℝ) *
      (∑ i : Fin K, x (0, i) ^ 2 * x (1, i) + ∑ i : Fin K, x (1, i) ^ 2 * x (0, i)) := by
    simp [mixedTriplePoly, Fin.sum_univ_two]
  have hsec : ∀ d : Fin 2,
      ∑ i : Fin K, ∑ j : Fin K,
        x (d, i) * ((if i = j then (1 : ℝ) else 0) - x (d, j)) *
          eval x (if i = j then X (otherDeme d, i) else 0) =
      ∑ i : Fin K, (x (d, i) * x (otherDeme d, i) - x (d, i) ^ 2 * x (otherDeme d, i)) := by
    intro d
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hji; simp [Ne.symm hji]
    · simp
  simp_rw [hsec, Fin.sum_univ_two, otherDeme_zero, otherDeme_one, hS2, hD2, hS3, hM]
  have hterm : ∀ i : Fin K,
      (1 / 2 : ℝ) * ((x (0, i) * x (1, i) - x (0, i) ^ 2 * x (1, i)) +
          (x (1, i) * x (0, i) - x (1, i) ^ 2 * x (0, i))) +
        ((θ / 2 * (1 / (K : ℝ) - x (0, i)) + γ / 2 * (x (1, i) - x (0, i))) *
            (x (0, i) * x (1, i) + 1 / 2 * x (1, i) ^ 2) +
          (θ / 2 * (1 / (K : ℝ) - x (1, i)) + γ / 2 * (x (0, i) - x (1, i))) *
            (x (1, i) * x (0, i) + 1 / 2 * x (0, i) ^ 2)) =
      (1 + θ / K) * (x (0, i) * x (1, i)) +
        (θ / (2 * K)) * ((1 / 2 : ℝ) * (x (0, i) ^ 2 + x (1, i) ^ 2)) +
        (γ / 2) * ((1 / 2 : ℝ) * (x (0, i) ^ 3 + x (1, i) ^ 3)) -
        (1 + 3 * θ / 2 + γ / 2) *
          ((1 / 2 : ℝ) * (x (0, i) ^ 2 * x (1, i) + x (1, i) ^ 2 * x (0, i))) :=
    fun i => by ring
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hterm i
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hsum ⊢
  exact hsum

/-- Denominator `2γθ + γ + θ² + θ` of the two-deme island pair homozygosity. -/
def islandPairDenom (γ θ : ℝ) : ℝ := 2 * γ * θ + γ + θ ^ 2 + θ

theorem islandPairDenom_pos {γ θ : ℝ} (hγ : 0 < γ) (hθ : 0 < θ) :
    0 < islandPairDenom γ θ := by
  unfold islandPairDenom
  positivity

/-- Exact finite-`K` stationary same-deme and between-deme pair homozygosities for every
stationary law `ν` of the two-deme `K`-allele island Wright–Fisher diffusion. -/
theorem islandPair_stationary_eq {K : ℕ} (_hK : 0 < K) {γ θ : ℝ} (hγ : 0 < γ) (hθ : 0 < θ)
    {ν : Measure (islandSimplex K)} (hν : IsIslandStationaryLaw γ θ K ν) :
    islandSamePair ν =
        (γ + θ + (θ + 2 * γ) * θ / K) / islandPairDenom γ θ ∧
      islandDiffPair ν =
        (γ + (1 + θ + 2 * γ) * θ / K) / islandPairDenom γ θ := by
  let _ : IsProbabilityMeasure ν := hν.1
  have h1 := hν.2 (sameDemePairPoly K)
  have h2 := hν.2 (diffDemePairPoly K)
  have hiS := integrable_eval_island ν (sameDemePairPoly K)
  have hiD := integrable_eval_island ν (diffDemePairPoly K)
  have he1 : (fun x : islandSimplex K =>
      eval (x : Fin 2 × Fin K → ℝ) (islandGenerator γ θ K (sameDemePairPoly K))) =
      fun x => (1 + θ / K) - (1 + θ + γ) * eval x.1 (sameDemePairPoly K) +
        γ * eval x.1 (diffDemePairPoly K) :=
    funext fun x => eval_islandGenerator_sameDemePairPoly γ θ x.2
  have he2 : (fun x : islandSimplex K =>
      eval (x : Fin 2 × Fin K → ℝ) (islandGenerator γ θ K (diffDemePairPoly K))) =
      fun x => θ / K + γ * eval x.1 (sameDemePairPoly K) -
        (θ + γ) * eval x.1 (diffDemePairPoly K) :=
    funext fun x => eval_islandGenerator_diffDemePairPoly γ θ x.2
  have hi1a : Integrable (fun x : islandSimplex K =>
      (1 + θ / K) - (1 + θ + γ) * eval x.1 (sameDemePairPoly K)) ν :=
    (integrable_const _).sub (hiS.const_mul _)
  have hi2a : Integrable (fun x : islandSimplex K =>
      θ / K + γ * eval x.1 (sameDemePairPoly K)) ν :=
    (integrable_const _).add (hiS.const_mul _)
  rw [he1, integral_add hi1a (hiD.const_mul _), integral_sub (integrable_const _) (hiS.const_mul _),
    integral_const, integral_const_mul, integral_const_mul] at h1
  rw [he2, integral_sub hi2a (hiD.const_mul _), integral_add (integrable_const _) (hiS.const_mul _),
    integral_const, integral_const_mul, integral_const_mul] at h2
  simp only [probReal_univ, one_smul] at h1 h2
  change (1 + θ / K) - (1 + θ + γ) * islandSamePair ν + γ * islandDiffPair ν = 0 at h1
  change θ / K + γ * islandSamePair ν - (θ + γ) * islandDiffPair ν = 0 at h2
  have hDpos : islandPairDenom γ θ ≠ 0 := (islandPairDenom_pos hγ hθ).ne'
  constructor
  · rw [eq_div_iff hDpos]
    unfold islandPairDenom
    linear_combination -((θ + γ) * h1 + γ * h2)
  · rw [eq_div_iff hDpos]
    unfold islandPairDenom
    linear_combination -(γ * h1 + (1 + θ + γ) * h2)

/-- Exact finite-`K` stationary same-deme triple homozygosity at the canonical witness
`γ = 1, θ = 1`. -/
theorem islandSameTriple_unit_eq {K : ℕ} (hK : 0 < K)
    {ν : Measure (islandSimplex K)} (hν : IsIslandStationaryLaw 1 1 K ν) :
    islandSameTriple ν =
      ((12 + 7 / (K : ℝ)) * ((2 + 3 / (K : ℝ)) / 5) +
        (2 + 2 / (K : ℝ)) * ((1 + 4 / (K : ℝ)) / 5)) / 23 := by
  let _ : IsProbabilityMeasure ν := hν.1
  obtain ⟨hS, hD⟩ := islandPair_stationary_eq hK one_pos one_pos hν
  have hS' : islandSamePair ν = (2 + 3 / (K : ℝ)) / 5 := by
    rw [hS]; unfold islandPairDenom; ring
  have hD' : islandDiffPair ν = (1 + 4 / (K : ℝ)) / 5 := by
    rw [hD]; unfold islandPairDenom; ring
  have h3 := hν.2 (sameDemeTriplePoly K)
  have h4 := hν.2 (mixedTriplePoly K)
  have hiS2 := integrable_eval_island ν (sameDemePairPoly K)
  have hiD2 := integrable_eval_island ν (diffDemePairPoly K)
  have hiS3 := integrable_eval_island ν (sameDemeTriplePoly K)
  have hiM := integrable_eval_island ν (mixedTriplePoly K)
  have he3 : (fun x : islandSimplex K =>
      eval (x : Fin 2 × Fin K → ℝ) (islandGenerator 1 1 K (sameDemeTriplePoly K))) =
      fun x => (3 + 3 * 1 / (2 * K)) * eval x.1 (sameDemePairPoly K) +
        (3 * 1 / 2) * eval x.1 (mixedTriplePoly K) -
        (3 + 3 * 1 / 2 + 3 * 1 / 2) * eval x.1 (sameDemeTriplePoly K) :=
    funext fun x => eval_islandGenerator_sameDemeTriplePoly 1 1 x.1
  have he4 : (fun x : islandSimplex K =>
      eval (x : Fin 2 × Fin K → ℝ) (islandGenerator 1 1 K (mixedTriplePoly K))) =
      fun x => (1 + 1 / K) * eval x.1 (diffDemePairPoly K) +
        (1 / (2 * K)) * eval x.1 (sameDemePairPoly K) +
        (1 / 2) * eval x.1 (sameDemeTriplePoly K) -
        (1 + 3 * 1 / 2 + 1 / 2) * eval x.1 (mixedTriplePoly K) :=
    funext fun x => eval_islandGenerator_mixedTriplePoly 1 1 x.1
  have hi3a : Integrable (fun x : islandSimplex K =>
      (3 + 3 * 1 / (2 * K)) * eval x.1 (sameDemePairPoly K) +
        (3 * 1 / 2) * eval x.1 (mixedTriplePoly K)) ν :=
    (hiS2.const_mul _).add (hiM.const_mul _)
  have hi4a : Integrable (fun x : islandSimplex K =>
      (1 + 1 / K) * eval x.1 (diffDemePairPoly K) +
        (1 / (2 * K)) * eval x.1 (sameDemePairPoly K)) ν :=
    (hiD2.const_mul _).add (hiS2.const_mul _)
  have hi4b : Integrable (fun x : islandSimplex K =>
      (1 + 1 / K) * eval x.1 (diffDemePairPoly K) +
        (1 / (2 * K)) * eval x.1 (sameDemePairPoly K) +
        (1 / 2) * eval x.1 (sameDemeTriplePoly K)) ν :=
    hi4a.add (hiS3.const_mul _)
  rw [he3, integral_sub hi3a (hiS3.const_mul _),
    integral_add (hiS2.const_mul _) (hiM.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at h3
  rw [he4, integral_sub hi4b (hiM.const_mul _), integral_add hi4a (hiS3.const_mul _),
    integral_add (hiD2.const_mul _) (hiS2.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at h4
  change (3 + 3 * 1 / (2 * K)) * islandSamePair ν + (3 * 1 / 2) * islandMixedTriple ν -
      (3 + 3 * 1 / 2 + 3 * 1 / 2) * islandSameTriple ν = 0 at h3
  change (1 + 1 / K) * islandDiffPair ν + (1 / (2 * K)) * islandSamePair ν +
      (1 / 2) * islandSameTriple ν - (1 + 3 * 1 / 2 + 1 / 2) * islandMixedTriple ν = 0 at h4
  rw [hS'] at h3
  rw [hS', hD'] at h4
  linear_combination -(4 * h3 + 2 * h4) / 23

/-- **Main refutation theorem (Ewens sampling formula for the structured Wright–Fisher diffusion)**:
At `γ = 1, θ = 1`, there exists a family of stationary probability laws `ν_K` of the two-deme
`K`-allele island Wright–Fisher diffusion whose infinite-alleles (`K → ∞`) limits are:
- same-deme pair agreement `2/5` (matching `IslandPairAllelicIdentity.identity_same_deme_example`),
- split-deme pair agreement `1/5` (matching `IslandPairAllelicIdentity.identity_split_example`),
- same-deme triple agreement `26/115`.
Consequently:
1. No single Ewens parameter fits both same-deme and split-deme pairs (`2/5 ≠ 1/5`, and both
   differ from ESF `1/(1 + 1) = 1/2`).
2. Even restricted to a single deme, no Ewens parameter `θ' ≥ 0` fits both pair (`2/5`) and
   triple (`26/115`) agreement (ESF-relation defect `-2/805 ≠ 0`). -/
theorem wfDiffusion_island_ewens_refutation :
    ∃ ν : ∀ K : ℕ, 0 < K → Measure (islandSimplex K),
      (∀ (K : ℕ) (hK : 0 < K), IsIslandStationaryLaw 1 1 K (ν K hK)) ∧
      Tendsto (fun K : ℕ => if hK : 0 < K then islandSamePair (ν K hK) else 0)
        atTop (𝓝 (2 / 5 : ℝ)) ∧
      Tendsto (fun K : ℕ => if hK : 0 < K then islandDiffPair (ν K hK) else 0)
        atTop (𝓝 (1 / 5 : ℝ)) ∧
      Tendsto (fun K : ℕ => if hK : 0 < K then islandSameTriple (ν K hK) else 0)
        atTop (𝓝 (26 / 115 : ℝ)) ∧
      (2 / 5 : ℝ) = identityProbability (1 / 2) 1 (by norm_num) (by norm_num) (1 / 2) 0 0 ∧
      (1 / 5 : ℝ) = identityProbability (1 / 2) 1 (by norm_num) (by norm_num) (1 / 2) 0 1 ∧
      (¬ ∃ θ' : ℝ, (2 / 5 : ℝ) = 1 / (1 + θ') ∧ (1 / 5 : ℝ) = 1 / (1 + θ')) ∧
      (¬ ∃ θ' : ℝ, 0 ≤ θ' ∧
        (2 / 5 : ℝ) = 1 / (1 + θ') ∧
        (26 / 115 : ℝ) = 1 / (1 + θ') * (2 / (2 + θ'))) := by
  choose ν hν using fun K hK => exists_isIslandStationaryLaw hK zero_le_one zero_le_one
  have hinv : Tendsto (fun K : ℕ => (1 : ℝ) / (K : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hS : Tendsto (fun K : ℕ => if hK : 0 < K then islandSamePair (ν K hK) else 0)
      atTop (𝓝 (2 / 5 : ℝ)) := by
    have hlim : Tendsto (fun K : ℕ => (2 + 3 * ((1 : ℝ) / (K : ℝ))) / 5)
        atTop (𝓝 (2 / 5 : ℝ)) := by
      have h0 :=
        ((tendsto_const_nhds (x := (2 : ℝ))).add
          ((tendsto_const_nhds (x := (3 : ℝ))).mul hinv)).div_const (5 : ℝ)
      convert h0 using 2
      norm_num
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hKpos : 0 < K := hK
    rw [dite_eq_left hKpos, (islandPair_stationary_eq hKpos one_pos one_pos (hν K hKpos)).1]
    unfold islandPairDenom
    ring
  have hD : Tendsto (fun K : ℕ => if hK : 0 < K then islandDiffPair (ν K hK) else 0)
      atTop (𝓝 (1 / 5 : ℝ)) := by
    have hlim : Tendsto (fun K : ℕ => (1 + 4 * ((1 : ℝ) / (K : ℝ))) / 5)
        atTop (𝓝 (1 / 5 : ℝ)) := by
      have h0 :=
        ((tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (4 : ℝ))).mul hinv)).div_const (5 : ℝ)
      convert h0 using 2
      norm_num
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hKpos : 0 < K := hK
    rw [dite_eq_left hKpos, (islandPair_stationary_eq hKpos one_pos one_pos (hν K hKpos)).2]
    unfold islandPairDenom
    ring
  have hT : Tendsto (fun K : ℕ => if hK : 0 < K then islandSameTriple (ν K hK) else 0)
      atTop (𝓝 (26 / 115 : ℝ)) := by
    have hlim : Tendsto (fun K : ℕ =>
        ((12 + 7 * ((1 : ℝ) / (K : ℝ))) * ((2 + 3 * ((1 : ℝ) / (K : ℝ))) / 5) +
          (2 + 2 * ((1 : ℝ) / (K : ℝ))) * ((1 + 4 * ((1 : ℝ) / (K : ℝ))) / 5)) / 23)
        atTop (𝓝 (26 / 115 : ℝ)) := by
      have h0 :=
        ((((tendsto_const_nhds (x := (12 : ℝ))).add
              (tendsto_const_nhds (x := (7 : ℝ)).mul hinv)).mul
            (((tendsto_const_nhds (x := (2 : ℝ))).add
              (tendsto_const_nhds (x := (3 : ℝ)).mul hinv)).div_const (5 : ℝ))).add
          (((tendsto_const_nhds (x := (2 : ℝ))).add
              (tendsto_const_nhds (x := (2 : ℝ)).mul hinv)).mul
            (((tendsto_const_nhds (x := (1 : ℝ))).add
              (tendsto_const_nhds (x := (4 : ℝ)).mul hinv)).div_const (5 : ℝ)))).div_const
          (23 : ℝ)
      convert h0 using 2
      norm_num
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hKpos : 0 < K := hK
    rw [dite_eq_left hKpos, islandSameTriple_unit_eq hKpos (hν K hKpos)]
    ring
  refine ⟨ν, hν, hS, hD, hT, identity_same_deme_example.symm, identity_split_example.symm, ?_, ?_⟩
  · rintro ⟨θ', hs, hd⟩
    linarith
  · rintro ⟨θ', hθ', h2, h3⟩
    rw [ewens_three_from_pair θ' hθ', ← h2] at h3
    norm_num at h3

end StationaryMoments

end Rhone.Diffusion
