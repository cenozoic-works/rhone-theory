/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.SimplexRepresentation

/-! # Monotonicity of source central limit measure masses -/

@[expose] public section

namespace Rhone.Coalescent.MohleSagitov

open Finset Filter Topology MeasureTheory

/-- Source: mohle_sagitov1999_preprint, eq. (16), (18), pp. 4--5. -/
noncomputable def pairProfile (r : ℕ) : ℕ →₀ ℕ :=
  ∑ i ∈ range r, Finsupp.single i 2

/-- Source: mohle_sagitov1999_preprint, eq. (16), (18), pp. 4--5. -/
theorem pairProfile_apply (r i : ℕ) : pairProfile r i = if i < r then 2 else 0 := by
  classical
  simp [pairProfile, Finsupp.single_apply, Finset.sum_ite_eq', mem_range]

/-- Source: mohle_sagitov1999_preprint, eq. (16), (18), pp. 4--5. -/
theorem pairProfile_support (r : ℕ) : (pairProfile r).support = range r := by
  ext i
  simp [Finsupp.mem_support_iff, pairProfile_apply]

/-- Source: mohle_sagitov1999_preprint, eq. (16), (18), pp. 4--5. -/
theorem pairProfile_sum (r : ℕ) : (pairProfile r).sum (fun _ v => v) = r * 2 := by
  classical
  simp only [Finsupp.sum, pairProfile_support]
  calc
    (∑ i ∈ range r, pairProfile r i) = ∑ _i ∈ range r, 2 := by
      apply sum_congr rfl
      intro i hi
      simp [pairProfile_apply, mem_range.mp hi]
    _ = r * 2 := by simp

/-- Source: mohle_sagitov1999_preprint, eq. (16), (18), pp. 4--5. -/
theorem pairProfile_succ (r : ℕ) :
    pairProfile (r + 1) = pairProfile r + Finsupp.single r 2 := by
  classical
  simp [pairProfile, sum_range_succ]

end Rhone.Coalescent.MohleSagitov

namespace Rhone.MarkovChain.CanningsModel

open Finset Filter Topology Rhone.Coalescent.MohleSagitov

/-- Source: mohle_sagitov1999_preprint, eq. (4), (18), pp. 2, 5. -/
theorem profileSamplingWeight_nonneg {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (k : ℕ →₀ ℕ) : 0 ≤ M.profileSamplingWeight k := by
  unfold profileSamplingWeight shapeSamplingWeight labelledSamplingWeight
  exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg
    (M.labelledFactorialMoment_nonneg _) (Nat.cast_nonneg _))

/-- Source: mohle_sagitov1999_preprint, eq. (4), (18), pp. 2, 5. -/
theorem eventually_profileSamplingWeight_add_single_le
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, CanningsModel N (Ω N)) (k : ℕ →₀ ℕ) (a : ℕ) (ha : k a = 0) :
    ∀ᶠ N in atTop,
      (M N).profileSamplingWeight (k + Finsupp.single a 1) ≤
        (M N).profileSamplingWeight k := by
  filter_upwards [eventually_profileSamplingWeight_recursion M k a ha] with N hN
  rw [hN]
  exact le_add_of_nonneg_left (sum_nonneg fun i _ =>
    (M N).profileSamplingWeight_nonneg _)

/-- Source: mohle_sagitov1999_preprint, eq. (4), (18), pp. 2, 5. -/
theorem eventually_profileSamplingWeight_add_pair_le
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, CanningsModel N (Ω N)) (k : ℕ →₀ ℕ) (a : ℕ) (ha : k a = 0) :
    ∀ᶠ N in atTop,
      (M N).profileSamplingWeight (k + Finsupp.single a 2) ≤
        (M N).profileSamplingWeight k := by
  classical
  let q := k + Finsupp.single a 1
  let b := q.support.sup id + 1
  have hb : q b = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro h
    have := le_sup (f := id) h
    dsimp [b] at this
    omega
  have ha' : a ∈ q.support := by simp [q, Finsupp.mem_support_iff, ha]
  have he : q + Finsupp.single a 1 = k + Finsupp.single a 2 := by
    dsimp [q]
    rw [add_assoc, ← Finsupp.single_add]
  filter_upwards [eventually_profileSamplingWeight_add_single_le M k a ha,
    eventually_profileSamplingWeight_recursion M q b hb] with N hle hrec
  have hterm : (M N).profileSamplingWeight (q + Finsupp.single a 1) ≤
      ∑ i ∈ q.support, (M N).profileSamplingWeight (q + Finsupp.single i 1) :=
    single_le_sum (f := fun i => (M N).profileSamplingWeight (q + Finsupp.single i 1))
      (fun i _ => (M N).profileSamplingWeight_nonneg _) ha'
  have hlast := (M N).profileSamplingWeight_nonneg (q + Finsupp.single b 1)
  rw [he] at hterm
  change (M N).profileSamplingWeight q ≤ (M N).profileSamplingWeight k at hle
  linarith

/-- Source: mohle_sagitov1999_preprint, eq. (4), (18), pp. 2, 5. -/
theorem eventually_pairProfileSamplingWeight_antitone
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, CanningsModel N (Ω N)) (r : ℕ) :
    ∀ᶠ N in atTop,
      (M N).profileSamplingWeight (pairProfile (r + 1)) ≤
        (M N).profileSamplingWeight (pairProfile r) := by
  simpa only [pairProfile_succ] using
    eventually_profileSamplingWeight_add_pair_le M (pairProfile r) r
      (by simp [pairProfile_apply])

end Rhone.MarkovChain.CanningsModel

namespace Rhone.Coalescent.MohleSagitov

open Finset Filter Topology MeasureTheory

/-- Source: mohle_sagitov1999_preprint, eq. (16), (18), pp. 4--5. -/
theorem profileSizes_pairProfile (r : ℕ) :
    profileSizes (pairProfile r) = fun _ => 2 := by
  funext i
  have hi := ((pairProfile r).support.equivFin.symm i).property
  have hi' : ((pairProfile r).support.equivFin.symm i).val ∈ range r := by
    simpa only [pairProfile_support] using hi
  exact (pairProfile_apply r _).trans (ite_eq_left (mem_range.mp hi'))

/-- Source: mohle_sagitov1999_preprint, eq. (16), (19), pp. 4--5. -/
theorem tendsto_pairProfileSamplingWeight_of_mass
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, Rhone.MarkovChain.CanningsModel N (Ω N)) (r : ℕ) (c : ℕ → ℝ)
    (ν : FiniteMeasure (FiniteCoalescentSimplex r))
    (hν : Tendsto (fun N => (M N).canonicalFactorialMoment (fun _ : Fin r => 2) /
      (c N * (N : ℝ) ^ r)) atTop (𝓝 (ν.mass : ℝ))) :
    Tendsto (fun N => (M N).profileSamplingWeight (pairProfile r) / c N)
      atTop (𝓝 (ν.mass : ℝ)) := by
  apply Rhone.MarkovChain.CanningsModel.tendsto_profileSamplingWeight_div_of_normalizedMoment
    M (pairProfile r) c (ν.mass : ℝ)
  apply hν.congr'
  filter_upwards [eventually_profile_fits (pairProfile r)] with N hfit
  rw [(M N).profileFactorialMoment_eq_canonical (pairProfile r) hfit,
    profileSizes_pairProfile, pairProfile_sum, pairProfile_support, card_range]
  have hexp : r * 2 - r = r := by omega
  rw [hexp]

/-- Source: mohle_sagitov1999_preprint, eq. (10), (18), (19), pp. 3--5. -/
theorem mass_succ_le_of_centralRepresentations
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, Rhone.MarkovChain.CanningsModel N (Ω N)) (r : ℕ) (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N)
    (ν : FiniteMeasure (FiniteCoalescentSimplex r))
    (ξ : FiniteMeasure (FiniteCoalescentSimplex (r + 1)))
    (hν : Tendsto (fun N => (M N).canonicalFactorialMoment (fun _ : Fin r => 2) /
      (c N * (N : ℝ) ^ r)) atTop (𝓝 (ν.mass : ℝ)))
    (hξ : Tendsto (fun N => (M N).canonicalFactorialMoment (fun _ : Fin (r + 1) => 2) /
      (c N * (N : ℝ) ^ (r + 1))) atTop (𝓝 (ξ.mass : ℝ))) :
    ξ.mass ≤ ν.mass := by
  have hle : (ξ.mass : ℝ) ≤ (ν.mass : ℝ) := by
    apply le_of_tendsto_of_tendsto (tendsto_pairProfileSamplingWeight_of_mass M (r + 1) c ξ hξ)
      (tendsto_pairProfileSamplingWeight_of_mass M r c ν hν)
    filter_upwards [hc,
      Rhone.MarkovChain.CanningsModel.eventually_pairProfileSamplingWeight_antitone M r]
      with N hcN hN
    exact div_le_div_of_nonneg_right hN hcN.le
  exact_mod_cast hle

end Rhone.Coalescent.MohleSagitov

namespace Rhone.Coalescent.MohleSagitov

open Finset Filter Topology MeasureTheory

/-- Source: mohle_sagitov1999_preprint, eq. (19), p. 5. -/
def CentralMomentRepresentation
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, Rhone.MarkovChain.CanningsModel N (Ω N)) (r : ℕ) (c : ℕ → ℝ)
    (ν : FiniteMeasure (FiniteCoalescentSimplex r)) : Prop :=
  SymmetricSimplexMeasure (ν : Measure (FiniteCoalescentSimplex r)) ∧
    ∀ k : Fin r → ℕ, (∀ i, 2 ≤ k i) →
      Tendsto (fun N => (M N).canonicalFactorialMoment k /
        (c N * (N : ℝ) ^ ((∑ i, k i) - r))) atTop
        (𝓝 (∫ x, simplexMonomial (fun i => k i - 2) x
          ∂(ν : Measure (FiniteCoalescentSimplex r))))

/-- Source: mohle_sagitov1999_preprint, eq. (19), p. 5. -/
theorem CentralMomentRepresentation.mass_tendsto
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    {M : ∀ N, Rhone.MarkovChain.CanningsModel N (Ω N)} {r : ℕ} {c : ℕ → ℝ}
    {ν : FiniteMeasure (FiniteCoalescentSimplex r)} (hν : CentralMomentRepresentation M r c ν) :
    Tendsto (fun N => (M N).canonicalFactorialMoment (fun _ : Fin r => 2) /
      (c N * (N : ℝ) ^ r)) atTop (𝓝 (ν.mass : ℝ)) := by
  have h := hν.2 (fun _ => 2) (fun _ => le_refl 2)
  have hexp : (∑ _i : Fin r, 2) - r = r := by simp; omega
  rw [hexp] at h
  simpa [simplexMonomial, finiteSimplex_real_mass] using h

/-- Source: mohle_sagitov1999_preprint, eq. (10), (16), (18), (19), pp. 3--5. -/
theorem exists_unique_representing_family_mass_antitone
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, Rhone.MarkovChain.CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N)
    (hordered : ∀ (r : ℕ) (k : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ k i) → Antitone k →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment k /
        (c N * (N : ℝ) ^ ((∑ i, k i) - r))) atTop (𝓝 L)) :
    ∃ ν : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r),
      (∀ r, 0 < r → CentralMomentRepresentation M r c (ν r) ∧
        ∀ ξ, CentralMomentRepresentation M r c ξ → ξ = ν r) ∧
      ∀ r, 0 < r → (ν (r + 1)).mass ≤ (ν r).mass := by
  classical
  have he (r : ℕ) : ∃ ν : FiniteMeasure (FiniteCoalescentSimplex r),
      0 < r → CentralMomentRepresentation M r c ν ∧
        ∀ ξ, CentralMomentRepresentation M r c ξ → ξ = ν := by
    by_cases hr : 0 < r
    · obtain ⟨ν, hν, huniq⟩ := existsUnique_simplex_measure_of_orderedCentralMomentLimits
        M r c hc (fun k hk ha => hordered r k hr hk ha)
      exact ⟨ν, fun _ => ⟨hν, huniq⟩⟩
    · exact ⟨0, fun h => False.elim (hr h)⟩
  choose ν hν using he
  refine ⟨ν, hν, ?_⟩
  intro r hr
  exact mass_succ_le_of_centralRepresentations M r c hc (ν r) (ν (r + 1))
    (hν r hr).1.mass_tendsto (hν (r + 1) (by omega)).1.mass_tendsto

/-- Source: mohle_sagitov1999_preprint, eq. (10), (16), (18), (19), pp. 3--5. -/
theorem exists_source_representing_family_mass_antitone
    {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, Rhone.MarkovChain.CanningsModel N (Ω N))
    (hc : ∀ᶠ N in atTop, 0 < (M N).pairCoalProb)
    (hordered : ∀ (r : ℕ) (k : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ k i) → Antitone k →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment k /
        ((M N).pairCoalProb * (N : ℝ) ^ ((∑ i, k i) - r))) atTop (𝓝 L)) :
    ∃ ν : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r),
      (∀ r, 0 < r → CentralMomentRepresentation M r (fun N => (M N).pairCoalProb) (ν r) ∧
        ∀ ξ, CentralMomentRepresentation M r (fun N => (M N).pairCoalProb) ξ → ξ = ν r) ∧
      ∀ r, 0 < r → (ν (r + 1)).mass ≤ (ν r).mass := by
  exact exists_unique_representing_family_mass_antitone M (fun N => (M N).pairCoalProb)
    hc hordered

end Rhone.Coalescent.MohleSagitov
