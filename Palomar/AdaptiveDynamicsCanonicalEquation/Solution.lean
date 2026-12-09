module

public import Rhone.Diffusion.AdaptiveDynamicsCanonicalLimit

set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.Palomar.AdaptiveDynamicsCanonicalEquation

open Rhone.Diffusion Rhone.Diffusion.AdaptiveDynamics
open Rhone.MarkovChain MeasureTheory Polynomial Filter Topology Set Rhone.Probability Finset
open scoped NNReal BoundedContinuousFunction

/-- Nearest-neighbor transition probabilities on `Fin (m + 2)` with right/left jump probabilities
`pR, pL` (vanishing at the respective reflecting boundaries). -/
def nnTransition {m : ℕ} (pR pL : Fin (m + 2) → ℝ) (i j : Fin (m + 2)) : ℝ :=
  (if j = i then 1 - pR i - pL i else 0) +
  (if j.val = i.val + 1 then pR i else 0) +
  (if j.val + 1 = i.val then pL i else 0)

private theorem nnRow_eq_nnTransition {m : ℕ} (pR pL : Fin (m + 2) → ℝ)
    (hR0 : pR (Fin.last (m + 1)) = 0) (hL0 : pL 0 = 0) (i j : Fin (m + 2)) :
    nnRow pR pL i j = nnTransition pR pL i j := by
  unfold nnRow nnTransition
  have hR : (if j = stepUp i then pR i else 0) = (if j.val = i.val + 1 then pR i else 0) := by
    by_cases hi : i.val < m + 1
    · unfold stepUp
      rw [dite_eq_left hi]
      exact if_congr Fin.ext_iff rfl rfl
    · have hl : i = Fin.last (m + 1) := Fin.ext (by simp; omega)
      rw [hl, hR0]
      simp only [ite_self]
  have hL : (if j = stepDown i then pL i else 0) = (if j.val + 1 = i.val then pL i else 0) := by
    by_cases hi : 0 < i.val
    · unfold stepDown
      rw [dite_eq_left hi]
      exact if_congr
        (Fin.ext_iff.trans (show j.val = i.val - 1 ↔ j.val + 1 = i.val by omega)) rfl rfl
    · have hl : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      rw [hl, hL0]
      simp only [ite_self]
  rw [hR, hL]

/-- Whole-path weak convergence of any nearest-neighbor trait chain on `grid m` whose rescaled
drift converges uniformly to a Lipschitz continuous field `b₀`.
Source: ethier_kurtz1986, ch. 4; dieckmann_law1996, sec. 4.2. -/
theorem nnChain_pathLaw_tendsto_ode
    (pR pL : ∀ m, Fin (m + 2) → ℝ)
    (hpR : ∀ m i, 0 ≤ pR m i) (hpL : ∀ m i, 0 ≤ pL m i) (hsum : ∀ m i, pR m i + pL m i ≤ 1)
    (hR0 : ∀ m, pR m (Fin.last (m + 1)) = 0) (hL0 : ∀ m, pL m 0 = 0)
    (L₀ : ℝ) (hL₀ : 0 < L₀) {b₀ : ℝ → ℝ} (hb₀ : Continuous b₀)
    {K : ℝ≥0} (hLip : LipschitzOnWith K b₀ (Icc (0 : ℝ) 1))
    (err : ℕ → ℝ) (herr : Tendsto err atTop (𝓝 0))
    (hdrift : ∀ᶠ m in atTop, ∀ i : Fin (m + 2),
      |L₀ * (pR m i - pL m i) - b₀ (grid m i)| ≤ err m)
    (i₀ : ∀ m, Fin (m + 2)) {s₀ : ℝ}
    (hi₀ : Tendsto (fun m => grid m (i₀ m)) atTop (𝓝 s₀)) :
    ∃ (C : ∀ m, FinChain (Fin (m + 2))) (γ : C(ℝ≥0, ℝ)),
      (∀ m i j, (C m).P i j = nnTransition (pR m) (pL m) i j) ∧
      (∀ t : ℝ≥0, γ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t : ℝ≥0, γ t = s₀ + ∫ u in (0 : ℝ)..(t : ℝ), b₀ (γ u.toNNReal)) ∧
      (∀ η : C(ℝ≥0, ℝ),
        (∀ t : ℝ≥0, η t ∈ Icc (0 : ℝ) 1) →
        (∀ t : ℝ≥0, η t = s₀ + ∫ u in (0 : ℝ)..(t : ℝ), b₀ (η u.toNNReal)) → η = γ) ∧
      Tendsto (fun m => chainPathLaw (C m) (grid m) (L₀ * ((m + 1 : ℕ) : ℝ)) (i₀ m))
        atTop (𝓝 (⟨Measure.dirac γ, inferInstance⟩ : ProbabilityMeasure C(ℝ≥0, ℝ))) := by
  obtain ⟨γ, hmem, hode, huniq, hlim⟩ :=
    Rhone.Diffusion.AdaptiveDynamics.nnChain_pathLaw_tendsto_ode pR pL hpR hpL hsum hR0 hL0
      L₀ hL₀ hb₀ hLip err herr hdrift i₀ hi₀
  exact ⟨fun m => nnChain (pR m) (pL m) (hpR m) (hpL m) (hsum m), γ,
    fun m i j => nnRow_eq_nnTransition (pR m) (pL m) (hR0 m) (hL0 m) i j,
    hmem, hode, huniq, hlim⟩

/-- Whole-path weak convergence of the Section 3 ecological trait-substitution chain to the unique
deterministic solution of Dieckmann & Law's (1996) canonical equation of adaptive dynamics.
Source: dieckmann_law1996, secs. 3.1–3.2, eq. (3.6); sec. 4.2, eq. (4.12). -/
theorem ecoChain_pathLaw_tendsto_canonicalODE (D : CanonicalData)
    (i₀ : ∀ m, Fin (m + 2)) {s₀ : ℝ}
    (hi₀ : Tendsto (fun m => grid m (i₀ m)) atTop (𝓝 s₀)) :
    ∃ (C : ∀ m, FinChain (Fin (m + 2))) (γ : C(ℝ≥0, ℝ)),
      (∀ m i j, (C m).P i j = nnTransition (ecoRight D m) (ecoLeft D m) i j) ∧
      (∀ t : ℝ≥0, γ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t : ℝ≥0, γ t = s₀ + ∫ u in (0 : ℝ)..(t : ℝ), canonicalDrift D (γ u.toNNReal)) ∧
      (∀ η : C(ℝ≥0, ℝ),
        (∀ t : ℝ≥0, η t ∈ Icc (0 : ℝ) 1) →
        (∀ t : ℝ≥0, η t = s₀ + ∫ u in (0 : ℝ)..(t : ℝ), canonicalDrift D (η u.toNNReal)) →
        η = γ) ∧
      Tendsto (fun m => chainPathLaw (C m) (grid m)
          (ecoRateScale D * ((m + 1 : ℕ) : ℝ)) (i₀ m))
        atTop (𝓝 (⟨Measure.dirac γ, inferInstance⟩ : ProbabilityMeasure C(ℝ≥0, ℝ))) := by
  obtain ⟨γ, hmem, hode, huniq, hlim⟩ :=
    Rhone.Diffusion.AdaptiveDynamics.ecoChain_pathLaw_tendsto_canonicalODE D i₀ hi₀
  exact ⟨fun m => ecoChain D m, γ,
    fun m i j => nnRow_eq_nnTransition (ecoRight D m) (ecoLeft D m)
      (by unfold ecoRight; simp) (by unfold ecoLeft; simp) i j,
    hmem, hode, huniq, hlim⟩

/-- Whole-path weak convergence of the Moran trait-substitution chain (with population size `N m`
growing faster than the inverse step size, `(m + 1) / N m → 0`) to the unique deterministic
solution of Dieckmann & Law's (1996) canonical equation.
Source: dieckmann_law1996, sec. 4.2, eq. (4.12); moran1958. -/
theorem moranTraitChain_pathLaw_tendsto_canonicalODE (D : CanonicalData)
    (N : ℕ → ℕ) (hN : ∀ m, 1 ≤ N m)
    (hscale : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) / (N m : ℝ)) atTop (𝓝 0))
    (i₀ : ∀ m, Fin (m + 2)) {s₀ : ℝ}
    (hi₀ : Tendsto (fun m => grid m (i₀ m)) atTop (𝓝 s₀)) :
    ∃ (C : ∀ m, FinChain (Fin (m + 2))) (γ : C(ℝ≥0, ℝ)),
      (∀ m i j, (C m).P i j = nnTransition (moranRight D N m) (moranLeft D N m) i j) ∧
      (∀ t : ℝ≥0, γ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t : ℝ≥0, γ t = s₀ + ∫ u in (0 : ℝ)..(t : ℝ), canonicalDrift D (γ u.toNNReal)) ∧
      (∀ η : C(ℝ≥0, ℝ),
        (∀ t : ℝ≥0, η t ∈ Icc (0 : ℝ) 1) →
        (∀ t : ℝ≥0, η t = s₀ + ∫ u in (0 : ℝ)..(t : ℝ), canonicalDrift D (η u.toNNReal)) →
        η = γ) ∧
      Tendsto (fun m => chainPathLaw (C m) (grid m)
          (moranRateScale D * ((m + 1 : ℕ) : ℝ)) (i₀ m))
        atTop (𝓝 (⟨Measure.dirac γ, inferInstance⟩ : ProbabilityMeasure C(ℝ≥0, ℝ))) := by
  obtain ⟨γ, hmem, hode, huniq, hlim⟩ :=
    Rhone.Diffusion.AdaptiveDynamics.moranTraitChain_pathLaw_tendsto_canonicalODE D N hN hscale
      i₀ hi₀
  exact ⟨fun m => moranTraitChain D N hN m, γ,
    fun m i j => nnRow_eq_nnTransition (moranRight D N m) (moranLeft D N m)
      (by unfold moranRight; simp) (by unfold moranLeft; simp) i j,
    hmem, hode, huniq, hlim⟩

/-- Ecological canonical-equation path limit written explicitly in terms of `(μ(s), σ²(s), n̄(s))`:
`s'(t) = (1/2) μ(s) σ²(s) n̄(s) ∂₁f(s, s)`.
Source: dieckmann_law1996, secs. 3.1–3.2, 4.2, eq. (4.12). -/
theorem ecoChain_mutation_profile_canonicalODE (μ σ2 nbar : ℝ → ℝ)
    (fit : ℝ → ℝ → ℝ) (grad : ℝ → ℝ) (C : ℝ) (K : ℝ≥0)
    (hC : 0 ≤ C)
    (hμ : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ μ s) (hμc : Continuous μ)
    (hσ : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ σ2 s) (hσc : Continuous σ2)
    (hn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ nbar s) (hnc : Continuous nbar)
    (hgc : Continuous grad)
    (hLip : LipschitzOnWith K
      (fun s => (1 / 2 : ℝ) * (μ s * σ2 s * nbar s) * grad s) (Icc (0 : ℝ) 1))
    (htaylor : ∀ s ∈ Icc (0 : ℝ) 1, ∀ d : ℝ, |fit (s + d) s - grad s * d| ≤ C * d ^ 2)
    (hleft : 0 ≤ grad 0) (hright : grad 1 ≤ 0)
    (i₀ : ∀ m, Fin (m + 2)) {s₀ : ℝ}
    (hi₀ : Tendsto (fun m => grid m (i₀ m)) atTop (𝓝 s₀)) :
    let D := canonicalDataOfMutationProfile μ σ2 nbar fit grad C K hC hμ hμc hσ hσc hn hnc
      hgc hLip htaylor hleft hright
    ∃ (M : ∀ m, FinChain (Fin (m + 2))) (γ : C(ℝ≥0, ℝ)),
      (∀ m i j, (M m).P i j = nnTransition (ecoRight D m) (ecoLeft D m) i j) ∧
      (∀ t : ℝ≥0, γ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t : ℝ≥0, γ t = s₀ + ∫ u in (0 : ℝ)..(t : ℝ),
        (1 / 2 : ℝ) * (μ (γ u.toNNReal) * σ2 (γ u.toNNReal) * nbar (γ u.toNNReal)) *
          grad (γ u.toNNReal)) ∧
      Tendsto (fun m => chainPathLaw (M m) (grid m)
          (ecoRateScale D * ((m + 1 : ℕ) : ℝ)) (i₀ m))
        atTop (𝓝 (⟨Measure.dirac γ, inferInstance⟩ : ProbabilityMeasure C(ℝ≥0, ℝ))) := by
  intro D
  obtain ⟨γ, hmem, hode, hlim⟩ :=
    Rhone.Diffusion.AdaptiveDynamics.ecoChain_mutation_profile_canonicalODE μ σ2 nbar fit grad C K
      hC hμ hμc hσ hσc hn hnc hgc hLip htaylor hleft hright i₀ hi₀
  exact ⟨fun m => ecoChain D m, γ,
    fun m i j => nnRow_eq_nnTransition (ecoRight D m) (ecoLeft D m)
      (by unfold ecoRight; simp) (by unfold ecoLeft; simp) i j,
    hmem, hode, hlim⟩

/-- Moran canonical-equation path limit written explicitly in terms of `(μ(s), σ²(s), n̄(s))` with
`(m + 1) / N_m → 0`: `s'(t) = (1/2) μ(s) σ²(s) n̄(s) ∂₁f(s, s)`.
Source: dieckmann_law1996, sec. 4.2, eq. (4.12); moran1958. -/
theorem moranTraitChain_mutation_profile_canonicalODE (μ σ2 nbar : ℝ → ℝ)
    (fit : ℝ → ℝ → ℝ) (grad : ℝ → ℝ) (C : ℝ) (K : ℝ≥0)
    (hC : 0 ≤ C)
    (hμ : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ μ s) (hμc : Continuous μ)
    (hσ : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ σ2 s) (hσc : Continuous σ2)
    (hn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ nbar s) (hnc : Continuous nbar)
    (hgc : Continuous grad)
    (hLip : LipschitzOnWith K
      (fun s => (1 / 2 : ℝ) * (μ s * σ2 s * nbar s) * grad s) (Icc (0 : ℝ) 1))
    (htaylor : ∀ s ∈ Icc (0 : ℝ) 1, ∀ d : ℝ, |fit (s + d) s - grad s * d| ≤ C * d ^ 2)
    (hleft : 0 ≤ grad 0) (hright : grad 1 ≤ 0)
    (N : ℕ → ℕ) (hN : ∀ m, 1 ≤ N m)
    (hscale : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) / (N m : ℝ)) atTop (𝓝 0))
    (i₀ : ∀ m, Fin (m + 2)) {s₀ : ℝ}
    (hi₀ : Tendsto (fun m => grid m (i₀ m)) atTop (𝓝 s₀)) :
    let D := canonicalDataOfMutationProfile μ σ2 nbar fit grad C K hC hμ hμc hσ hσc hn hnc
      hgc hLip htaylor hleft hright
    ∃ (M : ∀ m, FinChain (Fin (m + 2))) (γ : C(ℝ≥0, ℝ)),
      (∀ m i j, (M m).P i j = nnTransition (moranRight D N m) (moranLeft D N m) i j) ∧
      (∀ t : ℝ≥0, γ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t : ℝ≥0, γ t = s₀ + ∫ u in (0 : ℝ)..(t : ℝ),
        (1 / 2 : ℝ) * (μ (γ u.toNNReal) * σ2 (γ u.toNNReal) * nbar (γ u.toNNReal)) *
          grad (γ u.toNNReal)) ∧
      Tendsto (fun m => chainPathLaw (M m) (grid m)
          (moranRateScale D * ((m + 1 : ℕ) : ℝ)) (i₀ m))
        atTop (𝓝 (⟨Measure.dirac γ, inferInstance⟩ : ProbabilityMeasure C(ℝ≥0, ℝ))) := by
  intro D
  obtain ⟨γ, hmem, hode, hlim⟩ :=
    Rhone.Diffusion.AdaptiveDynamics.moranTraitChain_mutation_profile_canonicalODE μ σ2 nbar fit
      grad C K hC hμ hμc hσ hσc hn hnc hgc hLip htaylor hleft hright N hN hscale i₀ hi₀
  exact ⟨fun m => moranTraitChain D N hN m, γ,
    fun m i j => nnRow_eq_nnTransition (moranRight D N m) (moranLeft D N m)
      (by unfold moranRight; simp) (by unfold moranLeft; simp) i j,
    hmem, hode, hlim⟩

end Rhone.Palomar.AdaptiveDynamicsCanonicalEquation
