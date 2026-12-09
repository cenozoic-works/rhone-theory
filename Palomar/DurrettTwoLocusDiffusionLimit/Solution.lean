module

public import Rhone.Coalescent.TwoLocus.DurrettTwoLocusLaw
public import Rhone.Coalescent.TwoLocus.DurrettTwoLocusWFLimit
public import Rhone.Coalescent.TwoLocus.WrightFisherDiploidTwoLocusLimit

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section

namespace Rhone.Palomar.DurrettTwoLocusDiffusionLimit

open Finset Filter MeasureTheory MvPolynomial Topology Set
open Rhone.MarkovChain Rhone.MarkovChain.WFAllocationLD Rhone.Coalescent Rhone.Diffusion
open Rhone.Diffusion.DurrettTwoLocusLaw
open scoped NNReal BoundedContinuousFunction

local notation "G" => Fin 2 × Fin 2

/-- Canonical index in `Fin 4` for two-locus biallelic gametes in `(AB, Ab, aB, ab)` order:
`(0, 0) ↦ 0`, `(0, 1) ↦ 1`, `(1, 0) ↦ 2`, `(1, 1) ↦ 3`. -/
def gameteIndex (g : G) : Fin 4 :=
  if g.1 = 0 then (if g.2 = 0 then 0 else 1) else (if g.2 = 0 then 2 else 3)

/-- Haplotype frequency vector in `Fin 2 × Fin 2 → ℝ` for an `M`-copy count state. -/
def wfGameteFreq (M : ℕ) (a : AlleleCounts M 4) (g : G) : ℝ :=
  ((a.val (gameteIndex g) : ℕ) : ℝ) / M

private theorem gameteIndex_eq_diploid (g : G) :
    gameteIndex g = Rhone.Diffusion.gameteEquiv g := by
  obtain ⟨a, b⟩ := g
  fin_cases a <;> fin_cases b <;> rfl

private theorem wfGameteFreq_eq_countGameteFreq (M : ℕ) (a : AlleleCounts M 4) :
    wfGameteFreq M a = Rhone.Diffusion.countGameteFreq M a := by
  funext g
  simp only [wfGameteFreq, Rhone.Diffusion.countGameteFreq, gameteIndex_eq_diploid]

/-- General Durrett four-gamete diffusion path-law convergence (existence, uniqueness, and
convergence of all bounded continuous path expectations) for `ldWFChain (M N) _ (r N) 0` on
`M N` gene copies accelerated by `M N` with `(M N : ℝ) * r N → R`.
Source: durrett2008, sec. 8.2, Theorem 8.6, pp. 322–323. -/
theorem ldWFChain_durrett_pathLaw_converges
    (M : ℕ → ℕ) (hM : ∀ N, 0 < M N) (hMdiv : Tendsto (fun N => (M N : ℝ)) atTop atTop)
    (r : ℕ → ℝ) (hr0 : ∀ N, 0 ≤ r N) (hr1 : ∀ N, r N ≤ 1)
    (hmu0 : (0 : ℝ) ≤ 0) (hmu1 : (0 : ℝ) ≤ 1 / 2) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : Tendsto (fun N => (M N : ℝ) * r N) atTop (𝓝 R))
    (a : ∀ N, AlleleCounts (M N) 4) (z₀ : gameteSimplex 2 2)
    (hz : Tendsto (fun N => wfGameteFreq (M N) (a N)) atTop (𝓝 (z₀ : G → ℝ))) :
    ∃! Q : Measure GametePath, IsDurrettFourGameteProcessLaw R z₀ Q ∧
      ∀ F : GametePath →ᵇ ℝ,
        Tendsto (fun N : ℕ =>
          ∫ ω, F (vecPath (M N : ℝ) fun m => wfGameteFreq (M N) (ω m))
            ∂((ldWFChain (M N) (hM N) (r N) 0 (hr0 N) (hr1 N) hmu0 hmu1).pathLaw (a N)))
          atTop (𝓝 (∫ w, F w ∂Q)) := by
  have hz' : Tendsto (fun N => Rhone.Diffusion.countGameteFreq (M N) (a N))
      atTop (𝓝 (z₀ : G → ℝ)) := by
    simpa only [wfGameteFreq_eq_countGameteFreq] using hz
  simp_rw [wfGameteFreq_eq_countGameteFreq]
  exact Rhone.Diffusion.ldWFChain_durrett_pathLaw_converges M hM hMdiv r hr0 hr1 hR0 hR a z₀ hz'

/-- Diploid two-locus Wright–Fisher recombination scaling limit (`N + 1` diploid individuals,
`M = 2 * (N + 1)` gene copies, time accelerated by `2 * (N + 1)`, `2 * (N + 1) * r N → R`):
rescaled haplotype-frequency paths converge weakly in `C(ℝ≥0, Fin 2 × Fin 2 → ℝ)` to the unique
four-haplotype diffusion with drift `-η_i R D` and covariance `z_i (δ_{ij} - z_j)`.
Source: durrett2008, sec. 8.2, Theorem 8.6, pp. 322–323. -/
theorem wf_diploid_recombination_durrett_path_limit
    (hM : ∀ N, 0 < 2 * (N + 1))
    (r : ℕ → ℝ) (hr0 : ∀ N, 0 ≤ r N) (hr1 : ∀ N, r N ≤ 1)
    (hmu0 : (0 : ℝ) ≤ 0) (hmu1 : (0 : ℝ) ≤ 1 / 2) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : Tendsto (fun N : ℕ => ((2 * (N + 1) : ℕ) : ℝ) * r N) atTop (𝓝 R))
    (a : ∀ N, AlleleCounts (2 * (N + 1)) 4) (z₀ : gameteSimplex 2 2)
    (hz : Tendsto (fun N => wfGameteFreq (2 * (N + 1)) (a N)) atTop (𝓝 (z₀ : G → ℝ))) :
    ∃! Q : Measure GametePath, IsDurrettFourGameteProcessLaw R z₀ Q ∧
      ∀ F : GametePath →ᵇ ℝ,
        Tendsto (fun N : ℕ =>
          ∫ ω, F (vecPath ((2 * (N + 1) : ℕ) : ℝ) fun m => wfGameteFreq (2 * (N + 1)) (ω m))
            ∂((ldWFChain (2 * (N + 1)) (hM N) (r N) 0 (hr0 N) (hr1 N) hmu0 hmu1).pathLaw (a N)))
          atTop (𝓝 (∫ w, F w ∂Q)) := by
  have hz' : Tendsto (fun N => Rhone.Diffusion.countGameteFreq (2 * (N + 1)) (a N))
      atTop (𝓝 (z₀ : G → ℝ)) := by
    simpa only [wfGameteFreq_eq_countGameteFreq] using hz
  simp_rw [wfGameteFreq_eq_countGameteFreq]
  exact Rhone.Diffusion.wf_diploid_recombination_durrett_path_limit r hr0 hr1 hR0 hR a z₀ hz'

end Rhone.Palomar.DurrettTwoLocusDiffusionLimit
