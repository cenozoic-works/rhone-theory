/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.MultinomialTwoLocusMoments

/-!
# Path-law scaling limit for the diploid two-locus Wright–Fisher recombination chain

Proves Durrett (2008, sec. 8.2, Theorem 8.6, pp. 322–323) for the random-union-of-gametes diploid
two-locus Wright–Fisher model (`M = 2N` gene copies, time accelerated by `2N`, `2N r_N → R`):
- Establishes existence and uniqueness of `IsDurrettFourGameteProcessLaw R z₀ P` for every
  `0 ≤ R` and `z₀ ∈ gameteSimplex 2 2` via time-doubling reduction to `IsTwoLocusProcessLaw`.
- Proves a general vector martingale-problem convergence theorem under fourth-moment jump control.
- Concludes weak convergence in `C(ℝ≥0, Fin 2 × Fin 2 → ℝ)` of the rescaled haplotype-frequency
  paths of `ldWFChain (2 * N) _ (r N) 0` to the unique four-haplotype recombination diffusion
  with drift `-η_i R D` and covariance `z_i (δ_{ij} - z_j)`, including strictly positive `R > 0`
  and the two-locus multilocus specialization.

Source: durrett2008, sec. 8.2, Theorem 8.6, pp. 322–323.
-/

@[expose] public section
noncomputable section

namespace Rhone.Diffusion

open Filter Finset MeasureTheory MvPolynomial Set Topology
open Rhone.MarkovChain Rhone.MarkovChain.WFAllocationLD Rhone.Coalescent
open scoped NNReal BoundedContinuousFunction

local notation "G2" => Fin 2 × Fin 2
local notation "GametePath" => C(ℝ≥0, Fin 2 × Fin 2 → ℝ)

/-- Time-doubling map on continuous four-gamete paths, inverse to `durrettHalfTimePath`. -/
def durrettDoubleTimePath (w : GametePath) : GametePath :=
  w.comp ⟨fun t : ℝ≥0 => (2 : ℝ≥0) * t, continuous_const.mul continuous_id⟩

private theorem continuous_durrettDoubleTimePath : Continuous durrettDoubleTimePath :=
  ContinuousMap.continuous_precomp _

private theorem durrettHalfTime_doubleTime (w : GametePath) :
    durrettHalfTimePath (durrettDoubleTimePath w) = w := by
  ext t g
  have ht : (2 : ℝ≥0) * ((1 / 2 : ℝ≥0) * t) = t := by
    apply NNReal.eq
    push_cast
    ring
  change w ((2 : ℝ≥0) * ((1 / 2 : ℝ≥0) * t)) g = w t g
  rw [ht]

/-- Time-doubling converts any Durrett four-gamete diffusion law at parameter `R` into an
`IsTwoLocusProcessLaw` at recombination parameter `2 * R`. -/
theorem isDurrettFourGamete_toTwoLocus {R : ℝ} {πA πB : Fin 2 → ℝ} {x : gameteSimplex 2 2}
    {Q : Measure GametePath} (hQ : IsDurrettFourGameteProcessLaw R x Q) :
    IsTwoLocusProcessLaw 0 0 (2 * R) πA πB 0 0 (Measure.dirac x) (Q.map durrettDoubleTimePath) := by
  let b : ℝ≥0 := 2
  have hc := continuous_durrettDoubleTimePath.measurable
  refine ⟨(Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr hQ.isProbabilityMeasure,
    ?_, ?_, ?_⟩
  · have he : (fun w : GametePath => w 0) ∘ durrettDoubleTimePath = fun w => w 0 := by
      funext w
      change w (b * 0) = w 0
      rw [mul_zero]
    rw [Measure.map_map (ContinuousMap.measurable_eval 0) hc, he, hQ.initial,
      Measure.map_dirac' measurable_subtype_coe]
  · have hmeas : MeasurableSet {w : GametePath | ∀ t, w t ∈ gameteSimplex 2 2} := by
      have he : {w : GametePath | ∀ t, w t ∈ gameteSimplex 2 2} =
          ⋂ t : ℝ≥0, (fun w : GametePath => w t) ⁻¹' gameteSimplex 2 2 := by
        ext w
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
      rw [he]
      exact (isClosed_iInter fun t : ℝ≥0 =>
        isCompact_gameteSimplex.isClosed.preimage (continuous_eval_const t)).measurableSet
    apply (ae_map_iff hc.aemeasurable hmeas).2
    filter_upwards [hQ.mem] with w hw
    exact fun t => hw (b * t)
  · intro f s t hst k r hr h
    let A := durrettFourGameteGeneratorAt R f
    let p := twoLocusGenerator 0 0 (2 * R) πA πB 0 0 f
    have hI (w : GametePath) (hw : ∀ u, w u ∈ gameteSimplex 2 2) :
        (∫ u in (s : ℝ)..t, eval (w (b * u.toNNReal)) p) =
          ∫ u in ((b * s : ℝ≥0) : ℝ)..((b * t : ℝ≥0) : ℝ), A (w u.toNNReal) := by
      let g : ℝ → ℝ := fun u => A (w u.toNNReal)
      have he (u : ℝ) : eval (w (b * u.toNNReal)) p = (2 : ℝ) * g ((2 : ℝ) * u) := by
        have hn : ((2 : ℝ) * u).toNNReal = b * u.toNNReal := by
          rw [Real.toNNReal_mul (by norm_num)]
          congr 1
          apply NNReal.eq
          rw [Real.coe_toNNReal 2 (by norm_num)]
          norm_num [b]
        have hgen : (1 / 2 : ℝ) * eval (w (b * u.toNNReal)) p = A (w (b * u.toNNReal)) :=
          durrettFourGamete_clock_generator R πA πB _ (hw (b * u.toNNReal)).2 f
        change eval (w (b * u.toNNReal)) p = (2 : ℝ) * A (w ((2 : ℝ) * u).toNNReal)
        rw [hn]
        linarith
      simp_rw [he]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left g (by norm_num : (2 : ℝ) ≠ 0),
        smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
      simp only [b, NNReal.coe_mul, NNReal.coe_ofNat]
      rfl
    let D : GametePath → ℝ := fun w =>
      (eval (w t) f - eval (w s) f - ∫ u in (s : ℝ)..t, eval (w u.toNNReal) p) *
        h (fun j => w (r j))
    have hDc : Continuous D := by
      have hj : Continuous (fun z : GametePath × ℝ => eval (z.1 z.2.toNNReal) p) :=
        (MvPolynomial.continuous_eval p).comp (continuous_eval.comp
          (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
      exact ((((MvPolynomial.continuous_eval f).comp (continuous_eval_const t)).sub
        ((MvPolynomial.continuous_eval f).comp (continuous_eval_const s))).sub
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hj _ _)).mul
        (h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j)))
    change (∫ w, D w ∂Q.map durrettDoubleTimePath) = 0
    rw [integral_map hc.aemeasurable hDc.aestronglyMeasurable]
    calc
      (∫ w, D (durrettDoubleTimePath w) ∂Q) =
          ∫ w, (eval (w (b * t)) f - eval (w (b * s)) f -
              ∫ u in ((b * s : ℝ≥0) : ℝ)..((b * t : ℝ≥0) : ℝ), A (w u.toNNReal)) *
            h (fun j => w (b * r j)) ∂Q := by
        apply integral_congr_ae
        filter_upwards [hQ.mem] with w hw
        change (eval (w (b * t)) f - eval (w (b * s)) f -
          ∫ u in (s : ℝ)..t, eval (w (b * u.toNNReal)) p) * h (fun j => w (b * r j)) = _
        rw [hI w hw]
      _ = 0 := hQ.martingale f (b * s) (b * t)
        (mul_le_mul_of_nonneg_left hst (by positivity)) k (fun j => b * r j)
        (fun j => mul_le_mul_of_nonneg_left (hr j) (by positivity)) h

/-- Uniqueness of the Durrett four-gamete diffusion martingale problem. -/
theorem isDurrettFourGameteProcessLaw_unique {R : ℝ} {x : gameteSimplex 2 2}
    {Q₁ Q₂ : Measure GametePath}
    (hQ₁ : IsDurrettFourGameteProcessLaw R x Q₁) (hQ₂ : IsDurrettFourGameteProcessLaw R x Q₂) :
    Q₁ = Q₂ := by
  let π : Fin 2 → ℝ := fun _ => 1 / 2
  have h1 := isDurrettFourGamete_toTwoLocus (πA := π) (πB := π) hQ₁
  have h2 := isDurrettFourGamete_toTwoLocus (πA := π) (πB := π) hQ₂
  have heq : Q₁.map durrettDoubleTimePath = Q₂.map durrettDoubleTimePath := h1.unique h2
  have hhalf : Continuous durrettHalfTimePath := ContinuousMap.continuous_precomp _
  have hcomp : durrettHalfTimePath ∘ durrettDoubleTimePath = id := funext durrettHalfTime_doubleTime
  have hback : ∀ Q : Measure GametePath,
      (Q.map durrettDoubleTimePath).map durrettHalfTimePath = Q := fun Q => by
    rw [Measure.map_map hhalf.measurable continuous_durrettDoubleTimePath.measurable, hcomp,
      Measure.map_id]
  rw [← hback Q₁, heq, hback Q₂]

/-- Existence and uniqueness of the Durrett four-gamete diffusion law for every `0 ≤ R` and
initial gamete distribution `x ∈ gameteSimplex 2 2`.

Source: durrett2008, sec. 8.2, Theorem 8.6, pp. 322–323. -/
theorem existsUnique_isDurrettFourGameteProcessLaw {R : ℝ} (hR : 0 ≤ R)
    (x : gameteSimplex 2 2) :
    ∃! Q : Measure GametePath, IsDurrettFourGameteProcessLaw R x Q := by
  let π : Fin 2 → ℝ := fun _ => 1 / 2
  have hπ0 : ∀ i, 0 ≤ π i := fun _ => by norm_num [π]
  have hπ1 : ∑ i : Fin 2, π i = 1 := by norm_num [π, Fin.sum_univ_two]
  obtain ⟨P, hP, -⟩ := existsUnique_isTwoLocusProcessLaw le_rfl le_rfl (by linarith : 0 ≤ 2 * R)
    hπ0 hπ0 hπ1 hπ1 0 0 (Measure.dirac x)
  exact ⟨P.map durrettHalfTimePath, hP.toDurrettFourGameteProcessLaw,
    fun Q hQ => isDurrettFourGameteProcessLaw_unique hQ hP.toDurrettFourGameteProcessLaw⟩

/-- Vector martingale defect bound with a fourth-power jump-tail penalty (no deterministic step
cap required). -/
theorem abs_vec_defect_le_of_fourth {G : Type*} [Fintype G]
    {a : ℕ → G → ℝ} (ha : ∀ m, a m ∈ cube G) {τ : ℝ} (hτ : 1 ≤ τ)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) {η ε Bf Bg : ℝ} (hη : 0 < η) (hε : 0 ≤ ε)
    {f g : (G → ℝ) → ℝ} (hgc : Continuous g)
    (hBf : ∀ x ∈ cube G, |f x| ≤ Bf) (hBg : ∀ x ∈ cube G, |g x| ≤ Bg) (hBgτ : 2 * Bg / τ ≤ ε)
    (hf : ∀ x ∈ cube G, ∀ y ∈ cube G, dist x y ≤ η → |f x - f y| ≤ ε)
    (hg : ∀ x ∈ cube G, ∀ y ∈ cube G, dist x y ≤ η → |g x - g y| ≤ ε)
    (err : ℕ → ℝ) (herr : ∀ l, |err l| ≤ ε) :
    |(f (vint a (τ * t)) - f (vint a (τ * s)) - ∫ u in s..t, g (vint a (τ * u))) -
      (f (a ⌈τ * t⌉₊) - f (a ⌈τ * s⌉₊) -
        ∑ l ∈ Finset.Ico ⌈τ * s⌉₊ ⌈τ * t⌉₊, (g (a l) + err l) / τ)| ≤
      (2 * t + 5) * ε +
        (4 * Bf + (2 * t + 1) * Bg + (t + 1) * ε) *
          ∑ i : G, ∑ l ∈ Finset.range ⌈τ * t⌉₊, (a (l + 1) i - a l i) ^ 4 / η ^ 4 := by
  have hBf0 : 0 ≤ Bf := (abs_nonneg _).trans (hBf _ (ha 0))
  have hBg0 : 0 ≤ Bg := (abs_nonneg _).trans (hBg _ (ha 0))
  have ht0 : 0 ≤ t := hs0.trans hst
  have hK1 : 0 ≤ 4 * Bf + (2 * t + 1) * Bg + (t + 1) * ε := by positivity
  by_cases hsmall : ∀ l < ⌈τ * t⌉₊, dist (a (l + 1)) (a l) ≤ η
  · have h0 := abs_vec_defect_le ha hτ hs0 hst hη.le hε hgc hBg hBgτ hf hg hsmall err herr
    have hnn : 0 ≤ ∑ i : G, ∑ l ∈ Finset.range ⌈τ * t⌉₊, (a (l + 1) i - a l i) ^ 4 / η ^ 4 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    linarith [mul_nonneg hK1 hnn]
  · push Not at hsmall
    obtain ⟨l0, hl0, hdist⟩ := hsmall
    have hcoord : ∃ i : G, η < |a (l0 + 1) i - a l0 i| := by
      by_contra hno
      push Not at hno
      have hle : dist (a (l0 + 1)) (a l0) ≤ η :=
        (dist_pi_le_iff hη.le).2 fun i => by rw [Real.dist_eq]; exact hno i
      linarith
    obtain ⟨i0, hi0⟩ := hcoord
    have h1_le : 1 ≤ ∑ i : G, ∑ l ∈ Finset.range ⌈τ * t⌉₊,
        (a (l + 1) i - a l i) ^ 4 / η ^ 4 := by
      have hterm : 1 ≤ (a (l0 + 1) i0 - a l0 i0) ^ 4 / η ^ 4 := by
        rw [one_le_div (pow_pos hη 4)]
        have h4 := pow_le_pow_left₀ hη.le hi0.le 4
        have hab4 : |a (l0 + 1) i0 - a l0 i0| ^ 4 = (a (l0 + 1) i0 - a l0 i0) ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
        linarith
      have hinner : (a (l0 + 1) i0 - a l0 i0) ^ 4 / η ^ 4 ≤
          ∑ l ∈ Finset.range ⌈τ * t⌉₊, (a (l + 1) i0 - a l i0) ^ 4 / η ^ 4 := by
        exact Finset.single_le_sum (f := fun l => (a (l + 1) i0 - a l i0) ^ 4 / η ^ 4)
          (fun _ _ => by positivity) (Finset.mem_range.2 hl0)
      have houter : (∑ l ∈ Finset.range ⌈τ * t⌉₊, (a (l + 1) i0 - a l i0) ^ 4 / η ^ 4) ≤
          ∑ i : G, ∑ l ∈ Finset.range ⌈τ * t⌉₊, (a (l + 1) i - a l i) ^ 4 / η ^ 4 := by
        exact Finset.single_le_sum
          (f := fun i => ∑ l ∈ Finset.range ⌈τ * t⌉₊, (a (l + 1) i - a l i) ^ 4 / η ^ 4)
          (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i0)
      linarith
    have hτ0 : 0 < τ := by linarith
    set k := ⌈τ * s⌉₊
    set m := ⌈τ * t⌉₊
    have hkm : k ≤ m := Nat.ceil_mono (mul_le_mul_of_nonneg_left hst hτ0.le)
    have hmk : ((m : ℝ) - k) / τ ≤ t + 1 := by
      rw [div_le_iff₀ hτ0]
      have hm2 : (m : ℝ) < τ * t + 1 := Nat.ceil_lt_add_one (mul_nonneg hτ0.le ht0)
      have hk1 : τ * s ≤ k := Nat.le_ceil _
      have hτs : 0 ≤ τ * s := mul_nonneg hτ0.le hs0
      nlinarith
    have hcard : ((Finset.Ico k m).card : ℝ) = (m : ℝ) - k := by
      rw [Nat.card_Ico, Nat.cast_sub hkm]
    set I : ℝ := ∫ u in s..t, g (vint a (τ * u))
    set S : ℝ := ∑ l ∈ Finset.Ico k m, (g (a l) + err l) / τ
    have hint : |I| ≤ t * Bg := by
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (C := Bg)
        (f := fun u => g (vint a (τ * u))) (fun u _ => by
          rw [Real.norm_eq_abs]; exact hBg _ (vint_mem_cube ha _))
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hst)] at hi
      have : Bg * (t - s) ≤ t * Bg := by nlinarith
      exact hi.trans this
    have hsum : |S| ≤ (t + 1) * (Bg + ε) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ l ∈ Finset.Ico k m, |(g (a l) + err l) / τ|
          ≤ ∑ _l ∈ Finset.Ico k m, (Bg + ε) / τ := by
            refine Finset.sum_le_sum fun l _ => ?_
            rw [abs_div, abs_of_pos hτ0]
            exact div_le_div_of_nonneg_right
              ((abs_add_le _ _).trans (add_le_add (hBg _ (ha l)) (herr l))) hτ0.le
        _ = ((m : ℝ) - k) / τ * (Bg + ε) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
        _ ≤ (t + 1) * (Bg + ε) := mul_le_mul_of_nonneg_right hmk (by positivity)
    have hcrude : |(f (vint a (τ * t)) - f (vint a (τ * s)) - I) -
        (f (a m) - f (a k) - S)| ≤
        4 * Bf + (2 * t + 1) * Bg + (t + 1) * ε := by
      have h1 : |f (vint a (τ * t))| ≤ Bf := hBf _ (vint_mem_cube ha _)
      have h2 : |f (vint a (τ * s))| ≤ Bf := hBf _ (vint_mem_cube ha _)
      have h3 : |f (a m)| ≤ Bf := hBf _ (ha m)
      have h4 : |f (a k)| ≤ Bf := hBf _ (ha k)
      have hrew : (f (vint a (τ * t)) - f (vint a (τ * s)) - I) - (f (a m) - f (a k) - S) =
          (f (vint a (τ * t)) - f (vint a (τ * s))) + (-f (a m) + f (a k)) + (-I + S) := by ring
      rw [hrew]
      have ha1 := abs_add_three (f (vint a (τ * t)) - f (vint a (τ * s)))
        (-f (a m) + f (a k)) (-I + S)
      have hb1 := abs_sub (f (vint a (τ * t))) (f (vint a (τ * s)))
      have hb2 := abs_add_le (-f (a m)) (f (a k))
      have hb3 := abs_add_le (-I) S
      rw [abs_neg] at hb2 hb3
      nlinarith
    have hmul : 4 * Bf + (2 * t + 1) * Bg + (t + 1) * ε ≤
        (4 * Bf + (2 * t + 1) * Bg + (t + 1) * ε) *
          ∑ i : G, ∑ l ∈ Finset.range m, (a (l + 1) i - a l i) ^ 4 / η ^ 4 := by
      simpa using mul_le_mul_of_nonneg_left h1_le hK1
    have hεnn : 0 ≤ (2 * t + 5) * ε := by positivity
    linarith

/-- Vanishing of the vector martingale test under fourth-moment jump control and uniform
generator convergence. -/
theorem tendsto_integral_vecTest_of_fourth {G : Type*} [Finite G]
    {Sₙ : ℕ → Type*} [∀ n, Fintype (Sₙ n)] [∀ n, MeasurableSpace (Sₙ n)]
    [∀ n, DiscreteMeasurableSpace (Sₙ n)]
    (C : ∀ n, FinChain (Sₙ n)) (Y : ∀ n, Sₙ n → G → ℝ) (τ : ℕ → ℝ) (x : ∀ n, Sₙ n)
    (hY : ∀ n z, Y n z ∈ cube G) (hτ : Tendsto τ atTop atTop) (e : ℕ → ℝ)
    (hq : ∀ i : G, ∀ᶠ n in atTop, ∀ z,
      (C n).expect (fun w => (Y n w i - Y n z i) ^ 4) z ≤ e n / τ n)
    (he : Tendsto e atTop (𝓝 0))
    {F AF : (G → ℝ) → ℝ} (hF : Continuous F) (hAF : Continuous AF)
    (hgen : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z,
      |τ n * ((C n).expect (F ∘ Y n) z - F (Y n z)) - AF (Y n z)| ≤ ε)
    {s t : ℝ≥0} (hst : s ≤ t) {k : ℕ} (r : Fin k → ℝ≥0) (hr : ∀ j, r j ≤ s)
    (h : (Fin k → G → ℝ) →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, vecTest F AF s t r h (vecPath (τ n) fun m => Y n (ω m))
        ∂(C n).pathLaw (x n)) atTop (𝓝 0) := by
  have := Fintype.ofFinite G
  obtain ⟨Bf, hBf'⟩ := isCompact_cube.exists_bound_of_continuousOn (hF.continuousOn (s := cube G))
  obtain ⟨Bg, hBg'⟩ := isCompact_cube.exists_bound_of_continuousOn (hAF.continuousOn (s := cube G))
  have hBf : ∀ z ∈ cube G, |F z| ≤ Bf := fun z hz => by rw [← Real.norm_eq_abs]; exact hBf' z hz
  have hBg : ∀ z ∈ cube G, |AF z| ≤ Bg := fun z hz => by rw [← Real.norm_eq_abs]; exact hBg' z hz
  have hBf0 : 0 ≤ Bf := (abs_nonneg _).trans (hBf _ (clampVec_mem 0))
  have hBg0 : 0 ≤ Bg := (abs_nonneg _).trans (hBg _ (clampVec_mem 0))
  have hfu := isCompact_cube.uniformContinuousOn_of_continuous (hF.continuousOn (s := cube G))
  have hgu := isCompact_cube.uniformContinuousOn_of_continuous (hAF.continuousOn (s := cube G))
  rw [Metric.uniformContinuousOn_iff_le] at hfu hgu
  have hT : (0 : ℝ) ≤ t := t.2
  refine tendsto_zero_of_forall_eventually_abs_le
    (‖h‖ * (2 * (t : ℝ) + 5 + Fintype.card G)) fun ε hε => ?_
  obtain ⟨η1, hη1, hf1⟩ := hfu ε hε
  obtain ⟨η2, hη2, hg2⟩ := hgu ε hε
  set η := min η1 η2
  have hη : 0 < η := lt_min hη1 hη2
  have hfη : ∀ z ∈ cube G, ∀ w ∈ cube G, dist z w ≤ η → |F z - F w| ≤ ε :=
    fun z hz w hw hzw => by
      have := hf1 z hz w hw (hzw.trans (min_le_left _ _))
      rwa [Real.dist_eq] at this
  have hgη : ∀ z ∈ cube G, ∀ w ∈ cube G, dist z w ≤ η → |AF z - AF w| ≤ ε :=
    fun z hz w hw hzw => by
      have := hg2 z hz w hw (hzw.trans (min_le_right _ _))
      rwa [Real.dist_eq] at this
  set K1 : ℝ := 4 * Bf + (2 * (t : ℝ) + 1) * Bg + ((t : ℝ) + 1) * ε
  have hK1 : 0 ≤ K1 := by positivity
  have hev4 : ∀ᶠ n in atTop, |e n| ≤ ε * η ^ 4 / (K1 * ((t : ℝ) + 1) + 1) := by
    have he' : Tendsto (fun n => |e n|) atTop (𝓝 0) := by simpa using he.abs
    exact he'.eventually (ge_mem_nhds (by positivity))
  have hqall : ∀ᶠ n in atTop, ∀ i : G, ∀ z,
      (C n).expect (fun w => (Y n w i - Y n z i) ^ 4) z ≤ e n / τ n :=
    eventually_all.2 hq
  obtain ⟨B, hB⟩ := exists_bound_vecTest hF hAF s t r h
  filter_upwards [hτ.eventually_ge_atTop 1, hτ.eventually_ge_atTop (2 * Bg / ε),
    hgen ε hε, hev4, hqall] with n h1 h2 h3 h4 h5
  have hτ0 : 0 < τ n := by linarith
  have hBgτ : 2 * Bg / τ n ≤ ε := by
    rw [div_le_iff₀ hτ0]
    have := (div_le_iff₀ hε).1 h2
    linarith
  set k0 := ⌈τ n * s⌉₊
  set mt := ⌈τ n * t⌉₊
  have hkm : k0 ≤ mt := Nat.ceil_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast hst) hτ0.le)
  have hm2 : (mt : ℝ) < τ n * t + 1 := Nat.ceil_lt_add_one (by positivity)
  have hu : ∀ j, τ n * (r j : ℝ) ≤ k0 := fun j =>
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hr j) hτ0.le).trans (Nat.le_ceil _)
  set H : (ℕ → Sₙ n) → ℝ := fun ω => h (fun j => vint (fun l => Y n (ω l)) (τ n * r j))
  have hHv : Measurable[Filtration.piLE (X := fun _ : ℕ => Sₙ n) k0]
      fun ω : ℕ → Sₙ n => fun j => vint (fun l => Y n (ω l)) (τ n * r j) := by
    let _ : MeasurableSpace (ℕ → Sₙ n) := Filtration.piLE (X := fun _ : ℕ => Sₙ n) k0
    exact Measurable.of_eval fun j => Measurable.of_eval fun i =>
      measurable_interpolate_piLE (fun z => Y n z i) (hu j)
  have hHm : StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ => Sₙ n) k0] H :=
    (h.continuous.measurable.comp hHv).stronglyMeasurable
  have hHmeas : Measurable H := hHm.measurable.mono (Filtration.piLE.le _) le_rfl
  have hHB : ∀ ω, |H ω| ≤ ‖h‖ := fun ω => by rw [← Real.norm_eq_abs]; exact h.norm_coe_le_norm _
  have hD0 := (C n).integral_mul_dynkin (x n) (F ∘ Y n) hHm hHB mt hkm
  have hDint := (C n).integrable_mul_dynkin (x n) (F ∘ Y n) k0 hHmeas hHB mt
  have hMint : Integrable (fun ω : ℕ → Sₙ n => vecTest F AF s t r h
      (vecPath (τ n) fun m => Y n (ω m))) ((C n).pathLaw (x n)) :=
    Integrable.of_bound (((continuous_vecTest hF hAF s t r h).measurable.comp
      (measurable_vecPath (Y n) (τ n))).aestronglyMeasurable) B
      (Eventually.of_forall fun ω => hB _)
  set err : Sₙ n → ℝ := fun z => τ n * ((C n).expect (F ∘ Y n) z - F (Y n z)) - AF (Y n z)
  have hgen' : ∀ z, (C n).expect (F ∘ Y n) z - (F ∘ Y n) z = (AF (Y n z) + err z) / τ n := by
    intro z; rw [eq_div_iff hτ0.ne']; simp only [err, Function.comp_apply]; ring
  have hpt : ∀ ω : ℕ → Sₙ n,
      |vecTest F AF s t r h (vecPath (τ n) fun m => Y n (ω m)) -
        H ω * ((F ∘ Y n) (ω mt) - (F ∘ Y n) (ω k0) -
          ∑ l ∈ Finset.Ico k0 mt, ((C n).expect (F ∘ Y n) (ω l) - (F ∘ Y n) (ω l)))| ≤
      ‖h‖ * ((2 * (t : ℝ) + 5) * ε + K1 *
        ∑ i : G, ∑ l ∈ Finset.range mt, (Y n (ω (l + 1)) i - Y n (ω l) i) ^ 4 / η ^ 4) := by
    intro ω
    have ha : ∀ l, Y n (ω l) ∈ cube G := fun l => hY n (ω l)
    rw [vecTest_vecPath F AF s t r h ha (τ n)]
    have hdef := abs_vec_defect_le_of_fourth ha h1 (s := s) (t := t) (NNReal.coe_nonneg s)
      (by exact_mod_cast hst) hη hε.le hAF hBf hBg hBgτ hfη hgη
      (fun l => err (ω l)) (fun l => h3 (ω l))
    have hs : ∑ l ∈ Finset.Ico k0 mt, ((C n).expect (F ∘ Y n) (ω l) - (F ∘ Y n) (ω l)) =
        ∑ l ∈ Finset.Ico k0 mt, (AF (Y n (ω l)) + err (ω l)) / τ n :=
      Finset.sum_congr rfl fun l _ => hgen' (ω l)
    rw [hs]
    simp only [Function.comp_apply]
    have e : ∀ P Q : ℝ, P * H ω - H ω * Q = H ω * (P - Q) := fun P Q => by ring
    rw [e, abs_mul]
    exact mul_le_mul (hHB ω) hdef (abs_nonneg _) (norm_nonneg _)
  have hIs : ∀ i : G, ∀ l, Integrable
      (fun ω : ℕ → Sₙ n => (Y n (ω (l + 1)) i - Y n (ω l) i) ^ 4 / η ^ 4)
      ((C n).pathLaw (x n)) :=
    fun i l => ((C n).integrable_step_pow_four (fun z => Y n z i) (x n) l).div_const _
  have hIsum_i : ∀ i : G, Integrable
      (fun ω : ℕ → Sₙ n => ∑ l ∈ Finset.range mt, (Y n (ω (l + 1)) i - Y n (ω l) i) ^ 4 / η ^ 4)
      ((C n).pathLaw (x n)) := fun i => integrable_finsetSum _ fun l _ => hIs i l
  have hIsum : Integrable
      (fun ω : ℕ → Sₙ n => ∑ i : G, ∑ l ∈ Finset.range mt,
        (Y n (ω (l + 1)) i - Y n (ω l) i) ^ 4 / η ^ 4) ((C n).pathLaw (x n)) :=
    integrable_finsetSum _ fun i _ => hIsum_i i
  have htail_i : ∀ i : G,
      K1 * (∫ ω, (∑ l ∈ Finset.range mt, (Y n (ω (l + 1)) i - Y n (ω l) i) ^ 4 / η ^ 4)
        ∂(C n).pathLaw (x n)) ≤ ε := by
    intro i
    set Ssum : ℝ := ∑ l ∈ Finset.range mt,
      ∫ ω, (Y n (ω (l + 1)) i - Y n (ω l) i) ^ 4 ∂(C n).pathLaw (x n)
    have hSle : Ssum ≤ (mt : ℝ) * (e n / τ n) := by
      calc Ssum ≤ ∑ _l ∈ Finset.range mt, e n / τ n :=
            Finset.sum_le_sum fun l _ =>
              (C n).integral_step_pow_four_le (fun z => Y n z i) (h5 i) (x n) l
        _ = (mt : ℝ) * (e n / τ n) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hint_eq : (∫ ω, (∑ l ∈ Finset.range mt,
          (Y n (ω (l + 1)) i - Y n (ω l) i) ^ 4 / η ^ 4) ∂(C n).pathLaw (x n)) =
        Ssum / η ^ 4 := by
      rw [integral_finsetSum _ fun l _ => hIs i l, Finset.sum_div]
      exact Finset.sum_congr rfl fun l _ => integral_div _ _
    rw [hint_eq]
    have hmt_le : (mt : ℝ) ≤ τ n * ((t : ℝ) + 1) := by
      have : τ n * ((t : ℝ) + 1) = τ n * t + τ n := by ring
      linarith
    exact defect_tail_le hK1 hT hτ0 hη hε (Nat.cast_nonneg mt) hmt_le hSle h4
  have hdiff : ∫ ω, vecTest F AF s t r h (vecPath (τ n) fun m => Y n (ω m)) ∂(C n).pathLaw (x n) =
      ∫ ω, (vecTest F AF s t r h (vecPath (τ n) fun m => Y n (ω m)) -
        H ω * ((F ∘ Y n) (ω mt) - (F ∘ Y n) (ω k0) -
          ∑ l ∈ Finset.Ico k0 mt, ((C n).expect (F ∘ Y n) (ω l) - (F ∘ Y n) (ω l))))
      ∂(C n).pathLaw (x n) := by
    rw [integral_sub hMint hDint, hD0, sub_zero]
  rw [hdiff]
  calc _ ≤ ∫ ω, |vecTest F AF s t r h (vecPath (τ n) fun m => Y n (ω m)) -
          H ω * ((F ∘ Y n) (ω mt) - (F ∘ Y n) (ω k0) -
            ∑ l ∈ Finset.Ico k0 mt, ((C n).expect (F ∘ Y n) (ω l) - (F ∘ Y n) (ω l)))|
          ∂(C n).pathLaw (x n) := abs_integral_le_integral_abs
    _ ≤ ∫ ω, ‖h‖ * ((2 * (t : ℝ) + 5) * ε + K1 *
          ∑ i : G, ∑ l ∈ Finset.range mt, (Y n (ω (l + 1)) i - Y n (ω l) i) ^ 4 / η ^ 4)
          ∂(C n).pathLaw (x n) :=
          integral_mono (hMint.sub hDint).abs
            (((integrable_const _).add (hIsum.const_mul K1)).const_mul _) hpt
    _ = ‖h‖ * ((2 * (t : ℝ) + 5) * ε + ∑ i : G, K1 *
          ∫ ω, (∑ l ∈ Finset.range mt, (Y n (ω (l + 1)) i - Y n (ω l) i) ^ 4 / η ^ 4)
            ∂(C n).pathLaw (x n)) := by
          rw [integral_const_mul, integral_add (integrable_const _) (hIsum.const_mul K1),
            integral_const, integral_const_mul K1, integral_finsetSum _ fun i _ => hIsum_i i,
            Finset.mul_sum]
          simp only [probReal_univ, one_smul]
    _ ≤ ‖h‖ * ((2 * (t : ℝ) + 5) * ε + ∑ _i : G, ε) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum fun i _ => htail_i i))
            (norm_nonneg _)
    _ = ‖h‖ * (2 * (t : ℝ) + 5 + Fintype.card G) * ε := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private theorem isDurrettFourGameteProcessLaw_of_mapClusterPt
    (M : ℕ → ℕ) (hM : ∀ N, 0 < M N) (hMdiv : Tendsto (fun N => (M N : ℝ)) atTop atTop)
    (r : ℕ → ℝ) (hr0 : ∀ N, 0 ≤ r N) (hr1 : ∀ N, r N ≤ 1) {R : ℝ}
    (hR : Tendsto (fun N => (M N : ℝ) * r N) atTop (𝓝 R))
    (a : ∀ N, AlleleCounts (M N) 4) (z₀ : gameteSimplex 2 2)
    (hz : Tendsto (fun N => countGameteFreq (M N) (a N)) atTop (𝓝 (z₀ : G2 → ℝ)))
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hq : ∀ g : G2, ∀ᶠ N in atTop, ∀ b,
      (ldWFChain (M N) (hM N) (r N) 0 (hr0 N) (hr1 N) le_rfl (by norm_num)).expect
        (fun w => (countGameteFreq (M N) w g - countGameteFreq (M N) b g) ^ 4) b ≤
        e N / (M N : ℝ))
    {μ : ℕ → ProbabilityMeasure GametePath}
    (hInt : ∀ N (Φ : GametePath →ᵇ ℝ),
      (∫ w, Φ w ∂(μ N : Measure GametePath)) =
        ∫ ω, Φ (vecPath (M N : ℝ) fun m => countGameteFreq (M N) (ω m))
          ∂((ldWFChain (M N) (hM N) (r N) 0 (hr0 N) (hr1 N) le_rfl (by norm_num)).pathLaw (a N)))
    {Q : ProbabilityMeasure GametePath} (hCl : MapClusterPt Q atTop μ) :
    IsDurrettFourGameteProcessLaw R z₀ (Q : Measure GametePath) := by
  let C : ∀ N, FinChain (AlleleCounts (M N) 4) := fun N =>
    ldWFChain (M N) (hM N) (r N) 0 (hr0 N) (hr1 N) le_rfl (by norm_num)
  let Y : ∀ N, AlleleCounts (M N) 4 → G2 → ℝ := fun N => countGameteFreq (M N)
  let τ : ℕ → ℝ := fun N => (M N : ℝ)
  have hYK : ∀ N b, Y N b ∈ gameteSimplex 2 2 :=
    fun N b => countGameteFreq_mem_gameteSimplex (hM N) b
  have hYcube : ∀ N b, Y N b ∈ cube G2 := fun N b => gameteSimplex_subset_cube (hYK N b)
  have hStart : ∀ᵐ w ∂(Q : Measure GametePath), w 0 = (z₀ : G2 → ℝ) := by
    have hcont : Continuous fun w : GametePath => min 1 (dist (w 0) (z₀ : G2 → ℝ)) :=
      continuous_const.min ((continuous_eval_const 0).dist continuous_const)
    have hnn : ∀ w : GametePath, 0 ≤ min 1 (dist (w 0) (z₀ : G2 → ℝ)) :=
      fun _ => le_min zero_le_one dist_nonneg
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : GametePath →ᵇ ℝ,
        ∀ w, Φ w = min 1 (dist (w 0) (z₀ : G2 → ℝ)) :=
      ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hcont 1
        fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (hnn w)]; exact min_le_left _ _,
        fun _ => rfl⟩
    have hval : ∀ N, ∫ w, Φ w ∂(μ N : Measure GametePath) =
        min 1 (dist (Y N (a N)) (z₀ : G2 → ℝ)) := by
      intro N
      rw [hInt]
      have hae : (fun ω => Φ (vecPath (τ N) fun m => Y N (ω m))) =ᵐ[(C N).pathLaw (a N)]
          fun _ => min 1 (dist (Y N (a N)) (z₀ : G2 → ℝ)) := by
        filter_upwards [(C N).ae_eval_zero (a N)] with ω hω
        rw [hΦ]
        have h0 : (vecPath (τ N) fun m => Y N (ω m)) 0 = Y N (a N) := by
          ext g
          simp only [vecPath_apply, vint, NNReal.coe_zero, mul_zero,
            interpolate_of_nonpos _ le_rfl, hω]
        rw [h0]
      rw [integral_congr_ae hae, integral_const]
      simp only [probReal_univ, one_smul]
    have hlim : Tendsto (fun N => ∫ w, Φ w ∂(μ N : Measure GametePath)) atTop (𝓝 0) := by
      simp_rw [hval]
      have hd : Tendsto (fun N => dist (Y N (a N)) (z₀ : G2 → ℝ)) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.1 hz
      simpa [min_eq_right zero_le_one] using (tendsto_const_nhds (x := (1 : ℝ))).min hd
    filter_upwards [ae_eq_zero_of_mapClusterPt hCl Φ (fun w => by rw [hΦ]; exact hnn w) hlim]
      with w hw
    rw [hΦ] at hw
    have hd0 : dist (w 0) (z₀ : G2 → ℝ) = 0 := by
      rcases le_total 1 (dist (w 0) (z₀ : G2 → ℝ)) with h1 | h1
      · rw [min_eq_left h1] at hw; exact absurd hw one_ne_zero
      · rwa [min_eq_right h1] at hw
    exact dist_eq_zero.1 hd0
  have hInitMeas : (Q : Measure GametePath).map (fun w : GametePath => w 0) =
      Measure.dirac (z₀ : G2 → ℝ) := by
    rw [Measure.map_congr hStart, Measure.map_const, measure_univ, one_smul]
  have hmem_t : ∀ t : ℝ≥0, ∀ᵐ w ∂(Q : Measure GametePath), w t ∈ gameteSimplex 2 2 := by
    intro t
    have hcont : Continuous fun w : GametePath =>
        min 1 (Metric.infDist (w t) (gameteSimplex 2 2)) :=
      continuous_const.min ((Metric.continuous_infDist_pt _).comp (continuous_eval_const t))
    have hnn : ∀ w : GametePath, 0 ≤ min 1 (Metric.infDist (w t) (gameteSimplex 2 2)) :=
      fun _ => le_min zero_le_one Metric.infDist_nonneg
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : GametePath →ᵇ ℝ,
        ∀ w, Φ w = min 1 (Metric.infDist (w t) (gameteSimplex 2 2)) :=
      ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hcont 1
        fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (hnn w)]; exact min_le_left _ _,
        fun _ => rfl⟩
    have hlim : Tendsto (fun N => ∫ w, Φ w ∂(μ N : Measure GametePath)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr fun N => ?_
      rw [hInt]
      symm
      refine integral_eq_zero_of_ae (Eventually.of_forall fun ω => ?_)
      change Φ (vecPath (τ N) fun m => Y N (ω m)) = 0
      rw [hΦ, vecPath_apply,
        Metric.infDist_zero_of_mem (vint_mem convex_gameteSimplex (fun m => hYK N (ω m)) _),
        min_eq_right zero_le_one]
    filter_upwards [ae_eq_zero_of_mapClusterPt hCl Φ (fun w => by rw [hΦ]; exact hnn w) hlim]
      with w hw
    rw [hΦ] at hw
    have hd : Metric.infDist (w t) (gameteSimplex 2 2) = 0 := by
      rcases le_total 1 (Metric.infDist (w t) (gameteSimplex 2 2)) with h1 | h1
      · rw [min_eq_left h1] at hw; exact absurd hw one_ne_zero
      · rwa [min_eq_right h1] at hw
    exact (isCompact_gameteSimplex.isClosed.mem_iff_infDist_zero ⟨z₀.val, z₀.property⟩).2 hd
  have hmem : ∀ᵐ w ∂(Q : Measure GametePath), ∀ t : ℝ≥0, w t ∈ gameteSimplex 2 2 := by
    obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
    filter_upwards [ae_all_iff.2 fun i => hmem_t (u i)] with w hw t
    have hcl : IsClosed {v : ℝ≥0 | w v ∈ gameteSimplex 2 2} :=
      isCompact_gameteSimplex.isClosed.preimage w.continuous
    have hsub : closure (range u) ⊆ {v : ℝ≥0 | w v ∈ gameteSimplex 2 2} :=
      closure_minimal (range_subset_iff.2 hw) hcl
    exact hsub (by rw [hu.closure_range]; exact mem_univ t)
  refine ⟨inferInstance, hInitMeas, hmem, ?_⟩
  intro f s t hst k r_times hr_times h_test
  let Ff : (G2 → ℝ) → ℝ := fun z => eval z f
  let AF : (G2 → ℝ) → ℝ := durrettFourGameteGeneratorAt R f
  have hFf : Continuous Ff := MvPolynomial.continuous_eval f
  have hAF : Continuous AF := by
    unfold AF durrettFourGameteGeneratorAt
    apply Continuous.add
    · refine continuous_finsetSum _ fun g _ => ?_
      have hg : Continuous (fun z : G2 → ℝ =>
          -durrettRecombinationSign g * R * durrettFourGameteLD z) := by
        unfold durrettFourGameteLD; fun_prop
      exact hg.mul (MvPolynomial.continuous_eval _)
    · apply continuous_const.mul
      refine continuous_finsetSum _ fun g _ => continuous_finsetSum _ fun h _ => ?_
      have hg : Continuous (fun z : G2 → ℝ => z g * ((if h = g then 1 else 0) - z h)) := by
        fun_prop
      exact hg.mul (MvPolynomial.continuous_eval _)
  have hzero : Tendsto (fun N => ∫ w, vecTestBCF hFf hAF s t r_times h_test w
      ∂(μ N : Measure GametePath)) atTop (𝓝 0) := by
    have h0 := tendsto_integral_vecTest_of_fourth C Y τ a hYcube hMdiv e hq he hFf hAF
      (ldWFChain_durrett_generatorLimit M hM hMdiv r hr0 hr1 hR f) hst r_times hr_times h_test
    exact h0.congr fun N => (hInt N (vecTestBCF hFf hAF s t r_times h_test)).symm
  have hdef := integral_eq_zero_of_mapClusterPt hCl (vecTestBCF hFf hAF s t r_times h_test) hzero
  rw [← hdef]
  refine integral_congr_ae ?_
  filter_upwards [hmem] with w hw
  have hc : ∀ u : ℝ≥0, clampVec (w u) = w u :=
    fun u => clampVec_of_mem (gameteSimplex_subset_cube (hw u))
  rw [vecTestBCF_apply]
  unfold vecTest
  simp only [hc]
  rfl

/-- General Durrett four-gamete diffusion path-law convergence for `ldWFChain (M N) _ (r N) 0` on
`M N` gene copies accelerated by `M N` with `(M N : ℝ) * r N → R`.

Source: durrett2008, sec. 8.2, Theorem 8.6, pp. 322–323. -/
theorem ldWFChain_durrett_pathLaw_converges
    (M : ℕ → ℕ) (hM : ∀ N, 0 < M N) (hMdiv : Tendsto (fun N => (M N : ℝ)) atTop atTop)
    (r : ℕ → ℝ) (hr0 : ∀ N, 0 ≤ r N) (hr1 : ∀ N, r N ≤ 1) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : Tendsto (fun N => (M N : ℝ) * r N) atTop (𝓝 R))
    (a : ∀ N, AlleleCounts (M N) 4) (z₀ : gameteSimplex 2 2)
    (hz : Tendsto (fun N => countGameteFreq (M N) (a N)) atTop (𝓝 (z₀ : G2 → ℝ))) :
    ∃! Q : Measure GametePath, IsDurrettFourGameteProcessLaw R z₀ Q ∧
      ∀ F : GametePath →ᵇ ℝ,
        Tendsto (fun N : ℕ =>
          ∫ ω, F (vecPath (M N : ℝ) fun m => countGameteFreq (M N) (ω m))
            ∂((ldWFChain (M N) (hM N) (r N) 0 (hr0 N) (hr1 N) le_rfl (by norm_num)).pathLaw
              (a N)))
          atTop (𝓝 (∫ w, F w ∂Q)) := by
  classical
  obtain ⟨Q₀, hQ₀, hQ₀_uniq⟩ := existsUnique_isDurrettFourGameteProcessLaw hR0 z₀
  let C : ∀ N, FinChain (AlleleCounts (M N) 4) := fun N =>
    ldWFChain (M N) (hM N) (r N) 0 (hr0 N) (hr1 N) le_rfl (by norm_num)
  let Y : ∀ N, AlleleCounts (M N) 4 → G2 → ℝ := fun N => countGameteFreq (M N)
  let τ : ℕ → ℝ := fun N => (M N : ℝ)
  let π : ∀ N, AlleleCounts (M N) 4 → ℝ := fun N b => if b = a N then 1 else 0
  have hπ0 : ∀ N b, 0 ≤ π N b := fun N b => by dsimp [π]; split_ifs <;> norm_num
  have hπ1 : ∀ N, ∑ b, π N b = 1 := fun N => Fintype.sum_ite_eq' (a N) (fun _ => (1 : ℝ))
  let μ : ℕ → ProbabilityMeasure GametePath := fun N => vecLaw (C N) (Y N) (τ N) (hπ0 N) (hπ1 N)
  have hYK : ∀ N b, Y N b ∈ gameteSimplex 2 2 :=
    fun N b => countGameteFreq_mem_gameteSimplex (hM N) b
  have hYcube : ∀ N b, Y N b ∈ cube G2 := fun N b => gameteSimplex_subset_cube (hYK N b)
  let B : ℝ := |R| + 1
  let c : ℝ := max B (1 + B ^ 2)
  let C4 : ℝ := 24 + 8 * B ^ 4
  let e : ℕ → ℝ := fun N => C4 / (M N : ℝ)
  have hRbd : ∀ᶠ N in atTop, (M N : ℝ) * r N ≤ B :=
    hR.eventually (ge_mem_nhds (by dsimp [B]; linarith [le_abs_self R]))
  have hβ : ∀ g : G2, ∀ᶠ N in atTop, ∀ b,
      |(C N).expect (fun w => Y N w g) b - Y N b g| ≤ c / τ N := by
    intro g
    filter_upwards [hMdiv.eventually_gt_atTop 0, hRbd] with N hMp hMR b
    have h1 := ldWFChain_drift_le (hM N) (hr0 N) (hr1 N) b g
    have h2 : r N ≤ B / (M N : ℝ) := (le_div_iff₀ hMp).2 (by linarith)
    exact (h1.trans h2).trans (div_le_div_of_nonneg_right (le_max_left B (1 + B ^ 2)) hMp.le)
  have hv : ∀ g : G2, ∀ᶠ N in atTop, ∀ b,
      (C N).expect (fun w => (Y N w g - Y N b g) ^ 2) b ≤ c / τ N := by
    intro g
    filter_upwards [hMdiv.eventually_ge_atTop 1, hRbd] with N hM1 hMR b
    have hMp : (0 : ℝ) < M N := by linarith
    have h1 := ldWFChain_secondMoment_le (hM N) (hr0 N) (hr1 N) b g
    have hr2 : r N ^ 2 ≤ B ^ 2 / (M N : ℝ) := by
      have ha : r N ^ 2 ≤ (B / M N) ^ 2 :=
        pow_le_pow_left₀ (hr0 N) ((le_div_iff₀ hMp).2 (by linarith)) 2
      have hb : (B / M N) ^ 2 ≤ B ^ 2 / M N := by
        rw [div_pow]
        exact div_le_div_of_nonneg_left (sq_nonneg B) hMp (by nlinarith)
      exact ha.trans hb
    have hsum : 1 / (M N : ℝ) + r N ^ 2 ≤ (1 + B ^ 2) / (M N : ℝ) := by
      rw [add_div]; linarith
    exact (h1.trans hsum).trans (div_le_div_of_nonneg_right (le_max_right B (1 + B ^ 2)) hMp.le)
  have hq : ∀ g : G2, ∀ᶠ N in atTop, ∀ b,
      (C N).expect (fun w => (Y N w g - Y N b g) ^ 4) b ≤ e N / τ N := by
    intro g
    filter_upwards [hMdiv.eventually_ge_atTop 1, hRbd] with N hM1 hMR b
    have hMp : (0 : ℝ) < M N := by linarith
    have h1 := ldWFChain_fourthMoment_le (hM N) (hr0 N) (hr1 N) b g
    have hr4 : r N ^ 4 ≤ B ^ 4 / (M N : ℝ) ^ 2 := by
      have ha : r N ^ 4 ≤ (B / M N) ^ 4 :=
        pow_le_pow_left₀ (hr0 N) ((le_div_iff₀ hMp).2 (by linarith)) 4
      have hb : (B / M N) ^ 4 ≤ B ^ 4 / (M N : ℝ) ^ 2 := by
        rw [div_pow]
        have hM4 : (M N : ℝ) ^ 2 ≤ (M N : ℝ) ^ 4 := by
          have : (1 : ℝ) ≤ (M N : ℝ) ^ 2 := by nlinarith
          nlinarith [sq_nonneg (M N : ℝ)]
        exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hMp) hM4
      exact ha.trans hb
    have hsum : 24 / (M N : ℝ) ^ 2 + 8 * r N ^ 4 ≤ C4 / (M N : ℝ) ^ 2 := by
      dsimp [C4]
      rw [add_div, mul_div_assoc]
      linarith [mul_le_mul_of_nonneg_left hr4 (by norm_num : (0 : ℝ) ≤ 8)]
    refine (h1.trans hsum).trans (le_of_eq ?_)
    dsimp [e, τ]; rw [div_div, sq]
  have he : Tendsto e atTop (𝓝 0) := tendsto_const_nhds.div_atTop hMdiv
  have hTight := isTightMeasureSet_vecLaw C Y τ hπ0 hπ1 hYcube hMdiv c e hβ hv hq he
  have hCompact := isCompact_closure_of_isTightMeasureSet (E := GametePath) (S := range μ) hTight
  have hInt : ∀ N (Φ : GametePath →ᵇ ℝ),
      (∫ w, Φ w ∂(μ N : Measure GametePath)) =
        ∫ ω, Φ (vecPath (M N : ℝ) fun m => countGameteFreq (M N) (ω m)) ∂(C N).pathLaw (a N) := by
    intro N Φ
    rw [integral_vecLaw]
    simp only [π, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  let Q₀' : ProbabilityMeasure GametePath := ⟨Q₀, hQ₀.isProbabilityMeasure⟩
  have hConv : Tendsto μ atTop (𝓝 Q₀') :=
    hCompact.tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun N => subset_closure ⟨N, rfl⟩)
      fun Q _ hCl => Subtype.ext (hQ₀_uniq _
        (isDurrettFourGameteProcessLaw_of_mapClusterPt M hM hMdiv r hr0 hr1 hR a z₀ hz e he hq
          hInt hCl))
  refine ⟨Q₀, ⟨hQ₀, fun F => ?_⟩, fun Q hQ => hQ₀_uniq Q hQ.1⟩
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hConv F
  exact h.congr fun N => hInt N F

/-- Diploid two-locus Wright–Fisher recombination scaling limit (`N` diploid individuals,
`M = 2N` gene copies, time accelerated by `2N`, `2N r_N → R`): rescaled haplotype-frequency
paths converge weakly in `C(ℝ≥0, Fin 2 × Fin 2 → ℝ)` to the unique four-haplotype diffusion with
drift `-η_i R D` and covariance `z_i (δ_{ij} - z_j)`.

Source: durrett2008, sec. 8.2, Theorem 8.6, pp. 322–323. -/
theorem wf_diploid_recombination_durrett_path_limit
    (r : ℕ → ℝ) (hr0 : ∀ N, 0 ≤ r N) (hr1 : ∀ N, r N ≤ 1) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : Tendsto (fun N : ℕ => ((2 * (N + 1) : ℕ) : ℝ) * r N) atTop (𝓝 R))
    (a : ∀ N, AlleleCounts (2 * (N + 1)) 4) (z₀ : gameteSimplex 2 2)
    (hz : Tendsto (fun N => countGameteFreq (2 * (N + 1)) (a N)) atTop (𝓝 (z₀ : G2 → ℝ))) :
    ∃! Q : Measure GametePath, IsDurrettFourGameteProcessLaw R z₀ Q ∧
      ∀ F : GametePath →ᵇ ℝ,
        Tendsto (fun N : ℕ =>
          ∫ ω, F (vecPath ((2 * (N + 1) : ℕ) : ℝ) fun m => countGameteFreq (2 * (N + 1)) (ω m))
            ∂((ldWFChain (2 * (N + 1)) (by omega) (r N) 0 (hr0 N) (hr1 N) le_rfl
              (by norm_num)).pathLaw (a N)))
          atTop (𝓝 (∫ w, F w ∂Q)) :=
  ldWFChain_durrett_pathLaw_converges (fun N => 2 * (N + 1)) (fun _ => by omega)
    (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (f := id) (fun N => by simp only [id]; omega) tendsto_id))
    r hr0 hr1 hR0 hR a z₀ hz

/-- Strictly positive recombination specialization (`0 < r N` and `0 < R`) of
the diploid two-locus Wright–Fisher scaling limit.

Source: durrett2008, sec. 8.2, Theorem 8.6, pp. 322–323. -/
theorem wf_diploid_recombination_pos_durrett_path_limit
    (r : ℕ → ℝ) (hrpos : ∀ N, 0 < r N) (hr1 : ∀ N, r N ≤ 1) {R : ℝ} (hRpos : 0 < R)
    (hR : Tendsto (fun N : ℕ => ((2 * (N + 1) : ℕ) : ℝ) * r N) atTop (𝓝 R))
    (a : ∀ N, AlleleCounts (2 * (N + 1)) 4) (z₀ : gameteSimplex 2 2)
    (hz : Tendsto (fun N => countGameteFreq (2 * (N + 1)) (a N)) atTop (𝓝 (z₀ : G2 → ℝ))) :
    ∃! Q : Measure GametePath, IsDurrettFourGameteProcessLaw R z₀ Q ∧
      ∀ F : GametePath →ᵇ ℝ,
        Tendsto (fun N : ℕ =>
          ∫ ω, F (vecPath ((2 * (N + 1) : ℕ) : ℝ) fun m => countGameteFreq (2 * (N + 1)) (ω m))
            ∂((ldWFChain (2 * (N + 1)) (by omega) (r N) 0 (hrpos N).le (hr1 N) le_rfl
              (by norm_num)).pathLaw (a N)))
          atTop (𝓝 (∫ w, F w ∂Q)) :=
  wf_diploid_recombination_durrett_path_limit r (fun N => (hrpos N).le) hr1 hRpos.le hR a z₀ hz

/-- Diploid multilocus scaling limit (two loci): the same statement as the diploid recombination
limit for `M = 2N` gene copies, time `2N`, and positive `2N r_N → R`.

Source: durrett2008, sec. 8.2, Theorem 8.6, pp. 322–323. -/
theorem wf_diploid_multilocus_durrett_path_limit
    (r : ℕ → ℝ) (hrpos : ∀ N, 0 < r N) (hr1 : ∀ N, r N ≤ 1) {R : ℝ} (hRpos : 0 < R)
    (hR : Tendsto (fun N : ℕ => ((2 * (N + 1) : ℕ) : ℝ) * r N) atTop (𝓝 R))
    (a : ∀ N, AlleleCounts (2 * (N + 1)) 4) (z₀ : gameteSimplex 2 2)
    (hz : Tendsto (fun N => countGameteFreq (2 * (N + 1)) (a N)) atTop (𝓝 (z₀ : G2 → ℝ))) :
    ∃! Q : Measure GametePath, IsDurrettFourGameteProcessLaw R z₀ Q ∧
      ∀ F : GametePath →ᵇ ℝ,
        Tendsto (fun N : ℕ =>
          ∫ ω, F (vecPath ((2 * (N + 1) : ℕ) : ℝ) fun m => countGameteFreq (2 * (N + 1)) (ω m))
            ∂((ldWFChain (2 * (N + 1)) (by omega) (r N) 0 (hrpos N).le (hr1 N) le_rfl
              (by norm_num)).pathLaw (a N)))
          atTop (𝓝 (∫ w, F w ∂Q)) :=
  wf_diploid_recombination_pos_durrett_path_limit r hrpos hr1 hRpos hR a z₀ hz

end Rhone.Diffusion
