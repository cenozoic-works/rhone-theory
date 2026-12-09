/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.BudgetConditionalKernel
public import Rhone.Probability.Kernel.ConditionalKernelDetermining
public import Rhone.Probability.ContinuousPathMoments

/-! # The Markov property for the neutral two-locus Wright–Fisher kernel -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory ContinuousMap MvPolynomial Rhone.Diffusion
open Rhone.LinearAlgebra.Recursion
open scoped NNReal BoundedContinuousFunction

open Classical in
theorem neutralTwoLocus_markov_pathLaw_kernel_exists
    {KA KB : ℕ} {θA θB ρ : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA : ∀ i, 0 ≤ πA i) (hsA : ∑ i, πA i = 1)
    (hπB : ∀ j, 0 ≤ πB j) (hsB : ∑ j, πB j = 1)
    (i0 : Fin KA) :
    let E := C(ℝ≥0, Fin KA × Fin KB → ℝ)
    let Y (u : ℝ≥0) (w : E) := w u
    let F := Filtration.natural Y (fun u => (ContinuousMap.measurable_eval u).stronglyMeasurable)
    ∃ K : Kernel (gameteSimplex KA KB) E,
      ∀ x0 : gameteSimplex KA KB,
        IsProbabilityMeasure (K x0) ∧
        (∀ᵐ w ∂K x0, w 0 = (x0 : Fin KA × Fin KB → ℝ)) ∧
        (∀ᵐ w ∂K x0, ∀ t : ℝ≥0, w t ∈ gameteSimplex KA KB) ∧
        (∀ f : MvPolynomial (Fin KA × Fin KB) ℝ,
          ∀ s t : ℝ≥0, s ≤ t →
          ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
          ∀ h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ,
            (∫ w, (eval (w t) f - eval (w s) f -
              ∫ u in (s : ℝ)..t, eval (w u.toNNReal)
                (twoLocusGenerator θA θB ρ πA πB i0 0 f)) *
                h (fun j => w (r j)) ∂K x0) = 0) ∧
        (∀ (s t : ℝ≥0), s ≤ t → ∀ f : (Fin KA × Fin KB → ℝ) → ℝ,
          Measurable f → (∃ B : ℝ, ∀ x, ‖f x‖ ≤ B) →
          (K x0)[(fun w => f (w t)) | F s] =ᵐ[K x0] fun w =>
            if hx : w s ∈ gameteSimplex KA KB then
              ∫ v, f (v (t - s)) ∂K ⟨w s, hx⟩
            else 0) := by
  obtain ⟨K, hK⟩ := locusBudget_condExp_pathLaw_kernel_exists hθA hθB hρ hπA hsA hπB hsB i0
  refine ⟨K, fun x0 => ⟨(hK x0).1, (hK x0).2.1, (hK x0).2.2.1, (hK x0).2.2.2.1, ?_⟩⟩
  intro s t hst f hf hfBound
  obtain ⟨B, hB⟩ := hfBound
  let G := Fin KA × Fin KB
  let E := C(ℝ≥0, G → ℝ)
  let hY (u : ℝ≥0) : StronglyMeasurable (fun w : E => w u) :=
    (ContinuousMap.measurable_eval u).stronglyMeasurable
  let F := Filtration.natural (fun u (w : E) => w u) hY
  let μ := K x0
  have : IsMarkovKernel K := ⟨fun x => (hK x).1⟩
  let enc : G → ℝ≥0 := fun g => ((Fintype.equivFin G g).val : ℝ≥0)
  have henc : Function.Injective enc := by
    intro g g' hgg
    apply (Fintype.equivFin G).injective
    apply Fin.ext
    change ((Fintype.equivFin G g).val : ℝ≥0) = ((Fintype.equivFin G g').val : ℝ≥0) at hgg
    exact_mod_cast hgg
  let I := Finset.univ.image enc
  let e : G ≃ I := Equiv.ofBijective
    (fun g => ⟨enc g, Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩⟩)
    ⟨fun _ _ h => henc (congrArg Subtype.val h), by
      intro j
      obtain ⟨g, _, hg⟩ := Finset.mem_image.mp j.property
      exact ⟨g, Subtype.ext hg⟩⟩
  let U := I → Set.Icc (0 : ℝ) 1
  let proj (x : G → ℝ) : U := fun j => Set.projIcc 0 1 zero_le_one (x (e.symm j))
  let read (q : U) : G → ℝ := fun g => (q (e g) : ℝ)
  have hprojm : Measurable proj :=
    Measurable.of_eval fun j => continuous_projIcc.measurable.comp (measurable_pi_apply (e.symm j))
  have hreadm : Measurable read :=
    Measurable.of_eval fun g => measurable_subtype_coe.comp (measurable_pi_apply (e g))
  have hread {x : G → ℝ} (hx : x ∈ gameteSimplex KA KB) : read (proj x) = x := by
    funext g
    have hg : x g ≤ 1 :=
      (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ g)).trans_eq hx.2
    dsimp only [read, proj]
    rw [Equiv.symm_apply_apply]
    exact congrArg Subtype.val (Set.projIcc_of_mem _ (show x g ∈ Set.Icc 0 1 from ⟨hx.1 g, hg⟩))
  let reset (x : G → ℝ) : gameteSimplex KA KB :=
    if hx : x ∈ gameteSimplex KA KB then ⟨x, hx⟩ else x0
  have hResetm : Measurable reset :=
    Measurable.dite (f := fun x : gameteSimplex KA KB => x) measurable_id
      (g := fun _ => x0) measurable_const isCompact_gameteSimplex.isClosed.measurableSet
  let Z (w : E) := reset (w s)
  have hZm : Measurable[F s] Z :=
    hResetm.comp (Filtration.stronglyAdapted_natural hY s).measurable
  let terminal (u : ℝ≥0) (w : E) := proj (w u)
  have hTerminal (u : ℝ≥0) : Measurable (terminal u) :=
    hprojm.comp (ContinuousMap.measurable_eval u)
  let κ := K.map (terminal (t - s))
  have : IsMarkovKernel κ := Kernel.IsMarkovKernel.map K (hTerminal (t - s))
  let φ (p : I → ℕ) (q : U) := ∏ j, (q j : ℝ) ^ p j
  have hφm (p : I → ℕ) : Measurable (φ p) :=
    (continuous_finsetProd _ fun j _ => (continuous_subtype_val.comp (continuous_apply j)).pow _)
      |>.measurable
  have hφb (p : I → ℕ) : ∃ C : ℝ, ∀ q, ‖φ p q‖ ≤ C := by
    refine ⟨1, fun q => ?_⟩
    have h₀ (j : I) : 0 ≤ (q j : ℝ) ^ p j := pow_nonneg (q j).property.1 _
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ => h₀ j)]
    exact Finset.prod_le_one₀ (fun j _ => h₀ j)
      (fun j _ => pow_le_one₀ (q j).property.1 (q j).property.2)
  have hpush (g : U → ℝ) (hg : Measurable g) (z : gameteSimplex KA KB) :
      (∫ q, g q ∂κ z) = ∫ w : E, g (proj (w (t - s))) ∂K z := by
    rw [show κ z = (K z).map (terminal (t - s)) from Kernel.map_apply _ (hTerminal _) _]
    exact integral_map (hTerminal _).aemeasurable hg.aestronglyMeasurable
  have hcond (p : I → ℕ) : μ[(fun w => φ p (terminal t w)) | F s] =ᵐ[μ]
      fun w => ∫ q, φ p q ∂κ (Z w) := by
    let ξ : Config KA KB := ⟨0, 0, fun i j => p (e (i, j))⟩
    let a : Option (LocusBudgetConfig KA KB ξ.nA ξ.nB) := some ⟨ξ, le_rfl, le_rfl⟩
    have hmatch {x : G → ℝ} (hx : x ∈ gameteSimplex KA KB) :
        φ p (proj x) = locusBudgetTest x a := by
      have hp (g : G) : (proj x (e g) : ℝ) = x g := congrFun (hread hx) g
      simp only [a, locusBudgetTest, sampleMonomial, partA, partB, partC, ξ,
        Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul, map_prod, map_pow, eval_X, φ]
      rw [← Fintype.prod_prod_type (f := fun g : G => x g ^ p (e g))]
      exact (Fintype.prod_equiv e (fun g => x g ^ p (e g))
        (fun j => (proj x j : ℝ) ^ p j) fun g => by rw [hp g]).symm
    refine (condExp_congr_ae ((hK x0).2.2.1.mono fun w hw => hmatch (hw t))).trans ?_
    refine ((hK x0).2.2.2.2 _ _ s t hst a).trans ?_
    filter_upwards [(hK x0).2.2.1] with w hw
    simp only [dite_eq_left (hw s), Z, reset]
    rw [hpush _ (hφm p)]
    apply integral_congr_ae
    exact ((hK ⟨w s, hw s⟩).2.2.1).mono fun v hv => (hmatch (hv (t - s))).symm
  have heq := Rhone.Probability.condExp_eq_kernel_of_determining (F.le s) (hTerminal t) hZm
    κ φ hφm hφb (fun _ _ _ _ => Rhone.Probability.cube_ext_of_monomial I) hcond
    (f ∘ read) (hf.comp hreadm) B (fun q => hB (read q))
  have hterm : (fun w : E => f (w t)) =ᵐ[μ] fun w => (f ∘ read) (terminal t w) :=
    (hK x0).2.2.1.mono fun w hw => congrArg f (hread (hw t)).symm
  refine (condExp_congr_ae hterm).trans (heq.trans ?_)
  filter_upwards [(hK x0).2.2.1] with w hw
  simp only [dite_eq_left (hw s), Z, reset]
  rw [hpush _ (hf.comp hreadm)]
  apply integral_congr_ae
  exact ((hK ⟨w s, hw s⟩).2.2.1).mono fun v hv => by simp [hread (hv (t - s))]

end Rhone.Coalescent
