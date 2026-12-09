module

public import Rhone.Diffusion.WrightFisher.ClassicalPathLimit
public import Rhone.Diffusion.WrightFisher.Selection.GenicObservation
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

@[expose] public section
noncomputable section
namespace Rhone.Diffusion.IndependentDemesMutationLimit

open MeasureTheory Filter Topology MarkovChain
open scoped NNReal BoundedContinuousFunction

abbrev Path := C(ℝ≥0,ℝ)
abbrev Counts (N : ℕ) := ℕ → Fin (N+1)

def jointEvaluate {k : ℕ} (u : (Path × Path) × (Fin k → ℝ≥0)) : Fin k → ℝ × ℝ :=
  fun j => (u.1.1 (u.2 j), u.1.2 (u.2 j))

theorem continuous_jointEvaluate (k : ℕ) : Continuous (@jointEvaluate k) := by
  apply continuous_pi
  intro j
  have hd : Continuous fun u : (Path × Path) × (Fin k → ℝ≥0) => u.2 j :=
    (continuous_apply j).comp continuous_snd
  exact (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk hd)).prodMk
    (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk hd))

theorem map_eval_fixed_dates {k : ℕ} (Q : ProbabilityMeasure (Path × Path))
    (t : Fin k → ℝ≥0) :
    (Q.prod (diracProba t)).map jointEvaluate =
      Q.map (fun w => jointEvaluate (w,t)) := by
  apply Subtype.ext
  change (((Q : Measure (Path × Path)).prod (Measure.dirac t)).map jointEvaluate) =
    (Q : Measure (Path × Path)).map (fun w => jointEvaluate (w,t))
  rw [Measure.prod_dirac, Measure.map_map (continuous_jointEvaluate k).measurable measurable_prodMk_right]
  rfl

theorem product_interpolated_moving_fdd {k : ℕ}
    (Pₙ Qₙ : ℕ → ProbabilityMeasure Path) {P Q : ProbabilityMeasure Path}
    (hP : Tendsto Pₙ atTop (𝓝 P)) (hQ : Tendsto Qₙ atTop (𝓝 Q))
    (t : ℕ → Fin k → ℝ≥0) {u : Fin k → ℝ≥0} (ht : Tendsto t atTop (𝓝 u)) :
    Tendsto (fun N => ((Pₙ N).prod (Qₙ N)).map (fun w => jointEvaluate (w,t N)))
      atTop (𝓝 ((P.prod Q).map (fun w => jointEvaluate (w,u)))) := by
  have hp := (ProbabilityMeasure.continuous_prod.tendsto (P,Q)).comp (hP.prodMk_nhds hQ)
  have hd := (continuous_diracProba.tendsto u).comp ht
  have h := (ProbabilityMeasure.continuous_prod.tendsto (P.prod Q,diracProba u)).comp
    (hp.prodMk_nhds hd)
  have hM := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h
    (continuous_jointEvaluate k)
  simpa only [Function.comp_apply, map_eval_fixed_dates] using hM

theorem integer_generation_eval (N : ℕ) (hN : 0 < N) (ω : Counts N) (m : ℕ) :
    rescaledPath (N : ℝ) (fun j => wfGridShare (ω j)) ((m : ℝ≥0)/N) = wfGridShare (ω m) := by
  rw [rescaledPath_apply]
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h : (N : ℝ) * (((m : ℝ≥0)/N : ℝ≥0) : ℝ) = m := by
    simp only [NNReal.coe_div, NNReal.coe_natCast]
    field_simp
  rw [h, interpolate_natCast]

def physicalPairObservation {N k : ℕ}
    (m : Fin k → ℕ) (x : Counts N × Counts N) : Fin k → ℝ × ℝ :=
  fun j => (wfGridShare (x.1 (m j)), wfGridShare (x.2 (m j)))

theorem measurable_physicalPairObservation (N k : ℕ) (m : Fin k → ℕ) :
    Measurable (physicalPairObservation (N := N) m) := by
  apply measurable_pi_iff.2
  intro j
  have h : Measurable (@wfGridShare N) := Measurable.of_discrete
  exact (h.comp ((measurable_pi_apply (m j)).comp measurable_fst)).prodMk
    (h.comp ((measurable_pi_apply (m j)).comp measurable_snd))

def physicalPairLaw {N k : ℕ} (C D : FinChain (Fin (N+1)))
    (x y : Fin (N+1)) (m : Fin k → ℕ) : ProbabilityMeasure (Fin k → ℝ × ℝ) :=
  ProbabilityMeasure.map (ProbabilityMeasure.prod
    (⟨C.pathLaw x,inferInstance⟩ : ProbabilityMeasure (Counts N))
    (⟨D.pathLaw y,inferInstance⟩ : ProbabilityMeasure (Counts N))) (physicalPairObservation m)

theorem physicalPairLaw_eq_interpolation {N k : ℕ} (hN : 0 < N)
    (C D : FinChain (Fin (N+1))) (x y : Fin (N+1)) (m : Fin k → ℕ) :
    physicalPairLaw C D x y m =
      ((chainPathLaw C wfGridShare (N : ℝ) x).prod (chainPathLaw D wfGridShare (N : ℝ) y)).map
        (fun w => jointEvaluate (w,fun j => (m j : ℝ≥0)/N)) := by
  apply Subtype.ext
  let g (ω : Counts N) := rescaledPath (N : ℝ) (fun j => wfGridShare (ω j))
  let G (w : Path × Path) := jointEvaluate (w,fun j => (m j : ℝ≥0)/N)
  have hg : Measurable g := measurable_rescaledPath wfGridShare (N:ℝ)
  have hG : Measurable G := (continuous_jointEvaluate k).measurable.comp measurable_prodMk_right
  change ((C.pathLaw x).prod (D.pathLaw y)).map (physicalPairObservation m) =
    ((((C.pathLaw x).map g).prod ((D.pathLaw y).map g)).map G)
  rw [Measure.map_prod_map _ _ hg hg, Measure.map_map hG (hg.prodMap hg)]
  congr 1
  funext w j
  simp [G, jointEvaluate, physicalPairObservation, g, Prod.map, integer_generation_eval N hN]

theorem classicalMutation_path_limit
    {θ₀ θ₁ : ℝ} (hθ₀ : 0 ≤ θ₀) (hθ₁ : 0 ≤ θ₁) (i : ∀ N : ℕ, Fin (N+1))
    {x : ℝ} (hi : Tendsto (fun N => wfGridShare (i N)) atTop (𝓝 x)) :
    ∃ P : ProbabilityMeasure Path,
      IsWrightFisherSelectionMutationDiffusionLaw 0 θ₀ θ₁ x (P : Measure Path) ∧
        Tendsto (fun N => chainPathLaw (wfClassicalSMChain 0 θ₀ θ₁ N) wfGridShare (N:ℝ) (i N))
          atTop (𝓝 P) := by
  obtain ⟨μ,hμ,h⟩ := wfClassicalSMChain_pathLaw_converges 0 hθ₀ hθ₁ i hi
  let P : ProbabilityMeasure Path := ⟨μ,hμ.isProbabilityMeasure⟩
  refine ⟨P,hμ, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 ?_⟩
  intro F
  have hF := h F
  exact hF.congr (fun N => (integral_chainPathLaw _ _ _ _ F.continuous).symm)

theorem scaledFloor_tendsto (t : ℝ≥0) :
    Tendsto (fun N : ℕ => ((⌊(N : ℝ) * (t : ℝ)⌋₊ : ℕ) : ℝ≥0)/N) atTop (𝓝 t) := by
  apply NNReal.tendsto_coe.1
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (t : ℝ)) atTop (𝓝 (t : ℝ))).sub
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have h' : Tendsto (fun N : ℕ => (t:ℝ) - 1/(N:ℝ)) atTop (𝓝 (t:ℝ)) := by
    simpa using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h' tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNr : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [NNReal.coe_div, NNReal.coe_natCast]
    apply (le_div_iff₀ hNr).2
    have hlt := Nat.lt_floor_add_one ((N : ℝ)*(t:ℝ))
    have he : ((t:ℝ) - 1/(N:ℝ))*(N:ℝ) = (N:ℝ)*(t:ℝ)-1 := by
      field_simp
    rw [he]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNr : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [NNReal.coe_div, NNReal.coe_natCast]
    apply (div_le_iff₀ hNr).2
    simpa [mul_comm] using Nat.floor_le (mul_nonneg hNr.le t.property)

theorem independent_mutation_raw_fdd
    {θ₀ θ₁ η₀ η₁ : ℝ} (hθ₀ : 0 ≤ θ₀) (hθ₁ : 0 ≤ θ₁)
    (hη₀ : 0 ≤ η₀) (hη₁ : 0 ≤ η₁)
    (i j : ∀ N : ℕ, Fin (N+1)) {x y : ℝ}
    (hi : Tendsto (fun N => wfGridShare (i N)) atTop (𝓝 x))
    (hj : Tendsto (fun N => wfGridShare (j N)) atTop (𝓝 y)) :
    ∃ P Q : ProbabilityMeasure Path,
      IsWrightFisherSelectionMutationDiffusionLaw 0 θ₀ θ₁ x (P : Measure Path) ∧
      IsWrightFisherSelectionMutationDiffusionLaw 0 η₀ η₁ y (Q : Measure Path) ∧
      ∀ (k : ℕ) (m : ℕ → Fin k → ℕ) (u : Fin k → ℝ≥0),
        (∀ a, Tendsto (fun N => ((m N a : ℕ) : ℝ≥0)/N) atTop (𝓝 (u a))) →
        Tendsto (fun N => physicalPairLaw (wfClassicalSMChain 0 θ₀ θ₁ N)
          (wfClassicalSMChain 0 η₀ η₁ N) (i N) (j N) (m N)) atTop
          (𝓝 ((P.prod Q).map (fun w => jointEvaluate (w,u)))) := by
  obtain ⟨P,hP,hPlim⟩ := classicalMutation_path_limit hθ₀ hθ₁ i hi
  obtain ⟨Q,hQ,hQlim⟩ := classicalMutation_path_limit hη₀ hη₁ j hj
  refine ⟨P,Q,hP,hQ,fun k m u hm => ?_⟩
  let t (N : ℕ) (a : Fin k) : ℝ≥0 := ((m N a : ℕ) : ℝ≥0)/N
  have ht : Tendsto t atTop (𝓝 u) := tendsto_pi_nhds.2 hm
  have h := product_interpolated_moving_fdd _ _ hPlim hQlim t ht
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (physicalPairLaw_eq_interpolation (by omega) _ _ _ _ _).symm

theorem independent_mutation_fixed_fdd
    {θ₀ θ₁ η₀ η₁ : ℝ} (hθ₀ : 0 ≤ θ₀) (hθ₁ : 0 ≤ θ₁)
    (hη₀ : 0 ≤ η₀) (hη₁ : 0 ≤ η₁)
    (i j : ∀ N : ℕ, Fin (N+1)) {x y : ℝ}
    (hi : Tendsto (fun N => wfGridShare (i N)) atTop (𝓝 x))
    (hj : Tendsto (fun N => wfGridShare (j N)) atTop (𝓝 y)) :
    ∃ P Q : ProbabilityMeasure Path,
      IsWrightFisherSelectionMutationDiffusionLaw 0 θ₀ θ₁ x (P : Measure Path) ∧
      IsWrightFisherSelectionMutationDiffusionLaw 0 η₀ η₁ y (Q : Measure Path) ∧
      ∀ (k : ℕ) (u : Fin k → ℝ≥0),
        Tendsto (fun N => physicalPairLaw (wfClassicalSMChain 0 θ₀ θ₁ N)
          (wfClassicalSMChain 0 η₀ η₁ N) (i N) (j N)
          (fun a => ⌊(N : ℝ) * (u a : ℝ)⌋₊)) atTop
          (𝓝 ((P.prod Q).map (fun w => jointEvaluate (w,u)))) := by
  obtain ⟨P,Q,hP,hQ,h⟩ := independent_mutation_raw_fdd hθ₀ hθ₁ hη₀ hη₁ i j hi hj
  exact ⟨P,Q,hP,hQ,fun k u => h k _ u (fun a => scaledFloor_tendsto (u a))⟩

end Rhone.Diffusion.IndependentDemesMutationLimit
