module
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

/-! # Weak approximation by coupling -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set
open scoped NNReal

namespace Rhone.MarkovChain

theorem integral_lipschitz_approximation {Ω E : Type*} [MeasurableSpace Ω]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] (P : ProbabilityMeasure Ω)
    (X Y : Ω→E) (hX : Measurable X) (hY : Measurable Y)
    (f : E→ℝ) (L : ℝ≥0) (hL : LipschitzWith L f) (C : ℝ) (hC : ∀ x y, dist (f x) (f y)≤C)
    (δ : ℝ) (hδ : 0≤δ) :
    |(∫ z, f z ∂(P.map X : Measure E))-(∫ z, f z ∂(P.map Y : Measure E))| ≤
      (L:ℝ)*δ+C*(P : Measure Ω).real {w | δ<dist (X w) (Y w)} := by
  classical
  have hm (Z : Ω→E) (hZ : Measurable Z) : Measurable (f ∘ Z) := hL.continuous.measurable.comp hZ
  have hi (Z : Ω→E) (hZ : Measurable Z) : Integrable (f ∘ Z) (P : Measure Ω) := by
    have : Nonempty Ω := nonempty_of_isProbabilityMeasure (P : Measure Ω)
    obtain ⟨w⟩ := this
    apply Integrable.of_bound (hm Z hZ).aestronglyMeasurable (C+|f (Z w)|)
    apply Eventually.of_forall
    intro p
    rw [Real.norm_eq_abs]
    have h := hC (Z p) (Z w)
    rw [Real.dist_eq] at h
    calc
      |f (Z p)| = |(f (Z p)-f (Z w))+f (Z w)| := by ring_nf
      _ ≤ |f (Z p)-f (Z w)| + |f (Z w)| := abs_add_le _ _
      _ ≤ _ := by linarith
  let B := {w | δ<dist (X w) (Y w)}
  let A := toMeasurable (P : Measure Ω) B
  have hA : MeasurableSet A := measurableSet_toMeasurable _ _
  have hBA : B ⊆ A := subset_toMeasurable _ _
  change |(∫ z, f z ∂(Measure.map X (P : Measure Ω)))-
    (∫ z, f z ∂(Measure.map Y (P : Measure Ω)))| ≤ _
  rw [integral_map hX.aemeasurable hL.continuous.measurable.aestronglyMeasurable,
    integral_map hY.aemeasurable hL.continuous.measurable.aestronglyMeasurable]
  have hsub := integral_sub (hi X hX) (hi Y hY)
  change (∫ a, f (X a)-f (Y a) ∂(P : Measure Ω)) =
    (∫ a, f (X a) ∂(P : Measure Ω))-(∫ a, f (Y a) ∂(P : Measure Ω)) at hsub
  rw [← hsub]
  calc
    _ ≤ ∫ w, |f (X w)-f (Y w)| ∂(P : Measure Ω) := abs_integral_le_integral_abs
    _ ≤ ∫ w, (L:ℝ)*δ + A.indicator (fun _ => C) w ∂(P : Measure Ω) := by
      apply integral_mono ((hi X hX).sub (hi Y hY)).abs
        ((integrable_const _).add ((integrable_const C).indicator hA))
      intro w
      change |f (X w)-f (Y w)| ≤ (L:ℝ)*δ+A.indicator (fun _ => C) w
      by_cases hw : w∈A
      · have hh := hC (X w) (Y w)
        rw [Real.dist_eq] at hh
        simp only [Set.indicator_of_mem hw]
        nlinarith [show 0≤(L:ℝ)*δ by positivity]
      · have hdist : dist (X w) (Y w)≤δ := le_of_not_gt (fun h => hw (hBA h))
        have hh := hL.dist_le_mul (X w) (Y w)
        rw [Real.dist_eq] at hh
        simp only [Set.indicator_of_notMem hw,add_zero]
        exact hh.trans (mul_le_mul_of_nonneg_left hdist L.property)
    _ = _ := by
      rw [integral_add (integrable_const _) ((integrable_const C).indicator hA),integral_indicator hA]
      simp [smul_eq_mul,mul_comm,A,B,Measure.real]

theorem weak_of_coupled_approximations {E Ω : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] (Ωs : ℕ→Type*) [∀ n, MeasurableSpace (Ωs n)]
    (P : ProbabilityMeasure Ω) (Ps : ∀ n, ProbabilityMeasure (Ωs n))
    (X : Ω→E) (Xs : ∀ n, Ωs n→E) (hX : Measurable X) (hXs : ∀ n, Measurable (Xs n))
    (Y : ℕ→Ω→E) (Ys : ∀ _m n, Ωs n→E)
    (hY : ∀ m, Measurable (Y m)) (hYs : ∀ m n, Measurable (Ys m n))
    (hWeak : ∀ m, Tendsto (fun n => (Ps n).map (Ys m n)) atTop (𝓝 (P.map (Y m))))
    (hApprox : ∀ δ>0, ∀ η>0, ∃ m,
      (∀ᶠ n in atTop, (Ps n : Measure (Ωs n)).real {p | δ<dist (Xs n p) (Ys m n p)} ≤ η) ∧
      (P : Measure Ω).real {p | δ<dist (X p) (Y m p)} ≤ η) :
    Tendsto (fun n => (Ps n).map (Xs n)) atTop (𝓝 (P.map X)) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨C,hC⟩ ⟨L,hL⟩
  have hc : ∀ x y, dist (f x) (f y) ≤ |C| := fun x y => (hC x y).trans (le_abs_self _)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := (ε/6)/((L:ℝ)+1)
  let η := (ε/6)/(|C|+1)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hη : 0<η := by dsimp [η]; positivity
  obtain ⟨m,hm,hm'⟩ := hApprox δ hδ η hη
  have hrooms : (L:ℝ)*δ+|C| * η≤ε/3 := by
    have ha : (L:ℝ)*δ≤ε/6 := by
      dsimp [δ]
      rw [← mul_div_assoc]
      exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [L.property])
    have hb : |C| * η≤ε/6 := by
      dsimp [η]
      rw [← mul_div_assoc]
      exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [abs_nonneg C])
    linarith
  have htest := tendsto_iff_forall_lipschitz_integral_tendsto.mp (hWeak m) f ⟨_,hc⟩ ⟨_,hL⟩
  filter_upwards [hm, Metric.tendsto_nhds.mp htest (ε/3) (by positivity)] with n hn h2
  have h1 := integral_lipschitz_approximation (Ps n) (Xs n) (Ys m n) (hXs n) (hYs m n)
    f L hL |C| hc δ hδ.le
  have h3 := integral_lipschitz_approximation P X (Y m) hX (hY m) f L hL |C| hc δ hδ.le
  have h1' : _ ≤ ε/3 := h1.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hn (abs_nonneg C)) _).trans hrooms)
  have h3' : _ ≤ ε/3 := h3.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hm' (abs_nonneg C)) _).trans hrooms)
  rw [Real.dist_eq] at h2 ⊢
  have hb1 := abs_le.mp h1'
  have hb2 := abs_lt.mp h2
  have hb3 := abs_le.mp h3'
  exact abs_lt.mpr ⟨by linarith [hb1.1,hb2.1,hb3.2],by linarith [hb1.2,hb2.2,hb3.1]⟩

end Rhone.MarkovChain
