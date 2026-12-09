/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.MoranFiniteTypeMutationChain
public import Rhone.Diffusion.Polynomial.SimplexPolynomialDriftUniqueness
public import Rhone.Diffusion.VectorChainLimit
public import Rhone.Diffusion.PathSpace.HalfLineNeutralWeakLimit
public import Rhone.MarkovChain.PathProduct
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Full path-law convergence in C(ℝ≥0, G → ℝ) of Moran chains to (Kingman, B)-Fleming–Viot diffusion

Source: birkner_blath_mohle_steinrucken_tams2009, Cor. 1.2, p. 6. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory MvPolynomial Filter Topology Set MarkovChain Probability Finset
open scoped NNReal BoundedContinuousFunction

private def fvDoubleTime {G : Type*} (w : C(ℝ≥0, G → ℝ)) : C(ℝ≥0, G → ℝ) :=
  w.comp ⟨fun t : ℝ≥0 => (2 : ℝ≥0) * t, continuous_const.mul continuous_id⟩

private noncomputable def fvHalfTime {G : Type*} (w : C(ℝ≥0, G → ℝ)) : C(ℝ≥0, G → ℝ) :=
  w.comp ⟨fun t : ℝ≥0 => (1 / 2 : ℝ≥0) * t, continuous_const.mul continuous_id⟩

private theorem continuous_fvDoubleTime {G : Type*} : Continuous (fvDoubleTime (G := G)) :=
  ContinuousMap.continuous_precomp _

private theorem continuous_fvHalfTime {G : Type*} : Continuous (fvHalfTime (G := G)) :=
  ContinuousMap.continuous_precomp _

private theorem fvHalfTime_fvDoubleTime {G : Type*} (w : C(ℝ≥0, G → ℝ)) :
    fvHalfTime (fvDoubleTime w) = w := by
  ext t g
  change w ((2 : ℝ≥0) * ((1 / 2 : ℝ≥0) * t)) g = w t g
  have h : (2 : ℝ≥0) * ((1 / 2 : ℝ≥0) * t) = t := by
    apply NNReal.eq; push_cast; ring
  rw [h]

section MartingaleProblem

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- Source: birkner_blath_mohle_steinrucken_tams2009, Cor. 1.2, p. 6. -/
structure IsFiniteTypeKingmanFVLaw (B : Matrix G G ℝ) (x0 : typeSimplex G)
    (P : Measure C(ℝ≥0, G → ℝ)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  initial : P.map (fun w : C(ℝ≥0, G → ℝ) => w 0) = Measure.dirac x0.val
  mem : ∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ typeSimplex G
  martingale : ∀ f : MvPolynomial G ℝ, ∀ s t : ℝ≥0, s ≤ t →
    ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
    ∀ h : (Fin k → G → ℝ) →ᵇ ℝ,
      ∫ w, (eval (w t) f - eval (w s) f -
          ∫ u in (s : ℝ)..t, eval (w u.toNNReal) (kingmanFVOp B f)) *
        h (fun j => w (r j)) ∂P = 0

/-- Source: birkner_blath_mohle_steinrucken_tams2009, Cor. 1.2, p. 6. -/
theorem IsFiniteTypeKingmanFVLaw.unique {B : Matrix G G ℝ} {x0 : typeSimplex G}
    {P Q : Measure C(ℝ≥0, G → ℝ)}
    (hP : IsFiniteTypeKingmanFVLaw B x0 P) (hQ : IsFiniteTypeKingmanFVLaw B x0 Q) :
    P = Q := by
  let b : G → MvPolynomial G ℝ := fun g => C (2 : ℝ) * mutDriftPoly B g
  have htr : ∀ {R : Measure C(ℝ≥0, G → ℝ)}, IsFiniteTypeKingmanFVLaw B x0 R →
      IsProbabilityMeasure (R.map fvDoubleTime) ∧
      (∀ᵐ w ∂(R.map fvDoubleTime), ∀ t : ℝ≥0, (∀ i, 0 ≤ w t i) ∧ ∑ i, w t i = 1) ∧
      (∀ f : MvPolynomial G ℝ, ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → G → ℝ) →ᵇ ℝ,
          ∫ w, (eval (w t) f - eval (w s) f -
              ∫ u in (s : ℝ)..t, eval (w u.toNNReal) (simplexDiffusionOp b f)) *
            h (fun j => w (r j)) ∂(R.map fvDoubleTime) = 0) := by
    intro R hR
    have hc : Measurable (fvDoubleTime (G := G)) := continuous_fvDoubleTime.measurable
    have := hR.isProbabilityMeasure
    refine ⟨(Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr hR.isProbabilityMeasure,
      ?_, ?_⟩
    · have hm : MeasurableSet {w : C(ℝ≥0, G → ℝ) | ∀ t : ℝ≥0, w t ∈ typeSimplex G} := by
        have he : {w : C(ℝ≥0, G → ℝ) | ∀ t : ℝ≥0, w t ∈ typeSimplex G} =
            ⋂ t : ℝ≥0, (fun w : C(ℝ≥0, G → ℝ) => w t) ⁻¹' typeSimplex G := by
          ext w; simp
        rw [he]
        exact (isClosed_iInter fun t : ℝ≥0 =>
          isCompact_typeSimplex.isClosed.preimage (continuous_eval_const t)).measurableSet
      apply (ae_map_iff hc.aemeasurable hm).2
      filter_upwards [hR.mem] with w hw
      exact fun t => hw ((2 : ℝ≥0) * t)
    · intro f s t hst k r hr h
      have hmeas_int : Measurable fun w : C(ℝ≥0, G → ℝ) =>
          (eval (w t) f - eval (w s) f -
            ∫ u in (s : ℝ)..t, eval (w u.toNNReal) (simplexDiffusionOp b f)) *
            h (fun j => w (r j)) := by
        have hcont_I : Continuous fun w : C(ℝ≥0, G → ℝ) =>
            ∫ u in (s : ℝ)..t, eval (w u.toNNReal) (simplexDiffusionOp b f) := by
          refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
          exact (MvPolynomial.continuous_eval _).comp
            (continuous_eval.comp
              (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
        exact (((((MvPolynomial.continuous_eval f).comp (continuous_eval_const t)).sub
          ((MvPolynomial.continuous_eval f).comp (continuous_eval_const s))).sub hcont_I).mul
          (h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j)))).measurable
      rw [integral_map hc.aemeasurable hmeas_int.aestronglyMeasurable]
      have heq : ∀ w : C(ℝ≥0, G → ℝ),
          ∫ u in (s : ℝ)..t, eval ((fvDoubleTime w) u.toNNReal) (simplexDiffusionOp b f) =
          ∫ v in (((2 : ℝ≥0) * s : ℝ≥0) : ℝ)..(((2 : ℝ≥0) * t : ℝ≥0) : ℝ),
            eval (w v.toNNReal) (kingmanFVOp B f) := by
        intro w
        have hcomp : ∀ u : ℝ, eval ((fvDoubleTime w) u.toNNReal) (simplexDiffusionOp b f) =
            (2 : ℝ) * eval (w (2 * u).toNNReal) (kingmanFVOp B f) := by
          intro u
          have hnn : (2 : ℝ≥0) * u.toNNReal = (2 * u).toNNReal := by
            rw [Real.toNNReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
            simp
          change eval (w ((2 : ℝ≥0) * u.toNNReal)) (simplexDiffusionOp b f) = _
          rw [hnn, kingmanFVOp, map_mul, eval_C]
          dsimp only [b]
          ring
        simp_rw [hcomp, intervalIntegral.integral_const_mul]
        have hsub := intervalIntegral.smul_integral_comp_mul_left
          (fun v : ℝ => eval (w v.toNNReal) (kingmanFVOp B f))
          (a := (s : ℝ)) (b := (t : ℝ)) (2 : ℝ)
        rw [smul_eq_mul] at hsub
        simpa [NNReal.coe_mul] using hsub
      simp_rw [heq]
      have hr2 : ∀ j, (2 : ℝ≥0) * r j ≤ (2 : ℝ≥0) * s := fun j =>
        mul_le_mul_of_nonneg_left (hr j) zero_le
      exact hR.martingale f ((2 : ℝ≥0) * s) ((2 : ℝ≥0) * t)
        (mul_le_mul_of_nonneg_left hst zero_le) k (fun j => (2 : ℝ≥0) * r j) hr2 h
  have hInit : (P.map fvDoubleTime).map (fun w : C(ℝ≥0, G → ℝ) => w 0) =
      (Q.map fvDoubleTime).map (fun w : C(ℝ≥0, G → ℝ) => w 0) := by
    have h0 : (fun w : C(ℝ≥0, G → ℝ) => w 0) ∘ fvDoubleTime = fun w => w 0 := by
      funext w; change w ((2 : ℝ≥0) * 0) = w 0; rw [mul_zero]
    rw [Measure.map_map (continuous_eval_const 0).measurable continuous_fvDoubleTime.measurable,
      Measure.map_map (continuous_eval_const 0).measurable continuous_fvDoubleTime.measurable,
      h0, hP.initial, hQ.initial]
  have hEq := simplexDiffusion_polynomialDrift_unique b (htr hP) (htr hQ) hInit
  have hback := congrArg (Measure.map fvHalfTime) hEq
  rw [Measure.map_map continuous_fvHalfTime.measurable continuous_fvDoubleTime.measurable,
    Measure.map_map continuous_fvHalfTime.measurable continuous_fvDoubleTime.measurable] at hback
  have hid : (fvHalfTime (G := G)) ∘ fvDoubleTime = id := funext fvHalfTime_fvDoubleTime
  simpa only [hid, Measure.map_id] using hback

end MartingaleProblem

section PathLimit

variable {G : Type*} [Fintype G] [DecidableEq G]

theorem moranTypeMut_drift_le (B : Matrix G G ℝ)
    (hB_off : ∀ a b, a ≠ b → 0 ≤ B a b) (hB_row : ∀ a, ∑ b, B a b = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (v : Fin (n + typeMutOffset B) → G) (g : G),
      |(moranTypeMutChain B hB_off hB_row n).expect
          (fun w => typeFreq (n + typeMutOffset B) w g) v -
        typeFreq (n + typeMutOffset B) v g| ≤
        C / (((n + typeMutOffset B : ℕ) : ℝ) ^ 2 / 2) := by
  let Bmax : ℝ := ∑ a : G, ∑ h : G, |B a h|
  have hBmax : 0 ≤ Bmax := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨Bmax, hBmax, fun n v g => ?_⟩
  let M := n + typeMutOffset B
  have hM : 0 < M := typeMutOffset_pos B n
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM0 : (M : ℝ) ≠ 0 := hMp.ne'
  have hexp : (moranTypeMutChain B hB_off hB_row n).expect (fun w => typeFreq M w g) v -
      typeFreq M v g = (2 / (M : ℝ) ^ 2) * ∑ a : G, typeFreq M v a * B a g := by
    rw [moranTypeMutChain_expect]
    change (∑ d : Fin M, ∑ p : Fin M, ∑ c : G,
        (1 / (M : ℝ) ^ 2) * typeMutProb B M (v p) c * typeFreq M (Function.update v d c) g) -
      typeFreq M v g = _
    have hupd : ∀ d : Fin M, ∀ c : G,
        typeFreq M (Function.update v d c) g =
          typeFreq M v g + ((if g = c then (1 : ℝ) else 0) -
            (if g = v d then 1 else 0)) / (M : ℝ) := by
      intro d c
      rw [typeFreq_update hM v d c]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply]
      ring
    simp_rw [hupd, mul_add, Finset.sum_add_distrib]
    have hconst : ∑ d : Fin M, ∑ p : Fin M, ∑ c : G,
        (1 / (M : ℝ) ^ 2) * typeMutProb B M (v p) c * typeFreq M v g = typeFreq M v g := by
      have h1 : ∀ p : Fin M, ∑ c : G,
          (1 / (M : ℝ) ^ 2) * typeMutProb B M (v p) c * typeFreq M v g =
          (1 / (M : ℝ) ^ 2) * typeFreq M v g := by
        intro p
        rw [← Finset.sum_mul, ← Finset.mul_sum, typeMutProb_sum B hB_row M (v p), mul_one]
      simp_rw [h1, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, show (M : ℝ) * (M : ℝ) * (1 / (M : ℝ) ^ 2) =
          (M : ℝ) ^ 2 / (M : ℝ) ^ 2 by ring, div_self (pow_ne_zero 2 hM0), one_mul]
    rw [hconst, add_sub_cancel_left]
    have hpart : ∀ F' : G → ℝ,
        (∑ d : Fin M, F' (v d)) = (M : ℝ) * ∑ a : G, typeFreq M v a * F' a := by
      intro F'
      have hp : ∑ d : Fin M, F' (v d) =
          ∑ a : G, ∑ d ∈ univ.filter (fun i : Fin M => v i = a), F' (v d) := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext i; simp
        · intro g1 _ g2 _ hne
          exact Finset.disjoint_filter.2 fun i _ h1 h2 => hne (h1.symm.trans h2)
      rw [hp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hc : ∑ d ∈ univ.filter (fun i : Fin M => v i = a), F' (v d) =
          ∑ _d ∈ univ.filter (fun i : Fin M => v i = a), F' a :=
        Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.1 hd).2]
      rw [hc, Finset.sum_const, nsmul_eq_mul]
      unfold typeFreq
      rw [← mul_assoc, mul_div_cancel₀ _ hM0]
    have hmut_c : ∀ p : Fin M,
        ∑ c : G, typeMutProb B M (v p) c * (if g = c then (1 : ℝ) else 0) =
          typeMutProb B M (v p) g := by
      intro p
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hsum1 : ∑ d : Fin M, ∑ p : Fin M, ∑ c : G,
        (1 / (M : ℝ) ^ 2) * typeMutProb B M (v p) c *
          (((if g = c then (1 : ℝ) else 0) - (if g = v d then 1 else 0)) / (M : ℝ)) =
        (1 / (M : ℝ) ^ 3) * ∑ d : Fin M, ∑ p : Fin M,
          (typeMutProb B M (v p) g - (if g = v d then 1 else 0)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hs : ∑ c : G, (1 / (M : ℝ) ^ 2) * typeMutProb B M (v p) c *
          (((if g = c then (1 : ℝ) else 0) - (if g = v d then 1 else 0)) / (M : ℝ)) =
          (1 / (M : ℝ) ^ 3) * ((∑ c : G, typeMutProb B M (v p) c * (if g = c then 1 else 0)) -
            (∑ c : G, typeMutProb B M (v p) c) * (if g = v d then 1 else 0)) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
      rw [hs, hmut_c p, typeMutProb_sum B hB_row M (v p), one_mul]
    rw [hsum1]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, hpart (fun a => typeMutProb B M a g),
      hpart (fun a => if g = a then (1 : ℝ) else 0)]
    have hdg : ∑ a : G, typeFreq M v a * (if g = a then (1 : ℝ) else 0) = typeFreq M v g := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hmg : ∑ a : G, typeFreq M v a * typeMutProb B M a g =
        typeFreq M v g + (2 / (M : ℝ)) * ∑ a : G, typeFreq M v a * B a g := by
      simp only [typeMutProb, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hdg, hmg]
    field_simp; ring
  change |(moranTypeMutChain B hB_off hB_row n).expect (fun w => typeFreq M w g) v -
      typeFreq M v g| ≤ Bmax / ((M : ℝ) ^ 2 / 2)
  rw [hexp, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / (M : ℝ) ^ 2)]
  have hx := typeFreq_mem_typeSimplex hM v
  have hsum_le : |∑ a : G, typeFreq M v a * B a g| ≤ Bmax := by
    calc |∑ a : G, typeFreq M v a * B a g|
        ≤ ∑ a : G, |typeFreq M v a * B a g| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : G, |B a g| := Finset.sum_le_sum fun a _ => by
          rw [abs_mul, abs_of_nonneg (hx.1 a)]
          have ha1 : typeFreq M v a ≤ 1 :=
            (Finset.single_le_sum (f := fun j => typeFreq M v j) (fun j _ => hx.1 j)
              (Finset.mem_univ a)).trans_eq hx.2
          exact mul_le_of_le_one_left (abs_nonneg _) ha1
      _ ≤ Bmax := Finset.sum_le_sum fun a _ =>
          Finset.single_le_sum (f := fun h => |B a h|) (fun h _ => abs_nonneg _) (Finset.mem_univ g)
  have hdiv : 2 / (M : ℝ) ^ 2 * Bmax = Bmax / ((M : ℝ) ^ 2 / 2) := by
    rw [div_div_eq_mul_div, div_mul_eq_mul_div, mul_comm 2 Bmax]
  rw [← hdiv]
  exact mul_le_mul_of_nonneg_left hsum_le (by positivity)

local instance moranTypeMutStateMeas {M : ℕ} : MeasurableSpace (Fin M → G) := ⊤
local instance moranTypeMutStateDisc {M : ℕ} : DiscreteMeasurableSpace (Fin M → G) :=
  ⟨fun _ => trivial⟩

noncomputable def moranTypeMutPathLaw (B : Matrix G G ℝ)
    (hB_off : ∀ a b, a ≠ b → 0 ≤ B a b) (hB_row : ∀ a, ∑ b, B a b = 0)
    (n : ℕ) (z : Fin (n + typeMutOffset B) → G) :
    ProbabilityMeasure C(ℝ≥0, G → ℝ) :=
  vecLaw (moranTypeMutChain B hB_off hB_row n) (typeFreq (n + typeMutOffset B))
    (((n + typeMutOffset B : ℕ) : ℝ) ^ 2 / 2)
    (π := fun w => if w = z then 1 else 0)
    (fun w => by split_ifs <;> norm_num)
    (Fintype.sum_ite_eq' z (fun _ => (1 : ℝ)))

/-- Source: birkner_blath_mohle_steinrucken_tams2009, Cor. 1.2, p. 6. -/
theorem moranTypeMutChain_pathLaw_tendsto_kingmanFV (B : Matrix G G ℝ)
    (hB_off : ∀ a b, a ≠ b → 0 ≤ B a b) (hB_row : ∀ a, ∑ b, B a b = 0)
    (z : ∀ n : ℕ, Fin (n + typeMutOffset B) → G) (x0 : typeSimplex G)
    (hx : Tendsto (fun n => typeFreq (n + typeMutOffset B) (z n)) atTop (𝓝 x0.val)) :
    ∃! P : ProbabilityMeasure C(ℝ≥0, G → ℝ),
      IsFiniteTypeKingmanFVLaw B x0 (P : Measure C(ℝ≥0, G → ℝ)) ∧
      Tendsto (fun n => moranTypeMutPathLaw B hB_off hB_row n (z n)) atTop (𝓝 P) := by
  let E := C(ℝ≥0, G → ℝ)
  let K := typeSimplex G
  let M : ℕ → ℕ := fun n => n + typeMutOffset B
  let Cn := fun n => moranTypeMutChain B hB_off hB_row n
  let Y : ∀ n, (Fin (M n) → G) → G → ℝ := fun n => typeFreq (M n)
  let tau : ℕ → ℝ := fun n => (M n : ℝ) ^ 2 / 2
  let delta : ℕ → ℝ := fun n => 1 / (M n : ℝ)
  let e : ℕ → ℝ := fun n => 1 / (2 * (M n : ℝ) ^ 2)
  let pi : ∀ n, (Fin (M n) → G) → ℝ := fun n v => if v = z n then 1 else 0
  have hpi0 : ∀ n v, 0 ≤ pi n v := fun n v => by dsimp [pi]; split_ifs <;> norm_num
  have hpi1 : ∀ n, ∑ v, pi n v = 1 := fun n => Fintype.sum_ite_eq' (z n) (fun _ => (1 : ℝ))
  let mu : ℕ → ProbabilityMeasure E := fun n => moranTypeMutPathLaw B hB_off hB_row n (z n)
  have hM (n : ℕ) : 0 < M n := typeMutOffset_pos B n
  have hMt : Tendsto (fun n => (M n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat _)
  have hTau : Tendsto tau atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hMt).atTop_div_const
      (by norm_num : (0 : ℝ) < 2)
  have hDelta : Tendsto delta atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat _)
  have he : Tendsto e atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hMt).const_mul_atTop
        (by norm_num : (0 : ℝ) < 2))
  have hYK : ∀ n v, Y n v ∈ K := fun n v => typeFreq_mem_typeSimplex (hM n) v
  have hKcube : K ⊆ cube G := by
    intro v hv g _
    exact ⟨hv.1 g,
      (Finset.single_le_sum (f := fun j => v j) (fun j _ => hv.1 j)
        (Finset.mem_univ g)).trans_eq hv.2⟩
  have hYcube : ∀ n v, Y n v ∈ cube G := fun n v => hKcube (hYK n v)
  have hKconv : Convex ℝ K := convex_typeSimplex
  have hKclosed : IsClosed K := isCompact_typeSimplex.isClosed
  have hstep (n : ℕ) (v w : Fin (M n) → G) (h : (Cn n).P v w ≠ 0) (g : G) :
      |Y n w g - Y n v g| ≤ delta n :=
    moranTypeMutChain_step_le B hB_off hB_row n h g
  have hStep : ∀ᶠ n in atTop, ∀ v w, (Cn n).P v w ≠ 0 → dist (Y n w) (Y n v) ≤ delta n := by
    refine Eventually.of_forall fun n v w hv => ?_
    apply (dist_pi_le_iff (by dsimp [delta]; positivity)).mpr
    intro g
    simpa only [Real.dist_eq] using hstep n v w hv g
  obtain ⟨c0, _, hc0⟩ := moranTypeMut_drift_le B hB_off hB_row
  let c := max c0 (1 / 2)
  have hBeta : ∀ g : G, ∀ᶠ n in atTop, ∀ v,
      |(Cn n).expect (fun w => Y n w g) v - Y n v g| ≤ c / tau n := fun g =>
    Eventually.of_forall fun n v =>
      (hc0 n v g).trans (div_le_div_of_nonneg_right (le_max_left c0 (1 / 2))
        (by positivity))
  have hMoment (n : ℕ) (v : Fin (M n) → G) (g : G) (p : ℕ) :
      (Cn n).expect (fun w => (Y n w g - Y n v g) ^ p) v ≤ delta n ^ p :=
    expect_pow_le_of_step (Cn n) (fun w => Y n w g) v (fun w hw => hstep n v w hw g) p
  have hSecond : ∀ g : G, ∀ᶠ n in atTop, ∀ v,
      (Cn n).expect (fun w => (Y n w g - Y n v g) ^ 2) v ≤ c / tau n := fun g =>
    Eventually.of_forall fun n v => by
      refine (hMoment n v g 2).trans ?_
      have hMp : (0 : ℝ) < M n := Nat.cast_pos.mpr (hM n)
      have heq : delta n ^ 2 = (1 / 2 : ℝ) / tau n := by
        dsimp only [delta, tau]
        rw [div_pow, div_eq_div_iff (by positivity) (by positivity)]
        ring
      rw [heq]
      exact div_le_div_of_nonneg_right (le_max_right c0 (1 / 2)) (by dsimp only [tau]; positivity)
  have hFourth : ∀ g : G, ∀ᶠ n in atTop, ∀ v,
      (Cn n).expect (fun w => (Y n w g - Y n v g) ^ 4) v ≤ e n / tau n := fun g =>
    Eventually.of_forall fun n v => by
      refine (hMoment n v g 4).trans (le_of_eq ?_)
      have hMp : (0 : ℝ) < M n := Nat.cast_pos.mpr (hM n)
      dsimp only [delta, e, tau]
      rw [div_pow, div_div, div_eq_div_iff (by positivity) (by positivity)]
      ring
  have hTight := isTightMeasureSet_vecLaw Cn Y tau hpi0 hpi1 hYcube hTau c e
    hBeta hSecond hFourth he
  have hCompact : IsCompact (closure (range mu)) :=
    isCompact_closure_of_isTightMeasureSet hTight
  have hSubseqLaw : ∀ (Q : ProbabilityMeasure E) (psi : ℕ → ℕ),
      Tendsto psi atTop atTop → Tendsto (fun n => mu (psi n)) atTop (𝓝 Q) →
      IsFiniteTypeKingmanFVLaw B x0 (Q : Measure E) := by
    intro Q psi hPsi hWeak
    have hQ : MapClusterPt Q atTop mu := (hWeak.mapClusterPt).of_comp hPsi
    have hIntegral (n : ℕ) (Phi : E →ᵇ ℝ) :
        (∫ w, Phi w ∂(mu n : Measure E)) =
          ∫ a, Phi (vecPath (tau n) fun k => Y n (a k)) ∂(Cn n).pathLaw (z n) := by
      dsimp only [mu, moranTypeMutPathLaw]
      rw [integral_vecLaw]
      simp [tau, Y, M, Cn]
    let EK : Set E := {w | ∀ t : ℝ≥0, w t ∈ K}
    have hEK : IsClosed EK := by
      have hSet : EK = ⋂ t : ℝ≥0, {w : E | w t ∈ K} := by ext w; simp [EK]
      rw [hSet]
      exact isClosed_iInter fun t => hKclosed.preimage (continuous_eval_const t)
    have hFiniteMass (n : ℕ) : (mu n : Measure E) EK = 1 := by
      change ((mixLaw (Cn n) (pi n)).map
        (fun a => vecPath (tau n) fun k => Y n (a k))) EK = 1
      rw [Measure.map_apply (measurable_vecPath (Y n) (tau n)) hEK.measurableSet]
      have hpre : (fun a : ℕ → Fin (M n) → G =>
          vecPath (tau n) fun k => Y n (a k)) ⁻¹' EK = Set.univ := by
        apply Set.eq_univ_of_forall
        intro a t
        exact vint_mem hKconv (fun k => hYK n (a k)) _
      rw [hpre]
      have := isProbabilityMeasure_mixLaw (Cn n) (hpi0 n) (hpi1 n)
      exact measure_univ
    have hMass : (Q : Measure E) EK = 1 := by
      have hp := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hWeak hEK
      have hconst : (atTop.limsup fun n => (mu (psi n) : Measure E) EK) = 1 := by
        simp only [hFiniteMass]
        exact limsup_const 1
      rw [hconst] at hp
      exact one_le_prob_iff.mp hp
    have hSupport : ∀ᵐ w ∂(Q : Measure E), ∀ t : ℝ≥0, w t ∈ K :=
      (mem_ae_iff_prob_eq_one hEK.measurableSet).mpr hMass
    have hInitialFinite (n : ℕ) : (mu n).map (fun w : E => w 0) = diracProba (Y n (z n)) := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      have hMix : mixLaw (Cn n) (pi n) = (Cn n).pathLaw (z n) := by
        unfold mixLaw
        convert Fintype.sum_ite_eq' (z n) (fun v => (Cn n).pathLaw v) using 1
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv : v = z n <;> simp [pi, hv]
      change (((mixLaw (Cn n) (pi n)).map
        (fun a => vecPath (tau n) fun k => Y n (a k))).map (fun w : E => w 0)) = _
      rw [hMix, Measure.map_map (continuous_eval_const 0).measurable
        (measurable_vecPath (Y n) (tau n))]
      have hae : (fun a => (vecPath (tau n) fun k => Y n (a k)) 0) =ᵐ[(Cn n).pathLaw (z n)]
          fun _ => Y n (z n) := by
        filter_upwards [(Cn n).ae_eval_zero (z n)] with a ha
        ext g
        simp only [vecPath_apply, vint, NNReal.coe_zero, mul_zero,
          interpolate_of_nonpos _ le_rfl, ha]
      change ((Cn n).pathLaw (z n)).map
        (fun a => (vecPath (tau n) fun k => Y n (a k)) 0) = _
      rw [Measure.map_congr hae, Measure.map_const]
      simp [diracProba]
    have hPush := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (fun n => mu (psi n)) Q hWeak (continuous_eval_const (0 : ℝ≥0))
    have hDirac : Tendsto (fun n => (mu (psi n)).map (fun w : E => w 0)) atTop
        (𝓝 (diracProba x0.val)) := by
      simp_rw [hInitialFinite]
      exact (continuous_diracProba.tendsto _).comp (hx.comp hPsi)
    have hInitial : (Q : Measure E).map (fun w : E => w 0) = Measure.dirac x0.val := by
      have hEq := congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hPush hDirac)
      rw [ProbabilityMeasure.toMeasure_map] at hEq
      simpa [diracProba] using hEq
    refine ⟨inferInstance, hInitial, hSupport, ?_⟩
    intro f s t hst k r hr h
    let AF : (G → ℝ) → ℝ := fun v => eval v (kingmanFVOp B f)
    have hF : Continuous (fun v : G → ℝ => eval v f) := MvPolynomial.continuous_eval f
    have hAF : Continuous AF := MvPolynomial.continuous_eval _
    have hGen : ∀ epsilon > 0, ∀ᶠ n in atTop, ∀ v,
        |tau n * ((Cn n).expect ((fun v => eval v f) ∘ Y n) v - eval (Y n v) f) -
          AF (Y n v)| ≤ epsilon := by
      intro epsilon hEpsilon
      obtain ⟨C0, hC0⟩ := exists_moranTypeMut_generator_le B hB_off hB_row f
      have hVan : Tendsto (fun n => C0 / (M n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hMt
      filter_upwards [hVan.eventually (gt_mem_nhds hEpsilon)] with n hn v
      exact (hC0 n v).trans hn.le
    have hZero : Tendsto (fun n => ∫ w, vecTestBCF hF hAF s t r h w
        ∂(mu n : Measure E)) atTop (𝓝 0) := by
      apply tendsto_zero_of_forall_eventually_abs_le (‖h‖ * (2 * t + 5))
      intro epsilon hEpsilon
      filter_upwards [eventually_abs_integral_vecTest_le Cn Y tau hYcube hTau delta hDelta hStep
        hF hAF hGen hst r hr h hEpsilon] with n hn
      rw [hIntegral]
      change |∫ a, vecTest (fun v : G → ℝ => eval v f) AF s t r h
        (vecPath (tau n) fun j => Y n (a j)) ∂(Cn n).pathLaw (z n)| ≤ _
      simpa only [mul_assoc] using hn (z n)
    have hDefect := integral_eq_zero_of_mapClusterPt hQ (vecTestBCF hF hAF s t r h) hZero
    rw [← hDefect]
    apply integral_congr_ae
    filter_upwards [hSupport] with w hw
    have hClamp : ∀ u : ℝ≥0, clampVec (w u) = w u :=
      fun u => clampVec_of_mem (hKcube (hw u))
    change _ = vecTest (fun v : G → ℝ => eval v f) AF s t r h w
    simp only [vecTest, hClamp, AF]
  obtain ⟨P, _, phi0, hPhi0, hWeak0⟩ := hCompact.tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  have hPLaw := hSubseqLaw P phi0 hPhi0.tendsto_atTop hWeak0
  have hConv : Tendsto mu atTop (𝓝 P) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨Q, _, phi, hPhi, hWeak⟩ := hCompact.tendsto_subseq
      (fun n => subset_closure (mem_range_self (ns n)))
    have hQLaw := hSubseqLaw Q (ns ∘ phi) (hns.comp hPhi.tendsto_atTop) hWeak
    have hEq : Q = P := Subtype.ext (IsFiniteTypeKingmanFVLaw.unique hQLaw hPLaw)
    refine ⟨phi, ?_⟩
    rw [hEq] at hWeak
    exact hWeak
  refine ⟨P, ⟨hPLaw, hConv⟩, ?_⟩
  rintro Q ⟨hQLaw, _⟩
  exact Subtype.ext (IsFiniteTypeKingmanFVLaw.unique hQLaw hPLaw)

end PathLimit

end Rhone.Diffusion
