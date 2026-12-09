/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.Mutation.PolynomialBalance
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Finite-window continuous path transformations -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Polynomial Set Probability Module
open scoped NNReal BoundedContinuousFunction

noncomputable def wfStoppedPath (T : ℝ≥0) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  w.comp ⟨fun u : ℝ≥0 => min u T, continuous_id.min continuous_const⟩

noncomputable def wfReversedStoppedPath (T : ℝ≥0) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  w.comp ⟨fun u : ℝ≥0 => T - min u T,
    continuous_const.sub (continuous_id.min continuous_const)⟩

theorem IsWrightFisherSelectionMutationInitialLaw.mutation_polynomial_product_reversal
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 a b mu0 P)
    (hstat : ∀ u : ℝ≥0,
      P.map (fun w => w u) = ProbabilityTheory.betaMeasure a b)
    (T : ℝ≥0) (k : ℕ) (r : Fin k → ℝ≥0) (hr : ∀ j, r j ≤ T)
    (p : Fin k → ℝ[X]) :
    (∫ w, ∏ j, (p j).eval (w (r j)) ∂P) =
      ∫ w, ∏ j, (p j).eval (w (T - r j)) ∂P := by
  classical
  have := hP.1
  let clamp : C(ℝ, Icc (0 : ℝ) 1) :=
    ⟨fun x => ⟨clampUnit x, clampUnit_mem x⟩, continuous_clampUnit.subtype_mk _⟩
  let H (f : ℝ[X]) : ℝ →ᵇ ℝ :=
    (BoundedContinuousFunction.mkOfCompact
      ⟨fun x : Icc (0 : ℝ) 1 => f.eval (x : ℝ),
        f.continuous.comp continuous_subtype_val⟩).compContinuous clamp
  have hH (f : ℝ[X]) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : H f x = f.eval x := by
    change f.eval (clampUnit x) = f.eval x
    rw [clampUnit_of_mem hx]
  have hi (f : ℝ[X]) (g : C(ℝ≥0, ℝ) →ᵇ ℝ) (u : ℝ≥0) :
      Integrable (fun w : C(ℝ≥0, ℝ) => f.eval (w u) * g w) P := by
    let fB := (H f).compContinuous
      ⟨fun w : C(ℝ≥0, ℝ) => w u, continuous_eval_const u⟩
    refine (BoundedContinuousFunction.integrable P (fB * g)).congr ?_
    filter_upwards [hP.2.2.1] with w hw
    change H f (w u) * g w = _
    rw [hH f (hw u)]
  let LF (u : ℝ≥0) (g : C(ℝ≥0, ℝ) →ᵇ ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ w, f.eval (w u) * g w ∂P
      map_add' := by
        intro f f'
        simp only [eval_add, add_mul]
        exact integral_add (f := fun w : C(ℝ≥0, ℝ) => f.eval (w u) * g w)
          (g := fun w : C(ℝ≥0, ℝ) => f'.eval (w u) * g w) (hi f g u) (hi f' g u)
      map_smul' := by
        intro c f
        simp only [eval_smul, smul_eq_mul, mul_assoc, RingHom.id_apply]
        exact integral_const_mul c _ }
  have hab : 0 < a + b := add_pos ha hb
  choose E hEm hEd hEA using fun n : ℕ =>
    wfMutationPolynomialGenerator_monic_eigenpolynomial_exists hab n
  let S : Polynomial.Sequence ℝ :=
    { elems' := E
      degree_eq' := fun n => by rw [degree_eq_natDegree (hEm n).ne_zero, hEd n] }
  have hCoeff (n : ℕ) : IsUnit (E n).leadingCoeff := by
    rw [(hEm n).leadingCoeff]
    exact isUnit_one
  let B : Basis ℕ ℝ ℝ[X] := S.basis hCoeff
  have hBe (n : ℕ) : B n = E n := S.basis_eq_self hCoeff n
  let lam (n : ℕ) : ℝ := (n : ℝ) * ((n : ℝ) - 1 + a + b) / 2
  let K (d : ℝ≥0) : Module.End ℝ ℝ[X] :=
    B.constr ℝ (fun n => Real.exp (-lam n * (d : ℝ)) • E n)
  have hKbasis (d : ℝ≥0) (n : ℕ) :
      K d (E n) = Real.exp (-lam n * (d : ℝ)) • E n := by
    change B.constr ℝ (fun n => Real.exp (-lam n * (d : ℝ)) • E n) (E n) = _
    simpa only [hBe] using
      B.constr_basis ℝ (fun n => Real.exp (-lam n * (d : ℝ)) • E n) n
  have hE0 : E 0 = 1 := eq_one_of_monic_natDegree_zero (hEm 0) (hEd 0)
  have hK1 (d : ℝ≥0) : K d 1 = 1 := by
    calc K d 1 = K d (E 0) := by rw [hE0]
      _ = Real.exp (-lam 0 * (d : ℝ)) • E 0 := hKbasis d 0
      _ = 1 := by simp [lam, hE0]
  have hpred (s t : ℝ≥0) (hst : s ≤ t)
      (m : ℕ) (rr : Fin m → ℝ≥0) (hrr : ∀ j, rr j ≤ s)
      (h : (Fin m → ℝ) →ᵇ ℝ) (f : ℝ[X]) :
      (∫ w, f.eval (w t) * h (fun j => w (rr j)) ∂P) =
        ∫ w, (K (t - s) f).eval (w s) * h (fun j => w (rr j)) ∂P := by
    let g : C(ℝ≥0, ℝ) →ᵇ ℝ := h.compContinuous
      ⟨fun w j => w (rr j), continuous_pi fun j => continuous_eval_const (rr j)⟩
    have heq : LF t g = (LF s g).comp (K (t - s)) := by
      apply B.ext
      intro n
      change (∫ w, (B n).eval (w t) * h (fun j => w (rr j)) ∂P) =
        ∫ w, (K (t - s) (B n)).eval (w s) * h (fun j => w (rr j)) ∂P
      rw [hBe, hKbasis]
      simp only [eval_smul, smul_eq_mul, mul_assoc]
      rw [integral_const_mul]
      have hgen (x : ℝ) (_hx : x ∈ Icc (0 : ℝ) 1) :
          wfSelectionMutationGenerator 0 a b (fun y => (E n).eval y) x =
            -lam n * (E n).eval x := by
        rw [← wfMutationPolynomialGenerator_eval, hEA n]
        simp only [lam, eval_mul, eval_neg, eval_C]
      have her := hP.polynomial_eigenfunction_regression (lam := lam n)
        (E n) hgen s t hst m rr hrr h
      simpa only [NNReal.coe_sub hst] using her
    exact congrArg (fun A : ℝ[X] →ₗ[ℝ] ℝ => A f) heq
  have hBprob := ProbabilityTheory.isProbabilityMeasureBeta ha hb
  have hiB (f g : ℝ[X]) :
      Integrable (fun x => f.eval x * g.eval x) (ProbabilityTheory.betaMeasure a b) := by
    have := hBprob
    refine (BoundedContinuousFunction.integrable (ProbabilityTheory.betaMeasure a b)
      (H f * H g)).congr ?_
    filter_upwards [mem_ae_iff.2 (betaMeasure_Icc_compl a b)] with x hx
    change H f x * H g x = _
    rw [hH f hx, hH g hx]
  let J : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun f g => ∫ x, f.eval x * g.eval x
      ∂ProbabilityTheory.betaMeasure a b)
      (by
        intro f f' g
        simp only [eval_add, add_mul]
        exact integral_add (f := fun x : ℝ => f.eval x * g.eval x)
          (g := fun x : ℝ => f'.eval x * g.eval x) (hiB f g) (hiB f' g))
      (by
        intro c f g
        simp only [eval_smul, smul_eq_mul, mul_assoc]
        exact integral_const_mul c _)
      (by
        intro f g g'
        simp only [eval_add, mul_add]
        exact integral_add (f := fun x : ℝ => f.eval x * g.eval x)
          (g := fun x : ℝ => f.eval x * g'.eval x) (hiB f g) (hiB f g'))
      (by
        intro c f g
        simp only [eval_smul, smul_eq_mul]
        simp_rw [show ∀ x : ℝ, f.eval x * (c * g.eval x) =
          c * (f.eval x * g.eval x) by intro x; ring]
        exact integral_const_mul c _)
  have hJsym (f g : ℝ[X]) : J f g = J g f :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
  have hJ0 (f g : ℝ[X]) : J f g =
      ∫ w, f.eval (w (0 : ℝ≥0)) * g.eval (w 0) ∂P := by
    change (∫ x, f.eval x * g.eval x ∂ProbabilityTheory.betaMeasure a b) = _
    rw [← hstat 0]
    exact integral_map (f := fun x : ℝ => f.eval x * g.eval x)
      (continuous_eval_const (0 : ℝ≥0)).aemeasurable
      (f.continuous.mul g.continuous).aestronglyMeasurable
  have hJreg (f g : ℝ[X]) (d : ℝ≥0) :
      (∫ w, f.eval (w (0 : ℝ≥0)) * g.eval (w d) ∂P) = J f (K d g) := by
    let h : (Fin 1 → ℝ) →ᵇ ℝ := (H f).compContinuous
      ⟨fun v : Fin 1 → ℝ => v 0, continuous_apply 0⟩
    have he := hpred 0 d (show (0 : ℝ≥0) ≤ d from zero_le) 1 (fun _ => 0) (fun _ => le_rfl) h g
    rw [tsub_zero] at he
    have hl : (∫ w, g.eval (w d) * h (fun _ : Fin 1 => w 0) ∂P) =
        ∫ w, f.eval (w (0 : ℝ≥0)) * g.eval (w d) ∂P := by
      apply integral_congr_ae
      filter_upwards [hP.2.2.1] with w hw
      change g.eval (w d) * H f (w 0) = _
      rw [hH f (hw 0)]
      ring
    have hr' : (∫ w, (K d g).eval (w (0 : ℝ≥0)) * h (fun _ : Fin 1 => w 0) ∂P) =
        J f (K d g) := by
      rw [hJ0]
      apply integral_congr_ae
      filter_upwards [hP.2.2.1] with w hw
      change (K d g).eval (w 0) * H f (w 0) = _
      rw [hH f (hw 0)]
      ring
    rw [hl, hr'] at he
    exact he
  let M (f : ℝ[X]) : Module.End ℝ ℝ[X] := LinearMap.mulLeft ℝ f
  have hAdjK (d : ℝ≥0) : LinearMap.IsAdjointPair J J (K d) (K d) := by
    intro f g
    calc J (K d f) g = J g (K d f) := hJsym _ _
      _ = ∫ w, g.eval (w (0 : ℝ≥0)) * f.eval (w d) ∂P := (hJreg g f d).symm
      _ = ∫ w, f.eval (w (0 : ℝ≥0)) * g.eval (w d) ∂P :=
        hP.mutation_polynomial_two_time_balance ha hb hstat g f 0 d
          (show (0 : ℝ≥0) ≤ d from zero_le)
      _ = J f (K d g) := hJreg f g d
  have hAdjM (q : ℝ[X]) : LinearMap.IsAdjointPair J J (M q) (M q) := by
    intro f g
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    simp only [M, LinearMap.mulLeft_apply, eval_mul]
    ring
  have hAdjList (xs : List (Module.End ℝ ℝ[X]))
      (hx : ∀ A ∈ xs, LinearMap.IsAdjointPair J J A A) :
      LinearMap.IsAdjointPair J J xs.prod xs.reverse.prod := by
    induction xs with
    | nil => intro f g; rfl
    | cons A xs ih =>
      have hA := hx A (List.mem_cons_self)
      have hxs := ih (fun C hC => hx C (List.mem_cons_of_mem A hC))
      simpa only [List.prod_cons, List.reverse_cons, List.prod_append,
        List.prod_nil, mul_one] using hA.mul hxs
  let ops (u v : ℝ≥0) (xs : List (ℝ≥0 × ℝ[X])) : List (Module.End ℝ ℝ[X]) :=
    (xs.foldr (fun x next => fun s => K (x.1 - s) :: M x.2 :: next x.1)
      (fun s => [K (v - s)])) u
  let revTimes (C : ℝ≥0) (xs : List (ℝ≥0 × ℝ[X])) : List (ℝ≥0 × ℝ[X]) :=
    xs.reverse.map (fun x => (C - x.1, x.2))
  have hopslast (xs : List (ℝ≥0 × ℝ[X])) (u v : ℝ≥0) (x : ℝ≥0 × ℝ[X]) :
      ops u v (xs ++ [x]) = ops u x.1 xs ++ [M x.2, K (v - x.1)] := by
    induction xs generalizing u with
    | nil => rfl
    | cons y ys ih =>
      change [K (y.1 - u), M y.2] ++ ops y.1 v (ys ++ [x]) =
        ([K (y.1 - u), M y.2] ++ ops y.1 x.1 ys) ++ [M x.2, K (v - x.1)]
      rw [ih]
      simp only [List.append_assoc]
  have hopsRev : ∀ (xs : List (ℝ≥0 × ℝ[X])) (u v C : ℝ≥0),
      u ≤ C → v ≤ C → (∀ x ∈ xs, x.1 ≤ C) →
      ops (C - v) (C - u) (revTimes C xs) = (ops u v xs).reverse := by
    intro xs
    induction xs using List.reverseRecOn with
    | nil =>
      intro u v C _hu hv _hx
      change [K ((C - u) - (C - v))] = [K (v - u)]
      rw [tsub_tsub_tsub_cancel_left hv]
    | append_singleton xs x ih =>
      intro u v C hu hv hx
      have hxC : x.1 ≤ C := hx x (by simp)
      have hxsC : ∀ y ∈ xs, y.1 ≤ C :=
        fun y hy => hx y (List.mem_append_left [x] hy)
      have hrec := ih u x.1 C hu hxC hxsC
      have href : revTimes C (xs ++ [x]) = (C - x.1, x.2) :: revTimes C xs := by
        simp [revTimes]
      rw [href, hopslast, List.reverse_append]
      change [K ((C - x.1) - (C - v)), M x.2] ++
        ops (C - x.1) (C - u) (revTimes C xs) =
        [K (v - x.1), M x.2] ++ (ops u x.1 xs).reverse
      rw [tsub_tsub_tsub_cancel_left hv, hrec]
  have hAdjOps (u v : ℝ≥0) (xs : List (ℝ≥0 × ℝ[X])) :
      ∀ A ∈ ops u v xs, LinearMap.IsAdjointPair J J A A := by
    induction xs generalizing u with
    | nil =>
      intro A hA
      change A ∈ [K (v - u)] at hA
      have heq := List.mem_singleton.mp hA
      subst A
      exact hAdjK (v - u)
    | cons x xs ih =>
      intro A hA
      change A ∈ K (x.1 - u) :: M x.2 :: ops x.1 v xs at hA
      rcases List.mem_cons.mp hA with heq | hA
      · subst A; exact hAdjK (x.1 - u)
      · rcases List.mem_cons.mp hA with heq | hA
        · subst A; exact hAdjM x.2
        · exact ih x.1 A hA
  have hWordBalance (xs : List (ℝ≥0 × ℝ[X])) (hx : ∀ x ∈ xs, x.1 ≤ T) :
      J 1 ((ops 0 T xs).prod 1) = J 1 ((ops 0 T (revTimes T xs)).prod 1) := by
    have hr' := hopsRev xs 0 T T (show (0 : ℝ≥0) ≤ T from zero_le) le_rfl hx
    simp only [tsub_self, tsub_zero] at hr'
    rw [hr']
    calc J 1 ((ops 0 T xs).prod 1) = J ((ops 0 T xs).prod 1) 1 := hJsym _ _
      _ = J 1 ((ops 0 T xs).reverse.prod 1) :=
        hAdjList (ops 0 T xs) (hAdjOps 0 T xs) 1 1
  let obs (xs : List (ℝ≥0 × ℝ[X])) (w : C(ℝ≥0, ℝ)) : ℝ :=
    (xs.map (fun x => x.2.eval (w x.1))).prod
  have hCond : ∀ (xs : List (ℝ≥0 × ℝ[X])) (s : ℝ≥0),
      xs.Pairwise (fun x y => x.1 ≤ y.1) → (∀ x ∈ xs, s ≤ x.1) →
      ∀ (m : ℕ) (rr : Fin m → ℝ≥0) (hrr : ∀ j, rr j ≤ s)
        (h : (Fin m → ℝ) →ᵇ ℝ),
      (∫ w, obs xs w * h (fun j => w (rr j)) ∂P) =
        ∫ w, ((ops s T xs).prod 1).eval (w s) * h (fun j => w (rr j)) ∂P := by
    intro xs
    induction xs with
    | nil =>
      intro s _horder _hmin m rr _hrr h
      simp only [obs, ops, List.foldr_nil, List.map_nil, List.prod_nil,
        List.prod_singleton, hK1, eval_one]
    | cons x xs ih =>
      intro s horder hmin m rr hrr h
      have htail : xs.Pairwise (fun x y => x.1 ≤ y.1) := (List.pairwise_cons.mp horder).2
      have hfuture : ∀ y ∈ xs, x.1 ≤ y.1 := (List.pairwise_cons.mp horder).1
      have hst : s ≤ x.1 := hmin x List.mem_cons_self
      let rr' : Fin (m + 1) → ℝ≥0 := Fin.snoc rr x.1
      have hrr' : ∀ j, rr' j ≤ x.1 := by
        intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [rr', Fin.snoc_last, le_refl]
        · simpa only [rr', Fin.snoc_castSucc] using (hrr i).trans hst
      let project : C((Fin (m + 1) → ℝ), (Fin m → ℝ)) :=
        ⟨fun v j => v j.castSucc, continuous_pi fun j => continuous_apply j.castSucc⟩
      let last : C((Fin (m + 1) → ℝ), ℝ) :=
        ⟨fun v => v (Fin.last m), continuous_apply (Fin.last m)⟩
      let hh : (Fin (m + 1) → ℝ) →ᵇ ℝ :=
        (h.compContinuous project) * ((H x.2).compContinuous last)
      have hEval (w : C(ℝ≥0, ℝ)) : hh (fun j => w (rr' j)) =
          h (fun j => w (rr j)) * H x.2 (w x.1) := by
        change h (fun j => w (rr' j.castSucc)) * H x.2 (w (rr' (Fin.last m))) = _
        simp only [rr', Fin.snoc_castSucc, Fin.snoc_last]
      let q : ℝ[X] := (ops x.1 T xs).prod 1
      have hleft : (∫ w, obs (x :: xs) w * h (fun j => w (rr j)) ∂P) =
          ∫ w, obs xs w * hh (fun j => w (rr' j)) ∂P := by
        apply integral_congr_ae
        filter_upwards [hP.2.2.1] with w hw
        rw [hEval, hH x.2 (hw x.1)]
        change (x.2.eval (w x.1) * obs xs w) * h (fun j => w (rr j)) = _
        ring
      have hright : (∫ w, q.eval (w x.1) * hh (fun j => w (rr' j)) ∂P) =
          ∫ w, (x.2 * q).eval (w x.1) * h (fun j => w (rr j)) ∂P := by
        apply integral_congr_ae
        filter_upwards [hP.2.2.1] with w hw
        rw [hEval, hH x.2 (hw x.1), eval_mul]
        ring
      have hOp : (ops s T (x :: xs)).prod 1 = K (x.1 - s) (x.2 * q) := by
        change (K (x.1 - s) * (M x.2 * (ops x.1 T xs).prod)) 1 = _
        simp only [Module.End.mul_apply, M, LinearMap.mulLeft_apply, q]
      calc (∫ w, obs (x :: xs) w * h (fun j => w (rr j)) ∂P) =
          ∫ w, obs xs w * hh (fun j => w (rr' j)) ∂P := hleft
        _ = ∫ w, q.eval (w x.1) * hh (fun j => w (rr' j)) ∂P :=
          ih x.1 htail hfuture (m + 1) rr' hrr' hh
        _ = ∫ w, (x.2 * q).eval (w x.1) * h (fun j => w (rr j)) ∂P := hright
        _ = ∫ w, (K (x.1 - s) (x.2 * q)).eval (w s) * h (fun j => w (rr j)) ∂P :=
          hpred s x.1 hst m rr hrr h (x.2 * q)
        _ = ∫ w, ((ops s T (x :: xs)).prod 1).eval (w s) * h (fun j => w (rr j)) ∂P := by
          rw [hOp]
  have hRepresentation (xs : List (ℝ≥0 × ℝ[X]))
      (horder : xs.Pairwise (fun x y => x.1 ≤ y.1)) :
      (∫ w, obs xs w ∂P) = J 1 ((ops 0 T xs).prod 1) := by
    have hh := hCond xs 0 horder (fun _ _ => zero_le) 0 Fin.elim0
      (fun j => j.elim0) (BoundedContinuousFunction.const _ 1)
    simp only [BoundedContinuousFunction.const_apply, mul_one] at hh
    rw [hJ0]
    simpa only [eval_one, one_mul] using hh
  have hReversedOrder (xs : List (ℝ≥0 × ℝ[X]))
      (horder : xs.Pairwise (fun x y => x.1 ≤ y.1)) :
      (revTimes T xs).Pairwise (fun x y => x.1 ≤ y.1) := by
    have hr' : xs.reverse.Pairwise (fun x y => y.1 ≤ x.1) := horder.reverse
    exact hr'.map (S := fun x y : ℝ≥0 × ℝ[X] => x.1 ≤ y.1)
      (fun x : ℝ≥0 × ℝ[X] => (T - x.1, x.2))
      (fun x y hxy => tsub_le_tsub_left hxy T)
  have hOrderedReversal (xs : List (ℝ≥0 × ℝ[X]))
      (horder : xs.Pairwise (fun x y => x.1 ≤ y.1)) (hx : ∀ x ∈ xs, x.1 ≤ T) :
      (∫ w, obs xs w ∂P) = ∫ w, obs (revTimes T xs) w ∂P := by
    rw [hRepresentation xs horder, hRepresentation _ (hReversedOrder xs horder)]
    exact hWordBalance xs hx
  let rel : (ℝ≥0 × ℝ[X]) → (ℝ≥0 × ℝ[X]) → Prop := fun x y => x.1 ≤ y.1
  have : Std.Total rel := ⟨fun x y => le_total x.1 y.1⟩
  have : IsTrans (ℝ≥0 × ℝ[X]) rel := ⟨fun _ _ _ hxy hyz => hxy.trans hyz⟩
  let xs0 : List (ℝ≥0 × ℝ[X]) := List.ofFn (fun j : Fin k => (r j, p j))
  let xs := List.insertionSort rel xs0
  have hperm : xs.Perm xs0 := List.perm_insertionSort rel xs0
  have horder : xs.Pairwise (fun x y => x.1 ≤ y.1) := List.pairwise_insertionSort rel xs0
  have hbounds : ∀ x ∈ xs, x.1 ≤ T := by
    intro x hx
    have hx0 : x ∈ xs0 := hperm.mem_iff.mp hx
    rcases List.mem_ofFn.mp hx0 with ⟨j, rfl⟩
    exact hr j
  have hleft (w : C(ℝ≥0, ℝ)) : obs xs w = ∏ j, (p j).eval (w (r j)) := by
    calc obs xs w = (xs0.map (fun x => x.2.eval (w x.1))).prod :=
        (hperm.map _).prod_eq
      _ = _ := by simp [xs0, Function.comp_def, List.prod_ofFn]
  have hright (w : C(ℝ≥0, ℝ)) : obs (revTimes T xs) w =
      ∏ j, (p j).eval (w (T - r j)) := by
    calc obs (revTimes T xs) w =
        (xs.map (fun x => x.2.eval (w (T - x.1)))).prod := by
          simp only [obs, revTimes, List.map_map, List.map_reverse, List.prod_reverse,
            Function.comp_def]
      _ = (xs0.map (fun x => x.2.eval (w (T - x.1)))).prod := (hperm.map _).prod_eq
      _ = _ := by simp [xs0, Function.comp_def, List.prod_ofFn]
  have he := hOrderedReversal xs horder hbounds
  simpa only [hleft, hright] using he

theorem IsWrightFisherSelectionMutationInitialLaw.mutation_finiteWindow_path_reversal
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 a b mu0 P)
    (hstat : ∀ u : ℝ≥0,
      P.map (fun w => w u) = ProbabilityTheory.betaMeasure a b)
    (T : ℝ≥0) :
    P.map (wfStoppedPath T) = P.map (wfReversedStoppedPath T) := by
  classical
  have := hP.1
  have hstop : Continuous (wfStoppedPath T) :=
    ContinuousMap.continuous_precomp
      ⟨fun u : ℝ≥0 => min u T, continuous_id.min continuous_const⟩
  have hrev : Continuous (wfReversedStoppedPath T) :=
    ContinuousMap.continuous_precomp
      ⟨fun u : ℝ≥0 => T - min u T,
        continuous_const.sub (continuous_id.min continuous_const)⟩
  have hPs : IsProbabilityMeasure (P.map (wfStoppedPath T)) :=
    (Measure.isProbabilityMeasure_map_iff hstop.measurable.aemeasurable).mpr inferInstance
  have hPr : IsProbabilityMeasure (P.map (wfReversedStoppedPath T)) :=
    (Measure.isProbabilityMeasure_map_iff hrev.measurable.aemeasurable).mpr inferInstance
  have hm : MeasurableSet {w : C(ℝ≥0, ℝ) | ∀ u, w u ∈ Icc (0 : ℝ) 1} := by
    have hc := (isClosed_iInter fun u : ℝ≥0 =>
      (isClosed_Icc (a := (0 : ℝ)) (b := 1)).preimage
        (continuous_eval_const u : Continuous (fun w : C(ℝ≥0, ℝ) => w u))).measurableSet
    convert hc using 1
    ext w
    simp
  have hsmem : ∀ᵐ w ∂P.map (wfStoppedPath T), ∀ u, w u ∈ Icc (0 : ℝ) 1 := by
    rw [ae_map_iff hstop.measurable.aemeasurable hm]
    filter_upwards [hP.2.2.1] with w hw
    exact fun u => hw (min u T)
  have hrmem : ∀ᵐ w ∂P.map (wfReversedStoppedPath T), ∀ u, w u ∈ Icc (0 : ℝ) 1 := by
    rw [ae_map_iff hrev.measurable.aemeasurable hm]
    filter_upwards [hP.2.2.1] with w hw
    exact fun u => hw (T - min u T)
  apply Rhone.Probability.eq_of_pathMoment_eq hsmem hrmem
  intro I e
  let f : C(ℝ≥0, ℝ) → ℝ := fun w => ∏ u ∈ I, clampUnit (w u) ^ e u
  have hfc : Continuous f :=
    continuous_finsetProd I fun u _ =>
      (continuous_clampUnit.comp (continuous_eval_const u)).pow (e u)
  change (∫ w, f w ∂P.map (wfStoppedPath T)) =
    ∫ w, f w ∂P.map (wfReversedStoppedPath T)
  rw [integral_map (f := f) hstop.measurable.aemeasurable hfc.aestronglyMeasurable,
    integral_map (f := f) hrev.measurable.aemeasurable hfc.aestronglyMeasurable]
  have hIndex (g : ℝ≥0 → ℝ) :
      (∏ j : Fin I.card, g (I.equivFin.symm j)) = ∏ u ∈ I, g u := by
    rw [← Finset.prod_coe_sort I]
    exact Equiv.prod_comp I.equivFin.symm (fun u : I => g u)
  let rr : Fin I.card → ℝ≥0 := fun j => min (I.equivFin.symm j : ℝ≥0) T
  let pp : Fin I.card → ℝ[X] := fun j => X ^ e (I.equivFin.symm j)
  have hFD := hP.mutation_polynomial_product_reversal ha hb hstat T I.card rr
    (fun _ => min_le_right _ _) pp
  have hG : (∫ w, ∏ u ∈ I, w (min u T) ^ e u ∂P) =
      ∫ w, ∏ u ∈ I, w (T - min u T) ^ e u ∂P := by
    calc (∫ w, ∏ u ∈ I, w (min u T) ^ e u ∂P) =
        ∫ w, ∏ j : Fin I.card,
          w (min (I.equivFin.symm j : ℝ≥0) T) ^ e (I.equivFin.symm j) ∂P := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun w =>
            (hIndex (fun u => w (min u T) ^ e u)).symm
      _ = ∫ w, ∏ j : Fin I.card,
          w (T - min (I.equivFin.symm j : ℝ≥0) T) ^ e (I.equivFin.symm j) ∂P := by
          simpa only [pp, rr, eval_pow, eval_X] using hFD
      _ = ∫ w, ∏ u ∈ I, w (T - min u T) ^ e u ∂P := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun w =>
            hIndex (fun u => w (T - min u T) ^ e u)
  calc (∫ w, f (wfStoppedPath T w) ∂P) =
      ∫ w, ∏ u ∈ I, w (min u T) ^ e u ∂P := by
        apply integral_congr_ae
        filter_upwards [hP.2.2.1] with w hw
        change (∏ u ∈ I, clampUnit (w (min u T)) ^ e u) = _
        exact Finset.prod_congr rfl fun u _ => by rw [clampUnit_of_mem (hw _)]
    _ = ∫ w, ∏ u ∈ I, w (T - min u T) ^ e u ∂P := hG
    _ = ∫ w, f (wfReversedStoppedPath T w) ∂P := by
        apply integral_congr_ae
        filter_upwards [hP.2.2.1] with w hw
        change (∏ u ∈ I, w (T - min u T) ^ e u) =
          ∏ u ∈ I, clampUnit (w (T - min u T)) ^ e u
        exact Finset.prod_congr rfl fun u _ => by rw [clampUnit_of_mem (hw _)]

theorem wrightFisherMutation_stationaryReversiblePathLaw_exists
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ P : Measure C(ℝ≥0, ℝ),
      IsWrightFisherSelectionMutationInitialLaw 0 a b
        (ProbabilityTheory.betaMeasure a b) P ∧
      (∀ u : ℝ≥0, P.map (fun w => w u) = ProbabilityTheory.betaMeasure a b) ∧
      (∀ u : ℝ≥0, P.map (wfSMShiftPath u) = P) ∧
      ∀ T : ℝ≥0, P.map (wfStoppedPath T) = P.map (wfReversedStoppedPath T) := by
  obtain ⟨P, hP, hstat, hshift, _⟩ :=
    wrightFisherMutation_stationaryPolynomialBalanceLaw_exists ha hb
  exact ⟨P, hP, hstat, hshift, fun T =>
    hP.mutation_finiteWindow_path_reversal ha hb hstat T⟩

end Rhone.Diffusion
