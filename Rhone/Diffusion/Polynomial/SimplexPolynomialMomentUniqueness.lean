/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Bounded polynomial moment hierarchy uniqueness -/

@[expose] public section
namespace Rhone.Diffusion
open Filter Topology

set_option linter.unusedDecidableInType false in
theorem simplexPolynomialMomentSystem_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → MvPolynomial ι ℝ)
    (f : (ι →₀ ℕ) → ℝ → ℝ)
    (hf : ∀ alpha, Continuous (f alpha))
    (hzero : ∀ alpha, f alpha 0 = 0)
    (B : ℝ) (hbound : ∀ alpha t, 0 ≤ t → |f alpha t| ≤ B)
    (hderiv : ∀ alpha t, 0 < t →
      HasDerivAt (f alpha)
        ((∑ i, ((alpha i * (alpha i - 1) : ℕ) : ℝ) *
            f (alpha - Finsupp.single i 1) t) -
          (((alpha.sum (fun _ k => k)) *
            ((alpha.sum (fun _ k => k)) - 1) : ℕ) : ℝ) * f alpha t +
          ∑ i, (alpha i : ℝ) *
            ∑ beta ∈ (b i).support,
              (b i).coeff beta * f (alpha - Finsupp.single i 1 + beta) t)
        t) :
    ∀ alpha t, 0 ≤ t → f alpha t = 0 := by
  classical
  let deg : (ι →₀ ℕ) → ℕ := fun alpha => ∑ i, alpha i
  have hd (alpha : ι →₀ ℕ) : alpha.sum (fun _ k => k) = deg alpha := by
    exact Finsupp.sum_fintype _ _ (fun _ => rfl)
  have hdadd (alpha beta : ι →₀ ℕ) : deg (alpha + beta) = deg alpha + deg beta := by
    simp [deg, Finset.sum_add_distrib]
  have hdsingle (i : ι) : deg (Finsupp.single i 1) = 1 := by simp [deg]
  have hdle (alpha beta : ι →₀ ℕ) (h : alpha ≤ beta) : deg alpha ≤ deg beta :=
    Finset.sum_le_sum fun i _ => h i
  have hdsub (alpha : ι →₀ ℕ) (i : ι) (hi : 1 ≤ alpha i) :
      deg (alpha - Finsupp.single i 1) + 1 = deg alpha := by
    have he := congrArg deg (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi))
    simpa only [hdadd, hdsingle] using he
  have hdi (alpha : ι →₀ ℕ) (i : ι) : alpha i ≤ deg alpha :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hrate (alpha : ι →₀ ℕ) :
      (∑ i, alpha i * (alpha i - 1)) ≤ deg alpha * (deg alpha - 1) := by
    calc
      _ ≤ ∑ i, alpha i * (deg alpha - 1) := Finset.sum_le_sum fun i _ =>
        Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (hdi alpha i) 1)
      _ = _ := by rw [← Finset.sum_mul]
  let r : ℕ := max 1 (Finset.univ.sup fun i => (b i).totalDegree)
  have hr : 1 ≤ r := le_max_left _ _
  have hr0 : 0 < r := lt_of_lt_of_le Nat.zero_lt_one hr
  have hrb (i : ι) (beta : ι →₀ ℕ) (hb : beta ∈ (b i).support) : deg beta ≤ r := by
    rw [← hd]
    exact (MvPolynomial.le_totalDegree hb).trans
      ((Finset.le_sup (f := fun i => (b i).totalDegree) (Finset.mem_univ i)).trans
        (le_max_right _ _))
  let L : ι → ℝ := fun i => ∑ beta ∈ (b i).support, |(b i).coeff beta|
  let C : ℝ := 1 + ∑ i, L i
  have hL (i : ι) : 0 ≤ L i := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hC : 0 < C := by dsimp [C]; positivity
  have hLC (i : ι) : L i ≤ C := by
    have he := Finset.single_le_sum (fun j _ => hL j) (Finset.mem_univ i)
    dsimp only [C]
    linarith
  let D : ℝ := C * r
  have hD : 0 < D := mul_pos hC (by exact_mod_cast hr0)
  have hB : 0 ≤ B := by simpa only [hzero, abs_zero] using hbound 0 0 le_rfl
  have hscalar (g d : ℝ → ℝ) (hg : Continuous g) (h0 : g 0 ≤ 0) (rate : ℝ)
      (hgd : ∀ t, 0 < t → HasDerivAt g (d t) t)
      (hineq : ∀ t, 0 < t → d t ≤ -rate * g t) : ∀ t, 0 ≤ t → g t ≤ 0 := by
    have hprod (t : ℝ) (ht : 0 < t) :
        HasDerivAt (fun u => Real.exp (rate * u) * g u)
          (Real.exp (rate * t) * rate * g t + Real.exp (rate * t) * d t) t := by
      simpa only [Function.comp_def, mul_one] using!
        (((Real.hasDerivAt_exp (rate * t)).comp t
          ((hasDerivAt_id t).const_mul rate)).mul (hgd t ht))
    have ha : AntitoneOn (fun t => Real.exp (rate * t) * g t) (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hg).continuousOn
      · intro t ht
        have ht0 : 0 < t := by simpa only [interior_Ici, Set.mem_Ioi] using ht
        exact (hprod t ht0).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht0 : 0 < t := by simpa only [interior_Ici, Set.mem_Ioi] using ht
        change deriv (fun u => Real.exp (rate * u) * g u) t ≤ 0
        rw [(hprod t ht0).deriv]
        have hx := mul_le_mul_of_nonneg_left (hineq t ht0) (Real.exp_pos (rate * t)).le
        nlinarith
    intro t ht
    have he := ha (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
    simp only [mul_zero, Real.exp_zero, one_mul] at he
    exact nonpos_of_mul_nonpos_right (he.trans h0) (Real.exp_pos _)
  let delta : ℝ := 1 / (1 + 4 * D)
  have hdelta : 0 < delta := by dsimp only [delta]; positivity
  have hlocal
      (g : (ι →₀ ℕ) → ℝ → ℝ)
      (hg : ∀ alpha, Continuous (g alpha))
      (hg0 : ∀ alpha, g alpha 0 = 0)
      (hgb : ∀ alpha t, 0 ≤ t → |g alpha t| ≤ B)
      (hgd : ∀ alpha t, 0 < t →
        HasDerivAt (g alpha)
          ((∑ i, ((alpha i * (alpha i - 1) : ℕ) : ℝ) *
            g (alpha - Finsupp.single i 1) t) -
            ((deg alpha * (deg alpha - 1) : ℕ) : ℝ) * g alpha t +
            ∑ i, (alpha i : ℝ) * ∑ beta ∈ (b i).support,
              (b i).coeff beta * g (alpha - Finsupp.single i 1 + beta) t) t) :
      ∀ alpha t, t ∈ Set.Icc 0 delta → g alpha t = 0 := by
    let low (alpha : ι →₀ ℕ) (t : ℝ) : ℝ :=
      ∑ i, ((alpha i * (alpha i - 1) : ℕ) : ℝ) * g (alpha - Finsupp.single i 1) t
    let drift (alpha : ι →₀ ℕ) (t : ℝ) : ℝ :=
      ∑ i, (alpha i : ℝ) * ∑ beta ∈ (b i).support,
        (b i).coeff beta * g (alpha - Finsupp.single i 1 + beta) t
    have hforce (n : ℕ) (alpha : ι →₀ ℕ) (ha : deg alpha ≤ r * n)
        (t A : ℝ) (hA : 0 ≤ A)
        (hh : ∀ beta, deg beta ≤ r * (n + 1) → |g beta t| ≤ A) :
        |drift alpha t| ≤ D * n * A := by
      have hindex (i : ι) (beta : ι →₀ ℕ) (hb : beta ∈ (b i).support) :
          deg (alpha - Finsupp.single i 1 + beta) ≤ r * (n + 1) := by
        rw [hdadd]
        have he := hdle (alpha - Finsupp.single i 1) alpha tsub_le_self
        have he' := hrb i beta hb
        nlinarith
      calc
        |drift alpha t| ≤ ∑ i, |(alpha i : ℝ) *
            ∑ beta ∈ (b i).support, (b i).coeff beta *
              g (alpha - Finsupp.single i 1 + beta) t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, (alpha i : ℝ) * (L i * A) := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          calc
            _ ≤ ∑ beta ∈ (b i).support, |(b i).coeff beta *
                g (alpha - Finsupp.single i 1 + beta) t| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ beta ∈ (b i).support, |(b i).coeff beta| * A := by
              apply Finset.sum_le_sum
              intro beta hb
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hh _ (hindex i beta hb)) (abs_nonneg _)
            _ = L i * A := by rw [← Finset.sum_mul]
        _ ≤ ∑ i, (alpha i : ℝ) * (C * A) := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hLC i) hA) (Nat.cast_nonneg _)
        _ = (deg alpha : ℝ) * C * A := by simp only [← Finset.sum_mul, ← Nat.cast_sum, deg]; ring
        _ ≤ D * n * A := by
          have he : (deg alpha : ℝ) ≤ (r : ℝ) * n := by exact_mod_cast ha
          dsimp only [D]
          nlinarith [mul_le_mul_of_nonneg_right he (mul_nonneg hC.le hA)]
    have hlevel (n : ℕ) (z dz : ℝ → ℝ) (hz : Continuous z)
        (hz0 : z 0 = 0) (hzpos : ∀ t, 0 ≤ t → 0 ≤ z t)
        (hzd : ∀ t, 0 < t → HasDerivAt z (dz t) t)
        (hforcing : ∀ alpha, deg alpha ≤ r * n → ∀ t, 0 ≤ t →
          |drift alpha t| ≤ dz t) :
        ∀ alpha, deg alpha ≤ r * n → ∀ t, 0 ≤ t → |g alpha t| ≤ z t := by
      have hind : ∀ k : ℕ, ∀ alpha, deg alpha = k → deg alpha ≤ r * n →
          ∀ t, 0 ≤ t → |g alpha t| ≤ z t := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          intro alpha hk ha
          let rate : ℝ := ((deg alpha * (deg alpha - 1) : ℕ) : ℝ)
          let qrate : ℝ := ∑ i, ((alpha i * (alpha i - 1) : ℕ) : ℝ)
          have hqr : qrate ≤ rate := by
            dsimp only [qrate, rate]
            exact_mod_cast hrate alpha
          have hl (t : ℝ) (ht : 0 ≤ t) : |low alpha t| ≤ qrate * z t := by
            calc
              |low alpha t| ≤ ∑ i, |((alpha i * (alpha i - 1) : ℕ) : ℝ) *
                  g (alpha - Finsupp.single i 1) t| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ i, ((alpha i * (alpha i - 1) : ℕ) : ℝ) * z t := by
                apply Finset.sum_le_sum
                intro i _
                by_cases hi : alpha i * (alpha i - 1) = 0
                · simp only [hi, Nat.cast_zero, zero_mul, abs_zero, le_refl]
                · have hi2 : 2 ≤ alpha i := by
                    have hh := (mul_ne_zero_iff.mp hi).2
                    omega
                  have hs := hdsub alpha i (by omega)
                  have hsk : deg (alpha - Finsupp.single i 1) < k := by omega
                  have hb := ih _ hsk _ rfl (by omega) t ht
                  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
                  exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
              _ = qrate * z t := by rw [← Finset.sum_mul]
          have hdg (t : ℝ) (ht : 0 < t) :
              HasDerivAt (g alpha) (low alpha t - rate * g alpha t + drift alpha t) t :=
            hgd alpha t ht
          have hup : ∀ t, 0 ≤ t → g alpha t - z t ≤ 0 := by
            refine hscalar (fun t => g alpha t - z t)
              (fun t => low alpha t - rate * g alpha t + drift alpha t - dz t)
              ((hg alpha).sub hz) (by simp only [hg0, hz0, sub_self, le_refl]) rate ?_ ?_
            · intro t ht
              exact (hdg t ht).sub (hzd t ht)
            · intro t ht
              have hl' := (abs_le.mp (hl t ht.le)).2
              have hd' := (abs_le.mp (hforcing alpha ha t ht.le)).2
              have hz' := mul_le_mul_of_nonneg_right hqr (hzpos t ht.le)
              nlinarith
          have hdown : ∀ t, 0 ≤ t → -g alpha t - z t ≤ 0 := by
            refine hscalar (fun t => -g alpha t - z t)
              (fun t => -(low alpha t - rate * g alpha t + drift alpha t) - dz t)
              ((hg alpha).neg.sub hz) (by simp only [hg0, hz0, neg_zero, sub_self, le_refl])
              rate ?_ ?_
            · intro t ht
              exact (hdg t ht).neg.sub (hzd t ht)
            · intro t ht
              have hl' := (abs_le.mp (hl t ht.le)).1
              have hd' := (abs_le.mp (hforcing alpha ha t ht.le)).1
              have hz' := mul_le_mul_of_nonneg_right hqr (hzpos t ht.le)
              nlinarith
          intro t ht
          exact abs_le.mpr ⟨by linarith [hdown t ht], by linarith [hup t ht]⟩
      intro alpha ha
      exact hind (deg alpha) alpha rfl ha
    let A : ℕ → ℕ → ℝ := fun j n =>
      B * D ^ j * (n.ascFactorial j : ℝ) / (j.factorial : ℝ)
    let Z : ℕ → ℕ → ℝ → ℝ := fun j n t => A j n * t ^ j
    have hA (j n : ℕ) : 0 ≤ A j n := by dsimp only [A]; positivity
    have hZ (j n : ℕ) : Continuous (Z j n) := by dsimp only [Z]; fun_prop
    have hZpos (j n : ℕ) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ Z j n t :=
      mul_nonneg (hA j n) (pow_nonneg ht j)
    have hZ0 (j n : ℕ) : Z (j + 1) n 0 = 0 := by simp [Z]
    have hZd (j n : ℕ) (t : ℝ) :
        HasDerivAt (Z (j + 1) n) (D * n * Z j (n + 1) t) t := by
      have he : A (j + 1) n * ((j + 1 : ℕ) : ℝ) = D * n * A j (n + 1) := by
        have hfac : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
        have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
        have ha : n.ascFactorial (j + 1) = n * (n + 1).ascFactorial j := by
          rw [Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
        dsimp only [A]
        rw [ha, Nat.factorial_succ]
        push_cast
        rw [pow_succ]
        field_simp
      have hh := (hasDerivAt_pow (j + 1) t).const_mul (A (j + 1) n)
      convert hh using 1
      dsimp only [Z]
      simp only [Nat.add_sub_cancel]
      rw [← mul_assoc, ← he]
      ring
    have hiter : ∀ j n : ℕ, ∀ alpha, deg alpha ≤ r * n →
        ∀ t, 0 ≤ t → |g alpha t| ≤ Z j n t := by
      intro j
      induction j with
      | zero =>
        intro n alpha ha t ht
        simpa [Z, A] using hgb alpha t ht
      | succ j ih =>
        intro n
        apply hlevel n (Z (j + 1) n) (fun t => D * n * Z j (n + 1) t)
          (hZ _ _) (hZ0 _ _) (hZpos _ _) (fun t _ => hZd _ _ t)
        intro alpha ha t ht
        exact hforce n alpha ha t _ (hZpos _ _ t ht) (fun beta hb => ih _ beta hb t ht)
    have hZbound (j n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : 0 ≤ t) :
        Z j n t ≤ (B * 2 ^ (n - 1)) * (2 * D * t) ^ j := by
      have hfac : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
      have he : (n.ascFactorial j : ℝ) =
          (j.factorial : ℝ) * ((n + j - 1).choose j : ℝ) := by
        exact_mod_cast Nat.ascFactorial_eq_factorial_mul_choose' n j
      have heq : Z j n t = (B * D ^ j * t ^ j) * ((n + j - 1).choose j : ℝ) := by
        dsimp only [Z, A]
        rw [he]
        field_simp
      rw [heq]
      calc
        _ ≤ (B * D ^ j * t ^ j) * (2 : ℝ) ^ (n + j - 1) := by
          apply mul_le_mul_of_nonneg_left
          · exact_mod_cast Nat.choose_le_two_pow (n + j - 1) j
          · positivity
        _ = (B * 2 ^ (n - 1)) * (2 * D * t) ^ j := by
          have hn' : n + j - 1 = (n - 1) + j := by omega
          have hp : (2 * D * t) ^ j = (2 : ℝ) ^ j * D ^ j * t ^ j := by
            rw [mul_pow, mul_pow]
          rw [hn', pow_add, hp]
          ring
    intro alpha t ht
    let n := deg alpha + 1
    have hn : 1 ≤ n := Nat.le_add_left 1 (deg alpha)
    have ha : deg alpha ≤ r * n := by dsimp only [n]; nlinarith
    have hratio0 : 0 ≤ 2 * D * t := mul_nonneg (by positivity) ht.1
    have hratio1 : 2 * D * t < 1 := by
      have hden : 0 < 1 + 4 * D := by positivity
      have he : 2 * D * delta < 1 := by
        dsimp only [delta]
        rw [mul_one_div]
        exact (div_lt_one hden).mpr (by linarith)
      exact (mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans_lt he
    have hlim : Tendsto (fun j : ℕ => (B * 2 ^ (n - 1)) * (2 * D * t) ^ j)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hratio0 hratio1))
    have he : |g alpha t| ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall fun j =>
      (hiter j n alpha ha t ht.1).trans (hZbound j n hn t ht.1))
    exact abs_eq_zero.mp (le_antisymm he (abs_nonneg _))
  have hfd (alpha : ι →₀ ℕ) (t : ℝ) (ht : 0 < t) :
      HasDerivAt (f alpha)
        ((∑ i, ((alpha i * (alpha i - 1) : ℕ) : ℝ) * f (alpha - Finsupp.single i 1) t) -
          ((deg alpha * (deg alpha - 1) : ℕ) : ℝ) * f alpha t +
          ∑ i, (alpha i : ℝ) * ∑ beta ∈ (b i).support,
            (b i).coeff beta * f (alpha - Finsupp.single i 1 + beta) t) t := by
    simpa only [hd] using hderiv alpha t ht
  have hshift (s : ℝ) (hs : 0 ≤ s) (hs0 : ∀ alpha, f alpha s = 0) :
      ∀ alpha t, t ∈ Set.Icc 0 delta → f alpha (s + t) = 0 := by
    apply hlocal (fun alpha t => f alpha (s + t))
      (fun alpha => (hf alpha).comp (continuous_const.add continuous_id))
      (fun alpha => by simpa only [add_zero] using hs0 alpha)
      (fun alpha t ht => hbound alpha (s + t) (add_nonneg hs ht))
    intro alpha t ht
    simpa only [Function.comp_def, mul_one] using!
      (hfd alpha (s + t) (by linarith)).comp t ((hasDerivAt_id t).const_add s)
  have hcover : ∀ m : ℕ, ∀ alpha t, 0 ≤ t → t ≤ (m : ℝ) * delta → f alpha t = 0 := by
    intro m
    induction m with
    | zero =>
      intro alpha t ht htm
      have he : t = 0 := by
        simp only [Nat.cast_zero, zero_mul] at htm
        exact le_antisymm htm ht
      rw [he, hzero]
    | succ m ih =>
      intro alpha t ht htm
      by_cases hsmall : t ≤ (m : ℝ) * delta
      · exact ih alpha t ht hsmall
      · have hs : 0 ≤ (m : ℝ) * delta := mul_nonneg (Nat.cast_nonneg _) hdelta.le
        have hs0 : ∀ beta, f beta ((m : ℝ) * delta) = 0 :=
          fun beta => ih beta _ hs le_rfl
        have hh := hshift ((m : ℝ) * delta) hs hs0 alpha (t - (m : ℝ) * delta)
          ⟨by linarith, by push_cast at htm; nlinarith⟩
        simpa only [add_sub_cancel] using hh
  intro alpha t ht
  obtain ⟨m, hm⟩ := exists_nat_ge (t / delta)
  exact hcover m alpha t ht ((div_le_iff₀ hdelta).mp hm)

end Rhone.Diffusion
