/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Dynamics.TwoLocusSelection.LewontinKojima
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section
noncomputable section
namespace Rhone.Dynamics.LewontinKojima
open TwoLocusSelection Finset

def perturbed (Z X Y : ℝ) : Gametes ℝ :=
  ⟨1/4+Z+X+Y, 1/4-Z+X-Y, 1/4-Z-X+Y, 1/4+Z-X-Y⟩

def perturbedMean (a b c d Z X Y : ℝ) : ℝ :=
  mean a b c d Z + 4*(a+b-c-d)*X^2 + 4*(a-b+c-d)*Y^2

theorem perturbed_marginals (Z X Y : ℝ) :
    (perturbed Z X Y).total = 1 ∧
    (perturbed Z X Y).pA = 1/2+2*X ∧ (perturbed Z X Y).pB = 1/2+2*Y := by
  simp only [perturbed, Gametes.total, Gametes.pA, Gametes.pB]
  exact ⟨by ring, by ring, by ring⟩

theorem multiMeanFit_perturbed (a b c d Z X Y : ℝ) :
    multiMeanFit (fitness a b c d) (vector (perturbed Z X Y)) = perturbedMean a b c d Z X Y := by
  norm_num [multiMeanFit, marginalFit, fitness, vector, perturbed, perturbedMean, mean,
    interaction, Fin.sum_univ_four]
  ring

theorem transverse_step (a b c d r Z X Y : ℝ)
    (h : perturbedMean a b c d Z X Y ≠ 0) :
    (step (fitness a b c d) r (perturbed Z X Y)).pA - 1/2 =
        ((a+b)*X+4*Z*(a-b)*Y) / perturbedMean a b c d Z X Y ∧
    (step (fitness a b c d) r (perturbed Z X Y)).pB - 1/2 =
        ((a+c)*Y+4*Z*(a-c)*X) / perturbedMean a b c d Z X Y := by
  rw [(step_alleles _ r _).1, (step_alleles _ r _).2]
  simp only [selected, fromVector, Gametes.pA, Gametes.pB, multiSelStep, multiMeanFit_perturbed]
  norm_num [marginalFit, fitness, vector, perturbed, Fin.sum_univ_four]
  constructor
  all_goals
    field_simp [h]
    unfold perturbedMean mean interaction
    ring

abbrev table85Fitness := fitness 1 (1/2) (1/2) (11/10)

theorem table85_internal_equilibrium :
    step table85Fitness (3/16) (slice (1/8)) = slice (1/8) := by
  apply (slice_fixed_iff 1 (1/2) (1/2) (11/10) (3/16) (1/8)
    (by norm_num [mean, interaction])).2
  right
  norm_num [interaction]

theorem table85_feasible_perturbation (x : ℝ) (hx : |x| < 3/16) :
    (∀ i, 0 < vector (perturbed (1/8) x x) i) ∧ (perturbed (1/8) x x).total = 1 := by
  refine ⟨?_, (perturbed_marginals (1/8) x x).1⟩
  intro i
  have hs := abs_lt.mp hx
  fin_cases i <;> norm_num [vector, perturbed] <;> linarith [hs.1, hs.2]

theorem table85_transverse_gain (x : ℝ) (hx : |x| < 3/16) :
    (step table85Fitness (3/16) (perturbed (1/8) x x)).pA-1/2 =
        (7/4)*x/(27/32-(4/5)*x^2) ∧
    (step table85Fitness (3/16) (perturbed (1/8) x x)).pB-1/2 =
        (7/4)*x/(27/32-(4/5)*x^2) := by
  have hm : perturbedMean 1 (1/2) (1/2) (11/10) (1/8) x x =
      27/32-(4/5)*x^2 := by norm_num [perturbedMean, mean, interaction]; ring
  have hs := abs_lt.mp hx
  have hp : 0 < 27/32-(4/5)*x^2 := by
    nlinarith [mul_pos (sub_pos.mpr hs.2) (add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ)<3/16)
      (by linarith : 0 ≤ x + 3/16)), mul_pos (sub_pos.mpr hs.2) (by linarith : 0 < x+3/16)]
  have h := transverse_step 1 (1/2) (1/2) (11/10) (3/16) (1/8) x x (hm ▸ hp.ne')
  rw [hm] at h
  constructor
  · convert h.1 using 1
    ring
  · convert h.2 using 1
    ring

theorem table85_one_step_expansion (x : ℝ) (hx : 0 < x) (hx' : x < 3/16) :
    (28/27) * ((perturbed (1/8) x x).pA-1/2) ≤
      (step table85Fitness (3/16) (perturbed (1/8) x x)).pA-1/2 := by
  have h := (table85_transverse_gain x (by simpa [abs_of_pos hx] using hx')).1
  rw [h, (perturbed_marginals (1/8) x x).2.1]
  have hb : 0 < 27/32-(4/5)*x^2 := by nlinarith [mul_pos hx (sub_pos.mpr hx')]
  apply (le_div_iff₀ hb).2
  nlinarith [mul_nonneg hx.le (sq_nonneg x)]

def assocCoordinate (g : Gametes ℝ) : ℝ := (g.x11+g.x22-g.x12-g.x21)/4

theorem eq_perturbed_of_marginals (g : Gametes ℝ) (ht : g.total = 1) :
    g = perturbed (assocCoordinate g) ((g.pA-1/2)/2) ((g.pB-1/2)/2) := by
  cases g
  simp only [Gametes.total, Gametes.pA, Gametes.pB, assocCoordinate, perturbed,
    Gametes.mk.injEq] at *
  (repeat' apply And.intro) <;> linarith

private theorem table85_box_step (Z x : ℝ) (hZ₁ : 15/128 ≤ Z) (hZ₂ : Z ≤ 17/128)
    (hx : 0 < x) (hx' : x ≤ 1/16) :
    let g := step table85Fitness (3/16) (perturbed Z x x)
    g.total = 1 ∧ g.pA = g.pB ∧ (101/100)*(2*x) ≤ g.pA-1/2 := by
  let g := step table85Fitness (3/16) (perturbed Z x x)
  have hM : perturbedMean 1 (1/2) (1/2) (11/10) Z x x =
      31/40+(22/5)*Z^2-(4/5)*x^2 := by norm_num [perturbedMean, mean, interaction]; ring
  have hx2 : x^2 ≤ (1/16 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ 1/16+x by linarith)]
  have hZ2 : Z^2 ≤ (17/128 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hZ₂) (show 0 ≤ 17/128+Z by linarith)]
  have hm : 0 < perturbedMean 1 (1/2) (1/2) (11/10) Z x x := by
    rw [hM]
    nlinarith [sq_nonneg Z]
  have hm' : perturbedMean 1 (1/2) (1/2) (11/10) Z x x ≤ 853/1000 := by
    rw [hM]
    nlinarith [sq_nonneg x]
  have h := transverse_step 1 (1/2) (1/2) (11/10) (3/16) Z x x hm.ne'
  have hg : ∀ j, 0 ≤ vector (perturbed Z x x) j := by
    intro j
    fin_cases j <;> norm_num [vector, perturbed] <;> linarith
  have ht := (step_simplex table85Fitness (3/16) (perturbed Z x x) hg
    (perturbed_marginals Z x x).1
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [table85Fitness, fitness])
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [table85Fitness, fitness])
    (by rfl) (by norm_num) (by norm_num)
    (by rw [multiMeanFit_perturbed]; exact hm)).2
  refine ⟨ht, ?_, ?_⟩
  · have he : g.pA-1/2 = g.pB-1/2 := h.1.trans h.2.symm
    linarith
  · rw [h.1]
    apply (le_div_iff₀ hm).2
    have hp : (101/100 : ℝ)*2*perturbedMean 1 (1/2) (1/2) (11/10) Z x x ≤ 3/2+2*Z := by
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hp hx.le]

theorem table85_transverse_escape (x : ℝ) (hx : 0 < x) (hx' : x < 1/16) :
    let g (n : ℕ) := (step table85Fitness (3/16))^[n] (perturbed (1/8) x x)
    (∀ i, 0 < vector (g 0) i) ∧
      ∃ n, assocCoordinate (g n) < 15/128 ∨ 17/128 < assocCoordinate (g n) ∨ 5/8 < (g n).pA := by
  refine ⟨(table85_feasible_perturbation x (by rw [abs_of_pos hx]; linarith)).1, ?_⟩
  let g (n : ℕ) := (step table85Fitness (3/16))^[n] (perturbed (1/8) x x)
  change ∃ n, assocCoordinate (g n) < 15/128 ∨ 17/128 < assocCoordinate (g n) ∨ 5/8 < (g n).pA
  by_contra! h
  let X (n : ℕ) := ((g n).pA-1/2)/2
  have hbound (n : ℕ) : X n ≤ 1/16 := by
    dsimp [X]
    linarith [(h n).2.2]
  have hh (n : ℕ) :
      (g n).total=1 ∧ (g n).pA=(g n).pB ∧ ((101/100 : ℝ)^n)*x ≤ X n := by
    induction n with
    | zero =>
      have h0 := perturbed_marginals (1/8) x x
      refine ⟨h0.1, ?_, ?_⟩
      · change (perturbed (1/8) x x).pA = (perturbed (1/8) x x).pB
        rw [h0.2.1,h0.2.2]
      · change ((101/100 : ℝ)^0)*x ≤ ((perturbed (1/8) x x).pA-1/2)/2
        rw [h0.2.1]
        norm_num
    | succ n ih =>
      obtain ⟨ht,he,hx_n⟩ := ih
      have hp : 0 < X n := (mul_pos (by positivity) hx).trans_le hx_n
      have hg : g n = perturbed (assocCoordinate (g n)) (X n) (X n) := by
        unfold X
        have hh := eq_perturbed_of_marginals (g n) ht
        rw [← he] at hh
        exact hh
      have hstep : g (n+1) = step table85Fitness (3/16) (g n) :=
        Function.iterate_succ_apply' _ n _
      have hnext := table85_box_step (assocCoordinate (g n)) (X n)
        (h n).1 (h n).2.1 hp (hbound n)
      have heq : step table85Fitness (3/16)
          (perturbed (assocCoordinate (g n)) (X n) (X n)) = g (n+1) := by
        rw [hstep]
        exact congrArg (step table85Fitness (3/16)) hg.symm
      dsimp only at hnext
      rw [heq] at hnext
      refine ⟨hnext.1,hnext.2.1,?_⟩
      have hin := mul_le_mul_of_nonneg_left hx_n (show 0 ≤ (101/100 : ℝ) by norm_num)
      rw [pow_succ]
      dsimp [X] at *
      linarith [hnext.2.2, hin]
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((1/16 : ℝ)/x) (show 1 < (101/100 : ℝ) by norm_num)
  exact (not_lt_of_ge ((hh n).2.2.trans (hbound n))) ((div_lt_iff₀ hx).mp hn)

end Rhone.Dynamics.LewontinKojima
