/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.LinkedSelection.HillRobertsonDiploid

/-! # Comparing additive diploid fixation with one-generation bounds

Durrett, *Probability Models for DNA Sequence Evolution*, §8.3, equations (8.11)–(8.12).
The comparison is for the finite equal-effect chain, including the labelled fixation event.
-/

@[expose] public section

namespace Rhone.MarkovChain.DiploidFixationBarriers

open Filter Finset
open scoped Topology

/-- The row generating function of a binomial generation. -/
theorem binomial_pgf (m : ℕ) (p z : ℝ) :
    (∑ j : Fin (m + 1), binomRow m p j * z ^ (j : ℕ)) = (p*z + (1-p))^m := by
  rw [Fin.sum_univ_eq_sum_range (fun j => binomRow m p j * z ^ j) (m+1), add_pow]
  exact sum_congr rfl fun j _ => by simp only [binomRow, mul_pow]; ring

/-- A one-step comparison extends to all times until entrance into a closed boundary. -/
theorem compare_of_boundary {S : Type*} [Fintype S] [DecidableEq S]
    (C : FinChain S) (A : Finset S) (hc : C.IsClosedSet A) (hr : C.Reaches A)
    (f g : S → ℝ) (hf : ∀ x, f x ≤ C.expect f x) (hg : ∀ x, C.expect g x ≤ g x)
    (hb : ∀ x ∈ A, f x = g x) (x : S) : f x ≤ g x := by
  let d := f - g
  have hzero : ∀ y ∈ A, d y = 0 := fun y hy => sub_eq_zero.mpr (hb y hy)
  have hstep (y : S) : d y ≤ C.expect d y := by
    dsimp only [d]
    rw [C.expect_sub_fun, Pi.sub_apply, Pi.sub_apply]
    exact sub_le_sub (hf y) (hg y)
  have hiter (n : ℕ) : d x ≤ C.expectN n d x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [FinChain.expectN_succ']
      exact ih.trans (C.expectN_mono n hstep x)
  let K := ∑ y, |d y|
  have hK (y : S) : |d y| ≤ K :=
    single_le_sum (f := fun z => |d z|) (fun z _ => abs_nonneg _) (mem_univ y)
  have hbound (n : ℕ) : d x ≤ K * C.survival A n x :=
    (hiter n).trans ((le_abs_self _).trans (C.abs_expectN_le_survival hzero hK n x))
  have hlim : Tendsto (fun n => K * C.survival A n x) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hc.tendsto_survival hr x).const_mul K
  exact sub_nonpos.mp (ge_of_tendsto' hlim hbound)

/-- Convert subharmonic and superharmonic test curves for the diploid count chain
into bounds on fixation of the focal haplotype, uniformly over both label counts. -/
theorem focal_fixation_between {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s)
    (l u : Fin (2 * N + 1) → ℝ) (hl0 : l 0 = 0) (hu0 : u 0 = 0)
    (hl1 : l (Fin.last (2 * N)) = 1) (hu1 : u (Fin.last (2 * N)) = 1) :
    let C := diploidSelectedCountChain N (1+2*s) (1+s) 1
      (by positivity) (by positivity) (by norm_num)
    (∀ j, l j ≤ C.expect l j) → (∀ j, C.expect u j ≤ u j) →
    ∀ i : EqualEffectCount (2*N),
      ((equalEffectCountChain C).pathLaw i).real {ω | ∃ n, ω n = equalEffectAllFocal (2*N)} ∈
        Set.Icc (l i.1 * equalEffectRatio i) (u i.1 * equalEffectRatio i) := by
  intro C hl hu i
  have hb := diploidSelectedCountChain_boundary hN (1+2*s) (1+s) 1
    (by positivity) (by positivity) (by norm_num)
  have hf := (fixation_prob_wf_diploid_selection N hN (1+2*s) (1+s) 1
    (by positivity) (by positivity) (by norm_num)).2.1
  let f := C.enterProb {Fin.last (2*N)}
  have hfix : C.expect f = f := hf.1
  have h0 : f 0 = 0 := hf.2.2 0 (by simp)
  have h1 : f (Fin.last (2*N)) = 1 := hf.2.1 _ (by simp)
  have lower : l i.1 ≤ f i.1 := by
    apply compare_of_boundary C _ hb.1.isClosedSet hb.2 l f hl (fun j => (congrFun hfix j).le)
    intro j hj
    rcases mem_fixationBoundary.mp hj with rfl | rfl
    · exact hl0.trans h0.symm
    · exact hl1.trans h1.symm
  have upper : f i.1 ≤ u i.1 := by
    apply compare_of_boundary C _ hb.1.isClosedSet hb.2 f u (fun j => (congrFun hfix j).ge) hu
    intro j hj
    rcases mem_fixationBoundary.mp hj with rfl | rfl
    · exact h0.trans hu0.symm
    · exact h1.trans hu1.symm
  rw [diploid_equalEffect_focal_fixation hN hs i]
  exact ⟨mul_le_mul_of_nonneg_right lower (equalEffectRatio_mem i).1,
    mul_le_mul_of_nonneg_right upper (equalEffectRatio_mem i).1⟩

end Rhone.MarkovChain.DiploidFixationBarriers
