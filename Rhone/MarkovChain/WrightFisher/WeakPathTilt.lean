/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.WrightFisher.Information
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Uniform weak-selection expansion of the actual Wright--Fisher path likelihood -/

@[expose] public section

namespace Rhone.MarkovChain

open Set Filter Topology

theorem wfLogNormalizer_derivative {x : ℝ} (hx : x ∈ Icc 0 1) (t : ℝ) :
    HasDerivAt (fun s => Real.log (wfSelectionNormalizer s x)) (wfSelectedFrequency t x) t := by
  have hz : HasDerivAt (fun s => wfSelectionNormalizer s x) (Real.exp t*x) t := by
    simpa only [wfSelectionNormalizer] using ((Real.hasDerivAt_exp t).mul_const x).const_add (1-x)
  exact hz.log (wfSelectionNormalizer_pos t hx).ne'

theorem wfSelectedFrequency_derivative {x : ℝ} (hx : x ∈ Icc 0 1) (t : ℝ) :
    HasDerivAt (fun s => wfSelectedFrequency s x) (wfSelectedFrequency t x*(1-wfSelectedFrequency t x)) t := by
  have h := (Real.hasDerivAt_exp t).mul_const x
  have hz := h.const_add (1-x)
  have e := h.div hz (wfSelectionNormalizer_pos t hx).ne'
  convert e using 1
  · funext z; rfl
  · unfold wfSelectedFrequency wfSelectionNormalizer
    field_simp [show 1-x+Real.exp t*x ≠ 0 from (wfSelectionNormalizer_pos t hx).ne']

private theorem scalar_derivative_bound (F D : ℝ → ℝ) (t M : ℝ)
    (hf : ∀ z, HasDerivAt F (D z) z) (hD : ∀ z, |z| ≤ |t| → |D z| ≤ M) :
    |F t-F 0| ≤ M*|t| := by
  have hzero : (0:ℝ) ∈ Icc (-|t|) |t| := ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩
  have ht : t ∈ Icc (-|t|) |t| := abs_le.mp le_rfl
  simpa only [Real.norm_eq_abs,sub_zero] using
    (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (hf z).hasDerivWithinAt) (fun z hz => hD z (abs_le.mpr hz)) hzero ht

theorem wfSelectedFrequency_move {x : ℝ} (hx : x ∈ Icc 0 1) (t : ℝ) :
    |wfSelectedFrequency t x-x| ≤ |t| := by
  have h := scalar_derivative_bound _ _ t 1 (wfSelectedFrequency_derivative hx) (fun z _ => by
    have hp := wfSelectedFrequency_mem z hx
    rw [abs_of_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))]
    exact (mul_le_of_le_one_right hp.1 (by linarith [hp.1])).trans hp.2)
  simpa [wfSelectedFrequency,wfSelectionNormalizer] using h

theorem wfSelectedFrequency_linear_error {x : ℝ} (hx : x ∈ Icc 0 1) (t : ℝ) :
    |wfSelectedFrequency t x-x-t*(x*(1-x))| ≤ |t|^2 := by
  let F z := wfSelectedFrequency z x-x-z*(x*(1-x))
  have hF (z : ℝ) : HasDerivAt F (wfSelectedFrequency z x*(1-wfSelectedFrequency z x)-x*(1-x)) z := by
    simpa [F] using ((wfSelectedFrequency_derivative hx z).sub_const x).fun_sub ((hasDerivAt_id z).mul_const (x*(1-x)))
  have h := scalar_derivative_bound _ _ t |t| hF (fun z hz => by
    let p := wfSelectedFrequency z x
    have hp := wfSelectedFrequency_mem z hx
    change |p*(1-p)-x*(1-x)| ≤ |t|
    rw [show p*(1-p)-x*(1-x)=(p-x)*(1-(p+x)) by ring,abs_mul]
    have hpx : |1-(p+x)| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2,hx.2],by linarith [hp.1,hx.1]⟩
    exact (mul_le_of_le_one_right (abs_nonneg _) hpx).trans ((wfSelectedFrequency_move hx z).trans hz))
  simpa [F,wfSelectedFrequency,wfSelectionNormalizer,pow_two] using h

theorem wfLogNormalizer_quadratic_error {x : ℝ} (hx : x ∈ Icc 0 1) (t : ℝ) :
    |Real.log (wfSelectionNormalizer t x)-t*x-t^2*(x*(1-x))/2| ≤ |t|^3 := by
  let F z := Real.log (wfSelectionNormalizer z x)-z*x-z^2*(x*(1-x))/2
  have hF (z : ℝ) : HasDerivAt F (wfSelectedFrequency z x-x-z*(x*(1-x))) z := by
    have h := ((wfLogNormalizer_derivative hx z).sub ((hasDerivAt_id z).mul_const x)).sub
      ((((hasDerivAt_id z).pow 2).mul_const (x*(1-x))).div_const 2)
    convert h using 1
    · funext y; rfl
    · simp
      ring
  have h := scalar_derivative_bound _ _ t (|t|^2) hF (fun z hz =>
    (wfSelectedFrequency_linear_error hx z).trans (pow_le_pow_left₀ (abs_nonneg _) hz 2))
  simpa [F,wfSelectionNormalizer,pow_succ] using h

noncomputable def wfGridShare {N : ℕ} (i : Fin (N+1)) : ℝ := (i:ℝ)/N

theorem wfGridShare_mem {N : ℕ} (hN : 0 < N) (i : Fin (N+1)) : wfGridShare i ∈ Icc 0 1 := by
  exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),(div_le_one (by exact_mod_cast hN : (0:ℝ)<N)).mpr
    (by exact_mod_cast Fin.is_le i)⟩

noncomputable def wfWeakPathBudget {N : ℕ} (σ : ℝ) (z : ℕ → Fin (N+1)) (m : ℕ) :=
  σ*(wfGridShare (z m)-wfGridShare (z 0)) - σ^2/(2*N)*∑ k ∈ Finset.range m, wfGridShare (z k)*(1-wfGridShare (z k))

noncomputable def wfWeakPathLog {N : ℕ} (σ : ℝ) (z : ℕ → Fin (N+1)) (m : ℕ) :=
  wfPathLogRatio N (σ/N) m (z 0) (fun k => z (k.val+1))

theorem wfWeakRow_error {N : ℕ} (hN : 0 < N) (σ : ℝ) (i j : Fin (N+1)) :
    |wfSelectionLogRatio N (σ/N) i j - (σ*(wfGridShare j-wfGridShare i) -
      σ^2/(2*N)*(wfGridShare i*(1-wfGridShare i)))| ≤ |σ|^3/(N:ℝ)^2 := by
  let x := wfGridShare i
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h := wfLogNormalizer_quadratic_error (wfGridShare_mem hN i) (σ/N)
  have he : wfSelectionLogRatio N (σ/N) i j - (σ*(wfGridShare j-wfGridShare i) - σ^2/(2*N)*(x*(1-x))) =
      -(N:ℝ)*(Real.log (wfSelectionNormalizer (σ/N) x)-(σ/N)*x-(σ/N)^2*(x*(1-x))/2) := by
    unfold wfSelectionLogRatio
    change (σ/N)*(j:ℝ)-N*Real.log (wfSelectionNormalizer (σ/N) x) -
      (σ*((j:ℝ)/N-x)-σ^2/(2*N)*(x*(1-x))) = _
    field_simp
    ring
  rw [he,abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg N)]
  calc
    _ ≤ (N:ℝ)*|σ/N|^3 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg N)
    _ = _ := by rw [abs_div,show |(N:ℝ)| = (N:ℝ) from abs_of_nonneg (Nat.cast_nonneg N)]; field_simp

theorem wfWeakPath_error {N : ℕ} (hN : 0 < N) (σ : ℝ) (z : ℕ → Fin (N+1)) (m : ℕ) :
    |wfWeakPathLog σ z m - wfWeakPathBudget σ z m| ≤ m*(|σ|^3/(N:ℝ)^2) := by
  induction m generalizing z with
  | zero => simp [wfWeakPathLog,wfPathLogRatio,wfWeakPathBudget]
  | succ m ih =>
    let y k := z (k+1)
    have hlog : wfWeakPathLog σ z (m+1) = wfSelectionLogRatio N (σ/N) (z 0) (z 1) + wfWeakPathLog σ y m := rfl
    let step := σ*(wfGridShare (z 1)-wfGridShare (z 0)) - σ^2/(2*N)*(wfGridShare (z 0)*(1-wfGridShare (z 0)))
    have hbud : wfWeakPathBudget σ z (m+1) = step + wfWeakPathBudget σ y m := by
      unfold wfWeakPathBudget step
      rw [Finset.sum_range_succ']
      simp only [y]
      ring
    rw [hlog,hbud,show ∀ a b c d : ℝ, a+b-(c+d) = a-c+(b-d) by intros; ring]
    exact (abs_add_le _ _).trans (by
      have h0 : |wfSelectionLogRatio N (σ/N) (z 0) (z 1)-step| ≤ _ := wfWeakRow_error hN σ _ _
      have h1 := ih y
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith)

theorem wfLogNormalizer_support {x : ℝ} (hx : x ∈ Icc 0 1) (t : ℝ) :
    t*x ≤ Real.log (wfSelectionNormalizer t x) := by
  apply (Real.le_log_iff_exp_le (wfSelectionNormalizer_pos t hx)).mpr
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ t)
    (sub_nonneg.mpr hx.2) hx.1 (by ring : 1-x+x=1)
  simpa [wfSelectionNormalizer,smul_eq_mul,mul_comm] using h

theorem wfWeakPathLog_upper {N : ℕ} (hN : 0 < N) (σ : ℝ) (z : ℕ → Fin (N+1)) (m : ℕ) :
    wfWeakPathLog σ z m ≤ σ*(wfGridShare (z m)-wfGridShare (z 0)) := by
  induction m generalizing z with
  | zero => simp [wfWeakPathLog,wfPathLogRatio]
  | succ m ih =>
    let y k := z (k+1)
    have he : wfWeakPathLog σ z (m+1) = wfSelectionLogRatio N (σ/N) (z 0) (z 1) + wfWeakPathLog σ y m := rfl
    rw [he]
    have hrow : wfSelectionLogRatio N (σ/N) (z 0) (z 1) ≤ σ*(wfGridShare (z 1)-wfGridShare (z 0)) := by
      have h := mul_le_mul_of_nonneg_left (wfLogNormalizer_support (wfGridShare_mem hN (z 0)) (σ/N))
        (Nat.cast_nonneg N : (0:ℝ)≤N)
      change (σ/N)*(z 1:ℝ) - N*Real.log (wfSelectionNormalizer (σ/N) (wfGridShare (z 0))) ≤ _
      calc
        _ ≤ (σ/N)*(z 1:ℝ) - N*((σ/N)*wfGridShare (z 0)) := by linarith
        _ = _ := by unfold wfGridShare; field_simp [show (N:ℝ) ≠ 0 by exact_mod_cast hN.ne']
    have tail := ih y
    change wfWeakPathLog σ y m ≤ σ*(wfGridShare (z (m+1))-wfGridShare (z 1)) at tail
    linarith

theorem wfWeakPathMass_domination {N : ℕ} (hN : 0 < N) (σ : ℝ) (z : ℕ → Fin (N+1)) (m : ℕ) :
    (wfSelectedChain N (σ/N)).finitePathMass m (z 0) (fun k => z (k.val+1)) ≤
      (wfChain N).finitePathMass m (z 0) (fun k => z (k.val+1)) * Real.exp |σ| := by
  rw [wf_finitePathMass_tilt]
  apply mul_le_mul_of_nonneg_left _ ((wfChain N).finitePathMass_nonneg _ _ _)
  apply Real.exp_le_exp.mpr
  refine (wfWeakPathLog_upper hN σ z m).trans ?_
  have hi := wfGridShare_mem hN (z 0)
  have hj := wfGridShare_mem hN (z m)
  have hd : |wfGridShare (z m)-wfGridShare (z 0)| ≤ 1 := abs_le.mpr ⟨by linarith [hj.1,hi.2],by linarith [hj.2,hi.1]⟩
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hd)

end Rhone.MarkovChain
