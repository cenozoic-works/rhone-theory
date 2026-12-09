/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.WrightFisher.WeakPathTilt
public import Rhone.MarkovChain.WrightFisher.EndpointFisher

/-! # Opposite signs of weak selection and the information in the endpoint -/

@[expose] public section
namespace Rhone.Statistics
open Rhone.MarkovChain Filter Topology

noncomputable def wfSignError (σ : ℝ) (N m : ℕ) : ℝ := 2*m*(|σ|^3/(N:ℝ)^2)

theorem wfWeak_sign_log_error {N : ℕ} (hN : 0 < N) (σ : ℝ) (z : ℕ → Fin (N+1)) (m : ℕ) :
    |wfWeakPathLog σ z m - wfWeakPathLog (-σ) z m -
      2*σ*(wfGridShare (z m)-wfGridShare (z 0))| ≤ wfSignError σ N m := by
  have hp := wfWeakPath_error hN σ z m
  have hn := wfWeakPath_error hN (-σ) z m
  rw [abs_neg] at hn
  have he : wfWeakPathBudget σ z m-wfWeakPathBudget (-σ) z m =
      2*σ*(wfGridShare (z m)-wfGridShare (z 0)) := by unfold wfWeakPathBudget; ring
  rw [← he,show ∀ a b c d : ℝ, a-b-(c-d)=(a-c)-(b-d) by intros; ring]
  exact (abs_sub _ _).trans ((add_le_add hp hn).trans_eq (by unfold wfSignError; ring))

theorem wfWeak_sign_path_sandwich {N : ℕ} (hN : 0 < N) (σ : ℝ) (m : ℕ) (i : Fin (N+1))
    (ω : Fin m → Fin (N+1)) :
    let ℓ := 2*σ*(wfGridShare (FinChain.finitePathEndpoint i ω)-wfGridShare i)
    let p := (wfSelectedChain N (σ/N)).finitePathMass m i ω
    let q := (wfSelectedChain N ((-σ)/N)).finitePathMass m i ω
    Real.exp (ℓ-wfSignError σ N m)*q ≤ p ∧ p ≤ Real.exp (ℓ+wfSignError σ N m)*q := by
  let z (k : ℕ) := if h : k ≤ m then (Fin.cons i ω : Fin (m+1) → Fin (N+1)) ⟨k,by omega⟩ else i
  have hz : z 0 = i := by simp [z]
  have he : z m = FinChain.finitePathEndpoint i ω := by simp [z,FinChain.finitePathEndpoint,Fin.last]
  have hw : (fun k : Fin m => z (k.val+1))=ω := by
    funext k
    have hk : k.val+1 ≤ m := k.isLt
    simp only [z,dite_eq_left hk]
    calc
      _ = (Fin.cons i ω : Fin (m+1) → Fin (N+1)) k.succ := by
        apply congrArg (Fin.cons i ω : Fin (m+1) → Fin (N+1))
        apply Fin.ext
        simp
      _ = _ := Fin.cons_succ (α := fun _ : Fin (m+1) => Fin (N+1)) i ω k
  have h := abs_le.mp (wfWeak_sign_log_error hN σ z m)
  simp only [wfWeakPathLog,hz,he,hw] at h
  dsimp only
  rw [wf_finitePathMass_tilt,wf_finitePathMass_tilt]
  have hm := (wfChain N).finitePathMass_nonneg m i ω
  constructor
  · rw [mul_left_comm,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hm
    apply Real.exp_le_exp.mpr
    linarith only [h.1]
  · rw [mul_left_comm (Real.exp _) _ _,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hm
    apply Real.exp_le_exp.mpr
    linarith only [h.2]

theorem wfSignError_tendsto (σ : ℝ) (m : ℕ → ℕ) (T : ℝ)
    (h : ∀ᶠ N : ℕ in atTop, (m N : ℝ) ≤ N*T) :
    Tendsto (fun N => wfSignError σ N (m N)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun N => by unfold wfSignError; positivity) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (2*T*|σ|^3))
  filter_upwards [h,eventually_ge_atTop 1] with N hm hN
  have hn : (0:ℝ)<N := Nat.cast_pos.mpr hN
  unfold wfSignError
  calc
    _ ≤ 2*(N*T)*(|σ|^3/(N:ℝ)^2) := by gcongr
    _ = _ := by field_simp

theorem wfWeak_sign_endpoint_sandwich {N : ℕ} (hN : 0 < N) (σ : ℝ) (m : ℕ)
    (i j : Fin (N+1)) :
    let L := 2*σ*(wfGridShare j-wfGridShare i)
    let p := ((wfSelectedChain N (σ/N)).endpointLaw m i).mass j
    let q := ((wfSelectedChain N ((-σ)/N)).endpointLaw m i).mass j
    Real.exp (L-wfSignError σ N m)*q ≤ p ∧ p ≤ Real.exp (L+wfSignError σ N m)*q := by
  let P := wfSelectedChain N (σ/N)
  let Q := wfSelectedChain N ((-σ)/N)
  let L := 2*σ*(wfGridShare j-wfGridShare i)
  let E := wfSignError σ N m
  let mass (C : FinChain (Fin (N+1))) (ω : Fin m → Fin (N+1)) :=
    if FinChain.finitePathEndpoint i ω = j then C.finitePathMass m i ω else 0
  change Real.exp (L-E)*(∑ ω, mass Q ω) ≤ ∑ ω, mass P ω ∧
    (∑ ω, mass P ω) ≤ Real.exp (L+E)*(∑ ω, mass Q ω)
  have h (ω : Fin m → Fin (N+1)) :
      Real.exp (L-E)*mass Q ω ≤ mass P ω ∧ mass P ω ≤ Real.exp (L+E)*mass Q ω := by
    by_cases he : FinChain.finitePathEndpoint i ω=j
    · simpa only [mass,ite_eq_left he,L,E,P,Q,he] using wfWeak_sign_path_sandwich hN σ m i ω
    · simp [mass,he]
  rw [Finset.mul_sum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun ω _ => (h ω).1), Finset.sum_le_sum (fun ω _ => (h ω).2)⟩

theorem wfWeak_sign_conditional_history_le {N : ℕ} (hN : 0 < N) (σ : ℝ) (m : ℕ)
    (i : Fin (N+1)) (ω : Fin m → Fin (N+1)) :
    let P := wfSelectedChain N (σ/N)
    let Q := wfSelectedChain N ((-σ)/N)
    let j := FinChain.finitePathEndpoint i ω
    0 < (Q.endpointLaw m i).mass j →
      P.finitePathMass m i ω/(P.endpointLaw m i).mass j ≤ Real.exp (2*wfSignError σ N m) *
        (Q.finitePathMass m i ω/(Q.endpointLaw m i).mass j) := by
  dsimp only
  intro hq
  let P := wfSelectedChain N (σ/N)
  let Q := wfSelectedChain N ((-σ)/N)
  let j := FinChain.finitePathEndpoint i ω
  let p := (P.endpointLaw m i).mass j
  let q := (Q.endpointLaw m i).mass j
  let v := Q.finitePathMass m i ω
  let u := P.finitePathMass m i ω
  let L := 2*σ*(wfGridShare j-wfGridShare i)
  let E := wfSignError σ N m
  have h1 : u ≤ Real.exp (L+E)*v := (wfWeak_sign_path_sandwich hN σ m i ω).2
  have h2 : Real.exp (L-E)*q ≤ p := (wfWeak_sign_endpoint_sandwich hN σ m i j).1
  have hp : 0 < p := (mul_pos (Real.exp_pos _) hq).trans_le h2
  have hv : 0 ≤ v := Q.finitePathMass_nonneg _ _ _
  change u/p ≤ Real.exp (2*E)*(v/q)
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hp hq).mpr
  calc
    u*q ≤ (Real.exp (L+E)*v)*q := mul_le_mul_of_nonneg_right h1 hq.le
    _ = (Real.exp (2*E)*v)*(Real.exp (L-E)*q) := by
      rw [show L+E=2*E+(L-E) by ring,Real.exp_add]
      ring
    _ ≤ (Real.exp (2*E)*v)*p := mul_le_mul_of_nonneg_left h2 (mul_nonneg (Real.exp_pos _).le hv)

theorem wfWeak_sign_endpoint_test_bounds {N : ℕ} (hN : 0 < N) (σ : ℝ) (m : ℕ)
    (i : Fin (N+1)) (f : Fin (N+1) → ℝ) (hf : ∀ j, 0 ≤ f j) :
    let P := wfSelectedChain N (σ/N)
    let Q := wfSelectedChain N ((-σ)/N)
    let g j := Real.exp (2*σ*(wfGridShare j-wfGridShare i))*f j
    Real.exp (-wfSignError σ N m)*Q.expectN m g i ≤ P.expectN m f i ∧
      P.expectN m f i ≤ Real.exp (wfSignError σ N m)*Q.expectN m g i := by
  let P := wfSelectedChain N (σ/N)
  let Q := wfSelectedChain N ((-σ)/N)
  let L (j : Fin (N+1)) := 2*σ*(wfGridShare j-wfGridShare i)
  let E := wfSignError σ N m
  let g j := Real.exp (L j)*f j
  change Real.exp (-E)*Q.expectN m g i ≤ P.expectN m f i ∧
    P.expectN m f i ≤ Real.exp E*Q.expectN m g i
  simp only [FinChain.expectN_apply,Finset.mul_sum]
  have h (j : Fin (N+1)) := wfWeak_sign_endpoint_sandwich hN σ m i j
  simp only [FinChain.endpointLaw_mass_eq_stepN] at h
  constructor
  · apply Finset.sum_le_sum
    intro j _
    have hj : Real.exp (L j-E)*Q.stepN m i j ≤ P.stepN m i j := (h j).1
    have h' := mul_le_mul_of_nonneg_right hj (hf j)
    rw [sub_eq_add_neg,Real.exp_add] at h'
    dsimp only [g]
    linarith only [h']
  · apply Finset.sum_le_sum
    intro j _
    have hj : P.stepN m i j ≤ Real.exp (L j+E)*Q.stepN m i j := (h j).2
    have h' := mul_le_mul_of_nonneg_right hj (hf j)
    rw [Real.exp_add] at h'
    dsimp only [g]
    linarith only [h']

end Rhone.Statistics
