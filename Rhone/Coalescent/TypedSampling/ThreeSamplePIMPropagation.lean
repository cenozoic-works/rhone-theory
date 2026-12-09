/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TypedSampling.ThreeSamplePIMContrast
public import Rhone.Coalescent.TwoLocusSampling
public import Rhone.Coalescent.TypedAncestralChain.Dynkin

/-! # Finite-state propagation of the three-sample contrast equations -/

@[expose] public section
namespace Rhone.Coalescent.TypedAncestralChain

open Finset TwoLocusGenealogy Filter Topology

private theorem uniform_adm {a b ρ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hρ : 0 ≤ ρ) :
    Adm a b ρ (fun _ : Fin 4 => 1 / 4) (fun _ : Fin 4 => 1 / 4) := by
  exact ⟨ha,hb,hρ,fun _ => by norm_num,fun _ => by norm_num,by norm_num,by norm_num⟩

private theorem sum_transS_mul_lift {a b ρ : ℝ} (ψ : Finset (Lin 3) → ℝ)
    (s : TS 3 4 4) (hh : WFT s.st) :
    (∑ t, transS a b ρ (fun _ => 1 / 4) (fun _ => 1 / 4) s t *
      triplePIMContrastLift ψ t.st) =
      if 0 < dtot a b ρ s.st.1 then
        assignedTripleContrast s.st.2.1 * assignedTripleContrast s.st.2.2 *
          (triplePIMContrastStep a b ρ ψ s.st.1 / dtot a b ρ s.st.1)
      else triplePIMContrastLift ψ s.st := by
  classical
  by_cases h : 0 < dtot a b ρ s.st.1
  · rw [ite_eq_left h]
    let v := triplePIMContrastLift ψ
    have he : (∑ t, transS a b ρ (fun _ => 1 / 4) (fun _ => 1 / 4) s t * v t.st) =
        ∑ t : TSt 3 4 4, transT a b ρ (fun _ => 1 / 4) (fun _ => 1 / 4) s.st t * v t :=
      Fintype.sum_equiv TS.equivTSt _ _ fun _ => rfl
    rw [he]
    simp_rw [transT_of_dtot_pos h, div_mul_eq_mul_div, mul_comm _ (v _)]
    rw [← sum_div, stepT_sum]
    have hv : (fun t' : TSt 3 4 4 =>
        ∑ t, v t * (if t' = t then (1 : ℝ) else 0)) = v := by
      funext t
      simp
    rw [hv, stepT_triplePIMContrastLift a b ρ ψ s.st hh, mul_div_assoc]
  · rw [ite_eq_right h]
    have hz : ¬ 0 < dtotS a b ρ s := h
    simp [transS_of_nonpos hz]

private theorem transS_zero_off_wft {a b ρ : ℝ}
    {s t : TS 3 4 4} (hs : WFT s.st) (ht : ¬ WFT t.st) :
    transS a b ρ (fun _ => 1 / 4) (fun _ => 1 / 4) s t = 0 := by
  classical
  by_cases hd : 0 < dtot a b ρ s.st.1
  · rw [transS, transT_of_dtot_pos hd]
    have h0 (v : TSt 3 4 4) (hv : WFT v) : (if v = t.st then (1 : ℝ) else 0) = 0 :=
      ite_eq_right (fun (he : v = t.st) => ht (he ▸ hv))
    have hc : (∑ p ∈ s.st.1, ∑ q ∈ s.st.1.erase p,
        if ((coalL s.st.1 p q, s.st.2.1, s.st.2.2) : TSt 3 4 4) = t.st then (1 : ℝ) else 0) = 0 :=
      sum_eq_zero fun p hp => sum_eq_zero fun q hq => h0 _ (hs.coal hp hq)
    have ha : (∑ p ∈ carA s.st.1, ∑ i : Fin 4, (1 / 4 : ℝ) *
        (if ((mutAL s.st.1 p, setT s.st.2.1 p.1 i, s.st.2.2) : TSt 3 4 4) = t.st
          then (1 : ℝ) else 0)) = 0 :=
      sum_eq_zero fun p hp => sum_eq_zero fun i _ => by
        rw [h0 _ (hs.mutA (mem_carA.mp hp).1 i), mul_zero]
    have hb : (∑ p ∈ carB s.st.1, ∑ j : Fin 4, (1 / 4 : ℝ) *
        (if ((mutBL s.st.1 p, s.st.2.1, setT s.st.2.2 p.2 j) : TSt 3 4 4) = t.st
          then (1 : ℝ) else 0)) = 0 :=
      sum_eq_zero fun p hp => sum_eq_zero fun j _ => by
        rw [h0 _ (hs.mutB (mem_carB.mp hp).1 j), mul_zero]
    have hr : (∑ p ∈ carC s.st.1,
        if ((recL s.st.1 p, s.st.2.1, s.st.2.2) : TSt 3 4 4) = t.st then (1 : ℝ) else 0) = 0 :=
      sum_eq_zero fun p hp => h0 _ (hs.recomb (mem_carC.mp hp).1
        (mem_carC.mp hp).2.1 (mem_carC.mp hp).2.2)
    rw [stepT,hc,ha,hb,hr]
    simp
  · rw [transS_of_nonpos hd]
    exact ite_eq_right (fun (e : t = s) => ht (e.symm ▸ hs))

private theorem mstep_congr_on_wft {a b ρ : ℝ}
    {u v : TS 3 4 4 → ℝ} (he : ∀ s, WFT s.st → u s = v s) (k : ℕ)
    (s : TS 3 4 4) (hs : WFT s.st) :
    mstep a b ρ (fun _ => 1 / 4) (fun _ => 1 / 4) k u s =
      mstep a b ρ (fun _ => 1 / 4) (fun _ => 1 / 4) k v s := by
  classical
  induction k generalizing s with
  | zero => exact he s hs
  | succ k ih =>
    rw [mstep_succ, mstep_succ]
    apply sum_congr rfl
    intro t _
    by_cases ht : WFT t.st
    · rw [ih t ht]
    · rw [transS_zero_off_wft hs ht, zero_mul, zero_mul]

theorem weighted_qProb_eq_of_triplePIMContrast_solution {a b ρ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hρ : 0 ≤ ρ) (ψ : Finset (Lin 3) → ℝ)
    (h0 : ψ ∅ = 1)
    (hψ : ∀ L, WF L → triplePIMContrastStep a b ρ ψ L = dtot a b ρ L * ψ L) :
    (∑ w, tripleContrastWeight w * qProb a b ρ (fun _ => 1 / 4)
        (fun _ => 1 / 4) (cSample w.1 w.2)) = ψ (fullState 3) := by
  classical
  let π : Fin 4 → ℝ := fun _ => 1 / 4
  let M := mstep (n := 3) a b ρ π π
  let u (s : TS 3 4 4) := triplePIMContrastLift ψ s.st
  let v (s : TS 3 4 4) :=
    triplePIMContrastLift (fun L => if L = ∅ then 1 else 0) s.st
  let d (s : TS 3 4 4) := if WFT s.st then u s - v s else 0
  let h := uniform_adm ha.le hb.le hρ
  let s₀ : TS 3 4 4 := ⟨initT 3 4 4⟩
  have h₀ : WFT s₀.st := initT_wft
  have hkeep (k : ℕ) (s : TS 3 4 4) (hs : WFT s.st) : M k u s = u s := by
    induction k generalizing s with
    | zero => rfl
    | succ k ih =>
      change (∑ t, transS a b ρ π π s t * M k u t) = _
      rw [show (∑ t, transS a b ρ π π s t * M k u t) =
          ∑ t, transS a b ρ π π s t * u t from sum_congr rfl (fun t _ => by
        by_cases ht : WFT t.st
        · rw [ih t ht]
        · rw [transS_zero_off_wft hs ht, zero_mul, zero_mul])]
      unfold u π
      rw [sum_transS_mul_lift ψ s hs]
      split_ifs with hp
      · rw [hψ _ hs.wf, mul_comm (dtot a b ρ _), mul_div_cancel_right₀ _ hp.ne']
        rfl
      · rfl
  have hv (k : ℕ) (s : TS 3 4 4) (hs : WFT s.st) :
      M k v s = triplePIMContrastLift (triplePIMContrastIterate a b ρ k) s.st := by
    induction k generalizing s with
    | zero => rfl
    | succ k ih =>
      have hh : (∑ t, transS a b ρ π π s t * M k v t) =
          ∑ t, transS a b ρ π π s t *
            triplePIMContrastLift (triplePIMContrastIterate a b ρ k) t.st := by
        apply sum_congr rfl
        intro t _
        by_cases ht : WFT t.st
        · rw [ih t ht]
        · rw [transS_zero_off_wft hs ht, zero_mul, zero_mul]
      change (∑ t, transS a b ρ π π s t * M k v t) = _
      rw [hh]
      unfold π
      rw [sum_transS_mul_lift _ s hs]
      by_cases hp : 0 < dtot a b ρ s.st.1
      · simp [hp, triplePIMContrastIterate, triplePIMContrastLift]
      · have hemp : s.st.1 = ∅ := by
          by_contra he
          exact hp (dtot_pos ha hb hρ hs.wf (nonempty_iff_ne_empty.mpr he))
        have he (j : ℕ) : triplePIMContrastIterate a b ρ j ∅ = 1 := by
          cases j <;> simp [triplePIMContrastIterate, dtot_empty]
        unfold triplePIMContrastLift
        simp [hemp, he, dtot_empty]
  have hdiff (n : ℕ) :
      M n d s₀ = ψ (fullState 3) - triplePIMContrastIterate a b ρ n (fullState 3) := by
    have he := mstep_congr_on_wft (a := a) (b := b) (ρ := ρ) (u := d) (v := fun s => u s - v s)
      (fun t ht => ite_eq_left ht) n s₀ h₀
    change M n d s₀ = M n (fun t => u t - v t) s₀ at he
    have hsub : M n (fun t => u t - v t) s₀ = M n u s₀ - M n v s₀ :=
      mstep_sub n u v s₀
    rw [he, hsub, hkeep n s₀ h₀, hv n s₀ h₀]
    simp only [u, s₀, initT, noneT, triplePIMContrastLift, assignedTripleContrast,
      Option.elim_none, prod_const_one, one_mul]
  obtain ⟨C,hC⟩ := Finite.exists_max (fun t => |d t|)
  have hbound (t : TS 3 4 4) (_ : WF t.st.1) : |d t| ≤ |d C| * indNot t := by
    by_cases hz : t.st.1 = ∅
    · rw [indNot, ite_eq_left hz, mul_zero]
      by_cases ht : WFT t.st
      · simp [d,ht,u,v,triplePIMContrastLift,hz,h0]
      · simp [d,ht]
    · simpa [indNot, hz] using hC t
  obtain ⟨N,hN⟩ := uniform_horizon (n := 3) h ha hb
  have hNpos : 0 < N := by
    by_contra hn
    have hn0 : N = 0 := by omega
    have hh := hN s₀ h₀.wf
    rw [hn0, surv, mstep_zero, indNot] at hh
    have he : s₀.st.1 ≠ ∅ := by decide
    rw [ite_eq_right he] at hh
    norm_num at hh
  have herr (k : ℕ) : |ψ (fullState 3) - triplePIMContrastIterate a b ρ (k * N) (fullState 3)| ≤
      |d C| * (1 / 2 : ℝ) ^ k := by
    rw [← hdiff]
    refine (abs_mstep_le h _ d s₀).trans ((mstep_le_mul h _ hbound h₀.wf).trans ?_)
    exact mul_le_mul_of_nonneg_left (surv_pow_le h hN k h₀.wf) (abs_nonneg _)
  have hNlim : Tendsto (fun k : ℕ => k * N) atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop j] with k hk
    exact hk.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left k hNpos)
  have hlim := (triplePIMContrastIterate_tendsto_weighted_qProb ha hb hρ).comp hNlim
  have hzero : Tendsto (fun k => |d C| * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul |d C|
  have hboth := le_of_tendsto_of_tendsto
    (tendsto_const_nhds.sub hlim).abs hzero (Eventually.of_forall herr)
  exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hboth (abs_nonneg _)))).symm

end Rhone.Coalescent.TypedAncestralChain
