/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TypedSampling.SelectedTypedGenerator
public import Rhone.Coalescent.TypedAncestralChain.Dynkin
public import Rhone.Coalescent.TwoLocus.SamplingNormalization

/-! # Terminal observations of the finite typed ancestral chain -/

@[expose] public section

namespace Rhone.Coalescent.TypedAncestralChain

open Finset TwoLocusGenealogy Filter Topology

variable {n KA KB : ℕ} {a b ρ : ℝ}
variable {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}

theorem sum_transS_mul_eq_stepT_div (s : TS n KA KB) (g : TSt n KA KB → ℝ)
    (hd : 0 < dtot a b ρ s.st.1) :
    (∑ t, transS a b ρ πA πB s t * g t.st) =
      stepT a b ρ πA πB g s.st / dtot a b ρ s.st.1 := by
  classical
  have he : (∑ t, transS a b ρ πA πB s t * g t.st) =
      ∑ t, transT a b ρ πA πB s.st t * g t :=
    Fintype.sum_equiv TS.equivTSt _ _ fun _ => rfl
  rw [he]
  simp_rw [transT_of_dtot_pos hd, div_mul_eq_mul_div, mul_comm _ (g _)]
  rw [← Finset.sum_div, stepT_sum]
  have hv : (fun t => ∑ x, g x * (if t = x then (1 : ℝ) else 0)) = g := by
    funext t
    simp
  rw [hv]

theorem fix_of_centered_stepT (h : Adm a b ρ πA πB) (ha : 0 < a) (hb : 0 < b)
    (G : TSt n KA KB → ℝ)
    (hg : ∀ s, WF s.1 → stepT a b ρ πA πB (fun t => G t - G s) s = 0)
    (s : TS n KA KB) (hs : WF s.st.1) :
    (∑ t, transS a b ρ πA πB s t * G t.st) = G s.st := by
  by_cases he : s.st.1 = ∅
  · exact sum_transS_of_not_transient hs (fun ht => ht.2 he) (fun t => G t.st)
  · have hd := dtot_pos ha hb h.rho hs (Finset.nonempty_iff_ne_empty.mpr he)
    have hz := sum_transS_mul_eq_stepT_div (πA := πA) (πB := πB) s
      (fun t => G t - G s.st) hd
    rw [hg _ hs, zero_div] at hz
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_transS h.sumA h.sumB, one_mul] at hz
    exact sub_eq_zero.mp hz

theorem restrictTypedState_eq_empty_of_empty (A B : Finset (Fin n))
    {s : TSt n KA KB} (h : s.1 = ∅) : (restrictTypedState A B s).1 = ∅ := by
  simp [restrictTypedState, restrictState, h]

theorem exists_restricted_terminal_observation (h : Adm a b ρ πA πB)
    (ha : 0 < a) (hb : 0 < b) (A B : Finset (Fin n)) (F : TSt n KA KB → ℝ) :
    ∃ U : TSt n KA KB → ℝ,
      (∀ s, s.1 = ∅ → U s = F s) ∧
      (∀ s, WF s.1 → stepT a b ρ πA πB (fun t => U t - U s) s = 0) ∧
      (∀ s : TS n KA KB, WF s.st.1 →
        (∑ t, transS a b ρ πA πB s t * U (restrictTypedState A B t.st)) =
          U (restrictTypedState A B s.st)) := by
  classical
  obtain ⟨u, ⟨hu0, hu1⟩, _⟩ := existsUnique_dynkin h ha hb
    (fun s : TS n KA KB => if s.st.1 = ∅ then F s.st else 0)
  let U (s : TSt n KA KB) := u ⟨s⟩
  have hzero (s : TSt n KA KB) (he : s.1 = ∅) : U s = F s := by
    have hz : ¬ Transient (⟨s⟩ : TS n KA KB) := fun ht => ht.2 he
    simpa [U, he] using hu0 _ hz
  have hcen (s : TSt n KA KB) (hs : WF s.1) :
      stepT a b ρ πA πB (fun t => U t - U s) s = 0 := by
    by_cases he : s.1 = ∅
    · simp [stepT, he, carA, carB, carC]
    · have ht : Transient (⟨s⟩ : TS n KA KB) := ⟨hs, he⟩
      have hu := hu1 ⟨s⟩ ht
      have hg := sum_transS_mul_eq_stepT_div (πA := πA) (πB := πB)
        (⟨s⟩ : TS n KA KB) (fun t => U t - U s)
        (dtot_pos ha hb h.rho hs (Finset.nonempty_iff_ne_empty.mpr he))
      simp only [U, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        sum_transS h.sumA h.sumB, one_mul] at hg
      simp only [he, ite_false, sub_eq_zero] at hu
      have hl : (∑ t, transS a b ρ πA πB ⟨s⟩ t * u t) - u ⟨s⟩ = 0 :=
        sub_eq_zero.mpr hu.symm
      rw [hl, eq_comm, div_eq_zero_iff] at hg
      exact hg.resolve_right
        (dtot_pos ha hb h.rho hs (Finset.nonempty_iff_ne_empty.mpr he)).ne'
  refine ⟨U, hzero, hcen, fun s hs => ?_⟩
  apply fix_of_centered_stepT h ha hb (fun t => U (restrictTypedState A B t)) _ s hs
  intro t ht
  rw [centered_stepT_restrictTypedState A B t ht]
  exact hcen _ (ht.restrictState A B)

private theorem mstep_weighted_indT (N : ℕ) (s : TS n KA KB)
    (w : ((Fin n → Fin KA) × (Fin n → Fin KB)) → ℝ) :
    mstep a b ρ πA πB N (fun t => ∑ x, w x * indT x.1 x.2 t) s =
      ∑ x, w x * hitS x.1 x.2 a b ρ πA πB N s := by
  induction N generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [mstep_succ]
    simp_rw [ih, hitS_succ_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem transS_eq_zero_of_not_wft (h : Adm a b ρ πA πB)
    {s t : TS n KA KB} (hs : WFT s.st) (ht : ¬ WFT t.st) :
    transS a b ρ πA πB s t = 0 := by
  classical
  exact argChainT_isClosedSet_wft h s
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩) t
    (fun hm => ht (Finset.mem_filter.mp hm).2)

theorem mstep_fix_on_wft (h : Adm a b ρ πA πB) {u : TS n KA KB → ℝ}
    (hfix : ∀ s, WFT s.st → u s = ∑ t, transS a b ρ πA πB s t * u t)
    (N : ℕ) {s : TS n KA KB} (hs : WFT s.st) :
    mstep a b ρ πA πB N u s = u s := by
  induction N generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [mstep_succ, hfix s hs]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : WFT t.st
    · rw [ih ht]
    · rw [transS_eq_zero_of_not_wft h hs ht, zero_mul, zero_mul]

theorem weighted_qProb_eq_of_harmonic_terminal (h : Adm a b ρ πA πB)
    (ha : 0 < a) (hb : 0 < b) (G : TSt n KA KB → ℝ)
    (w : ((Fin n → Fin KA) × (Fin n → Fin KB)) → ℝ)
    (hfix : ∀ s : TS n KA KB, WFT s.st →
      (∑ t, transS a b ρ πA πB s t * G t.st) = G s.st)
    (hterm : ∀ t : TS n KA KB, WFT t.st → t.st.1 = ∅ →
      G t.st = ∑ x, w x * indT x.1 x.2 t) :
    (∑ x, w x * qProb a b ρ πA πB (cSample x.1 x.2)) = G (initT n KA KB) := by
  classical
  let s₀ : TS n KA KB := ⟨initT n KA KB⟩
  let u (s : TS n KA KB) := G s.st
  let v (s : TS n KA KB) := ∑ x, w x * indT x.1 x.2 s
  let d (s : TS n KA KB) := if WFT s.st then u s - v s else 0
  have hw : WFT s₀.st := initT_wft
  have hcongr (N : ℕ) (s : TS n KA KB) (hs : WFT s.st) :
      mstep a b ρ πA πB N d s = mstep a b ρ πA πB N (fun t => u t - v t) s := by
    induction N generalizing s with
    | zero => exact ite_eq_left hs
    | succ k ih =>
      rw [mstep_succ, mstep_succ]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : WFT t.st
      · rw [ih t ht]
      · rw [transS_eq_zero_of_not_wft h hs ht, zero_mul, zero_mul]
  obtain ⟨C, hC⟩ := Finite.exists_max (fun t => |d t|)
  have hbound (t : TS n KA KB) (_ : WF t.st.1) : |d t| ≤ |d C| * indNot t := by
    by_cases he : t.st.1 = ∅
    · by_cases ht : WFT t.st
      · simp [d, ht, indNot, he, u, v, hterm t ht he]
      · simp [d, ht, indNot, he]
    · simpa [indNot, he] using hC t
  have hhit (N : ℕ) (x : (Fin n → Fin KA) × (Fin n → Fin KB)) :
      hitS x.1 x.2 a b ρ πA πB N s₀ = fitN a b ρ πA πB N (cSample x.1 x.2) := by
    unfold hitS
    rw [hitNT_eq ha hb h.rho N initT_wft, ite_eq_left initT_fits]
    change hitN x.1 x.2 a b ρ πA πB N (fullState n) = _
    rw [hitN_eq_fitN N fullState_wf fullState_clean, cfg_fullState]
  have herr (N : ℕ) :
      |G (initT n KA KB) - ∑ x, w x * fitN a b ρ πA πB N (cSample x.1 x.2)| ≤
        |d C| * surv a b ρ πA πB N s₀ := by
    have he := hcongr N s₀ hw
    rw [mstep_sub] at he
    have hsave : mstep a b ρ πA πB N u s₀ = u s₀ :=
      mstep_fix_on_wft h (fun s hs => (hfix s hs).symm) N hw
    rw [hsave] at he
    have hv : mstep a b ρ πA πB N v s₀ =
        ∑ x, w x * fitN a b ρ πA πB N (cSample x.1 x.2) := by
      unfold v
      rw [mstep_weighted_indT]
      simp_rw [hhit]
    change _ = u s₀ - mstep a b ρ πA πB N v s₀ at he
    rw [hv] at he
    change |u s₀ - _| ≤ _
    rw [← he]
    exact (abs_mstep_le h N d s₀).trans (mstep_le_mul h N hbound hw.wf)
  have habs : Tendsto (fun k => absN a b ρ k (fullState n)) atTop (𝓝 1) := by
    have hh := tendsto_atTop_ciSup (fun i j hij => absN_mono_le ha hb h.rho hij fullState_wf)
      (show BddAbove (Set.range fun k => absN a b ρ k (fullState n)) from
        ⟨1, by rintro _ ⟨k, rfl⟩; exact absN_le_one ha hb h.rho k fullState_wf⟩)
    rwa [show (⨆ k, absN a b ρ k (fullState n)) = 1 from
      absProb_eq_one ha hb h.rho fullState_wf] at hh
  have hsurv (N : ℕ) : surv a b ρ πA πB N s₀ = 1 - absN a b ρ N (fullState n) := by
    rw [surv_eq h, mstep_indAbs h N s₀]
    rfl
  have hr : Tendsto (fun N => |d C| * surv a b ρ πA πB N s₀) atTop (𝓝 0) := by
    simp_rw [hsurv]
    simpa using (tendsto_const_nhds (x := |d C|)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub habs)
  have hl : Tendsto (fun N => |G (initT n KA KB) -
      ∑ x, w x * fitN a b ρ πA πB N (cSample x.1 x.2)|) atTop
      (𝓝 |G (initT n KA KB) - ∑ x, w x * qProb a b ρ πA πB (cSample x.1 x.2)|) :=
    (tendsto_const_nhds.sub (tendsto_finsetSum _ fun x _ => tendsto_const_nhds.mul
      (tendsto_fitN ha hb h.rho h.piA h.sumA h.piB h.sumB _))).abs
  exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto hl hr (Eventually.of_forall herr)) (abs_nonneg _)))).symm

theorem weighted_qProb_eq_restricted_terminal (h : Adm a b ρ πA πB)
    (ha : 0 < a) (hb : 0 < b) (A B : Finset (Fin n))
    (F : TSt n KA KB → ℝ) :
    ∃ U : TSt n KA KB → ℝ,
      (∀ s, s.1 = ∅ → U s = F s) ∧
      (∀ s, WF s.1 → stepT a b ρ πA πB (fun t => U t - U s) s = 0) ∧
      (∑ x : (Fin n → Fin KA) × (Fin n → Fin KB),
        F (restrictTypedState A B (∅, fun i => some (x.1 i), fun i => some (x.2 i))) *
          qProb a b ρ πA πB (cSample x.1 x.2)) =
        U (restrictTypedState A B (initT n KA KB)) := by
  classical
  obtain ⟨U, hterm, hcen, hfix⟩ := exists_restricted_terminal_observation h ha hb A B F
  refine ⟨U, hterm, hcen, ?_⟩
  let final (w : (Fin n → Fin KA) × (Fin n → Fin KB)) : TSt n KA KB :=
    (∅, fun i => some (w.1 i), fun i => some (w.2 i))
  refine weighted_qProb_eq_of_harmonic_terminal h ha hb
    (fun t => U (restrictTypedState A B t)) (fun x => F (restrictTypedState A B (final x)))
    (fun s hs => hfix s hs.wf) ?_
  intro t ht he
  have hA (i : Fin n) : ∃ x, t.st.2.1 i = some x := by
    cases hx : t.st.2.1 i with
    | none => simpa [he] using (ht.resA i).mp hx
    | some x => exact ⟨x,rfl⟩
  have hB (i : Fin n) : ∃ x, t.st.2.2 i = some x := by
    cases hx : t.st.2.2 i with
    | none => simpa [he] using (ht.resB i).mp hx
    | some x => exact ⟨x,rfl⟩
  let w : (Fin n → Fin KA) × (Fin n → Fin KB) :=
    (fun i => (hA i).choose, fun i => (hB i).choose)
  have hw : t.st = final w := Prod.ext he
    (Prod.ext (funext fun i => (hA i).choose_spec) (funext fun i => (hB i).choose_spec))
  have hx (x : (Fin n → Fin KA) × (Fin n → Fin KB)) : Fits x.1 x.2 t.st ↔ x = w := by
    rw [hw]
    constructor
    · rintro ⟨hxA, hxB⟩
      exact Prod.ext (funext fun i => hxA i (w.1 i) rfl)
        (funext fun i => hxB i (w.2 i) rfl)
    · rintro rfl
      exact ⟨fun i j hij => Option.some.inj hij, fun i j hij => Option.some.inj hij⟩
  simp only [indT, he, true_and, hx, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hterm _ (restrictTypedState_eq_empty_of_empty A B he), hw]

end Rhone.Coalescent.TypedAncestralChain
