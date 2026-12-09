/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.BackgroundAncestry.LinkedNeutralRealizedPath

/-! # Stability of the selected pedigree under small count-path errors -/

@[expose] public section

namespace Rhone.Statistics.LinkedNeutralBackgroundFlow.Background

open Filter Topology Set MeasureTheory ProbabilityTheory Rhone.MarkovChain Rhone.MarkovChain.TwoTypeAugmented
open Rhone.Statistics.Identifiability
open scoped Matrix.Norms.Operator

structure CountSchedule where
  count : (n : ℕ) → ℝ → Fin (census n+1)
  interior : ∀ n s, 0 < (count n s).val ∧ (count n s).val < census n

namespace CountSchedule

noncomputable def share (C : CountSchedule) (n : ℕ) (s : ℝ) : unitInterval :=
  ⟨((C.count n s).val:ℝ)/census n, by
    have hp : (0:ℝ) < census n := by exact_mod_cast census_pos n
    exact ⟨div_nonneg (Nat.cast_nonneg _) hp.le,(div_le_one hp).mpr (by exact_mod_cast (C.interior n s).2.le)⟩⟩

noncomputable def step (C : CountSchedule) (B : Background) (n : ℕ) (s : ℝ) : FinChain LinkedPairState :=
  linkedPairChain (census_pos n) 1 one_pos (C.count n s) (B.rareSwitch s n) (C.share n s)

noncomputable def generator (C : CountSchedule) (B : Background) (n : ℕ) (s : ℝ) :
    Matrix LinkedPairState LinkedPairState ℝ := (census n:ℝ) • ((C.step B n s).P - 1)

theorem generator_uniform (C : CountSchedule) (B : Background) {K : Set ℝ} (hK : IsCompact K)
    (hc : TendstoUniformlyOn (fun n s => (C.share n s:ℝ)) B.frequency atTop K) :
    TendstoUniformlyOn (C.generator B) B.generator atTop K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro t ht
  let L := atTop (α := ℕ) ×ˢ 𝓝[K] t
  have hs : Tendsto Prod.snd L (𝓝 t) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hx : Tendsto (fun i : ℕ × ℝ => (C.share i.1 i.2:ℝ)) L (𝓝 (B.frequency t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have h1 := (Metric.tendstoUniformlyOn_iff.mp hc) (ε/2) (half_pos hε)
    have h2 := Metric.tendsto_nhds.mp ((B.frequency_continuous.tendsto t).comp hs) (ε/2) (half_pos hε)
    have h3 : ∀ᶠ i : ℕ × ℝ in L, i.2 ∈ K := tendsto_snd.eventually self_mem_nhdsWithin
    filter_upwards [tendsto_fst.eventually h1,h2,h3] with i hi hj hk
    exact (dist_triangle _ (B.frequency i.2) _).trans_lt (by
      have h := hi i.2 hk
      rw [dist_comm] at h
      change dist (B.frequency i.2) (B.frequency t) < ε/2 at hj
      linarith)
  have hstep : Tendsto (fun i : ℕ × ℝ => C.generator B i.1 i.2) L (𝓝 (B.generator t)) := by
    apply tendsto_pi_nhds.mpr
    intro a
    apply tendsto_pi_nhds.mpr
    intro z
    rcases a with ⟨b,c⟩ | b
    · have e := tendsto_linkedPairGenerator (fun i : ℕ × ℝ => census_pos i.1) (fun _ => 1) (fun _ => one_pos)
        (fun i => C.count i.1 i.2) (fun i => (C.interior i.1 i.2).1) (fun i => (C.interior i.1 i.2).2)
        (fun i => B.rareSwitch i.2 i.1) (fun i => C.share i.1 i.2)
        (B.frequency_pos _) (B.frequency_lt_one _) hx
        (B.moving_switch_limits tendsto_fst hs).1 (B.moving_switch_limits tendsto_fst hs).2 hx
        b c (fun u v => pairAtom (.inl (u,v)) z) (fun u => pairAtom (.inr u) z)
      simpa [generator,step,linkedPairChain,linkedPairP,Matrix.one_apply,pairAtom,
        Background.generator,linkedPairQ] using e
    · simp [generator,step,linkedPairChain,linkedPairP,Matrix.one_apply,pairAtom,Background.generator,linkedPairQ]
      exact tendsto_const_nhds
  have hQ : Continuous B.generator := continuous_pi fun i => continuous_pi (B.generator_continuous i)
  exact (((hQ.tendsto t).comp hs).prodMk_nhds hstep).mono_right (nhds_le_uniformity _)

noncomputable def product (C : CountSchedule) (B : Background) (n : ℕ) : ℕ → Matrix LinkedPairState LinkedPairState ℝ
  | 0 => 1
  | k+1 => C.product B n k * (C.step B n (generationTime n k)).P

theorem product_norm_le (C : CountSchedule) (B : Background) (n k : ℕ) : ‖C.product B n k‖ ≤ 1 := by
  induction k with
  | zero => simp [product]
  | succ k ih =>
    let h := C.step B n (generationTime n k)
    rw [product]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ih).trans
      (finiteMatrix_norm_le_one_of_substochastic _ h.nonneg (fun i => (h.row_sum i).le)))

theorem product_distance (C : CountSchedule) (B : Background) (n k : ℕ) {ε : ℝ}
    (he : ∀ j < k, ‖C.generator B n (generationTime n j) - B.finiteGenerator n (generationTime n j)‖ ≤ ε) :
    ‖C.product B n k - B.generationProduct n k‖ ≤ generationTime n k * ε := by
  induction k with
  | zero => simp [product,generationProduct,generationTime]
  | succ k ih =>
    let s := generationTime n k
    let P := C.product B n k
    let Q := B.generationProduct n k
    let A := (C.step B n s).P
    let E := (B.finiteStep n s).P
    have hi : ‖P-Q‖ ≤ s*ε := ih (fun j hj => he j (Nat.lt_succ_of_lt hj))
    have hE : ‖E‖ ≤ 1 := finiteMatrix_norm_le_one_of_substochastic _ (B.finiteStep n s).nonneg
      (fun i => ((B.finiteStep n s).row_sum i).le)
    have hA : A-E = (census n:ℝ)⁻¹ • (C.generator B n s - B.finiteGenerator n s) := by
      simp only [generator,finiteGenerator,smul_sub,smul_smul,inv_mul_cancel₀ (show (census n:ℝ) ≠ 0 by exact_mod_cast (census_pos n).ne'),one_smul]
      abel
    have hstep : ‖A-E‖ ≤ (census n:ℝ)⁻¹*ε := by
      rw [hA,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      exact mul_le_mul_of_nonneg_left (he k (Nat.lt_succ_self k)) (by positivity)
    change ‖P*A-Q*E‖ ≤ generationTime n (k+1)*ε
    rw [generationTime_succ,add_mul]
    calc
      _ = ‖P*(A-E)+(P-Q)*E‖ := by rw [mul_sub,sub_mul]; abel_nf
      _ ≤ ‖P*(A-E)‖+‖(P-Q)*E‖ := norm_add_le _ _
      _ ≤ ‖A-E‖+‖P-Q‖ := add_le_add
        ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (C.product_norm_le B n k)))
        ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hE))
      _ ≤ _ := by linarith

theorem product_limit (C : CountSchedule) (B : Background) {T : ℝ} (hT : 0 ≤ T)
    (hc : TendstoUniformlyOn (fun n s => (C.share n s:ℝ)) B.frequency atTop (Icc 0 T)) :
    Tendsto (fun n => C.product B n (generationsAt n T)) atTop (𝓝 (B.transition 0 T)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε/(4*(T+1))
  have hden : 0 < 4*(T+1) := by linarith
  have hη : 0 < η := div_pos hε hden
  have hA := Metric.tendstoUniformlyOn_iff.mp (C.generator_uniform B isCompact_Icc hc) η hη
  have hE := Metric.tendstoUniformlyOn_iff.mp (B.finiteGenerator_uniform (K := Icc 0 T) isCompact_Icc) η hη
  have hp := Metric.tendsto_nhds.mp (B.generationProduct_tendsto hT) (ε/2) (half_pos hε)
  filter_upwards [hA,hE,hp] with n ha he hp
  let k := generationsAt n T
  have hbound (j : ℕ) (hj : j < k) : ‖C.generator B n (generationTime n j) - B.finiteGenerator n (generationTime n j)‖ ≤ 2*η := by
    let s := generationTime n j
    have hs : s ∈ Icc 0 T := ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_le_div_of_nonneg_right (by exact_mod_cast hj.le) (Nat.cast_nonneg _)).trans (generationTime_floor n hT).1⟩
    have h1 := ha _ hs
    have h2 := he _ hs
    change dist (B.generator s) (C.generator B n s) < η at h1
    change dist (B.generator s) (B.finiteGenerator n s) < η at h2
    rw [dist_comm] at h1
    change ‖C.generator B n s - B.finiteGenerator n s‖ ≤ 2*η
    rw [← dist_eq_norm]
    exact (dist_triangle _ (B.generator s) _).trans (by linarith)
  have hfirst : dist (C.product B n k) (B.generationProduct n k) < ε/2 := by
    rw [dist_eq_norm]
    refine (C.product_distance B n k hbound).trans_lt ?_
    calc
      _ ≤ T*(2*η) := mul_le_mul_of_nonneg_right (generationTime_floor n hT).1 (by positivity)
      _ < ε/2 := by
        dsimp [η]
        rw [← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ hden]
        nlinarith
  exact (dist_triangle _ (B.generationProduct n k) _).trans_lt (by
    change dist (B.generationProduct n k) (B.transition 0 T) < ε/2 at hp
    linarith)

theorem actual_path_conditional (C : CountSchedule) (B : Background) (n m : ℕ)
    (x : ℕ → Fin (census n) → Bool) (w : ℕ → ℝ) (hw : ∀ k, 0 < w k)
    (a b : Fin (census n)) (H : LinkedPairState → ℝ)
    (hc : ∀ j k, j+k+1=m → twoTypeRosterCount (x k) = (C.count n (generationTime n j)).val) :
    pedigreeConditional (census_pos n) m x w hw (B.reverseSwitch n m) a b H =
      (C.product B n m).mulVec H (typedPair (x m) a b) := by
  let r := B.reverseSwitch n m
  have hi (k : ℕ) (hk : k < m) : 0 < twoTypeRosterCount (x k) ∧ twoTypeRosterCount (x k) < census n := by
    rw [hc (m-(k+1)) k (by omega)]
    exact C.interior _ _
  have he := actual_selected_count_genealogy (census_pos n) x w hw r H m a b
    (fun k h => (hi k h).1) (fun k h => (hi k h).2)
  rw [rosterWordRead_fitness_invariant _ _ _ _ _ (fun _ => 1) (fun _ => one_pos) _ _
    (fun k h => (hi k h).1) (fun k h => (hi k h).2)] at he
  have fold (k j : ℕ) (h : j+k=m) :
      (C.product B n j).mulVec (rosterWordRead (census_pos n) x (fun _ => 1) (fun _ => one_pos) r H k) =
        (C.product B n m).mulVec H := by
    induction k generalizing j with
    | zero => subst m; rfl
    | succ k ih =>
      have hidx : j+k+1=m := by omega
      have hcnt : twoTypeRosterCountIndex (x k) = C.count n (generationTime n j) := Fin.ext (hc j k hidx)
      have hd : rosterShare (census_pos n) (x k) = C.share n (generationTime n j) := by
        apply Subtype.ext
        change (twoTypeRosterCount (x k):ℝ)/census n = _
        rw [hc j k hidx]
        rfl
      have hr : r k = B.rareSwitch (generationTime n j) n := by simp only [r,reverseSwitch,show m-(k+1)=j by omega]
      rw [roster_step_action,hcnt,hd,hr]
      simpa only [product,Matrix.mulVec_mulVec,step,linkedPairChain] using ih (j+1) (by omega)
  have heq := fold m 0 (by omega)
  simp only [product,Matrix.one_mulVec] at heq
  rw [heq] at he
  exact he

theorem actual_path_conditional_limit (C : CountSchedule) (B : Background) {T : ℝ} (hT : 0 ≤ T)
    (hc : TendstoUniformlyOn (fun n s => (C.share n s:ℝ)) B.frequency atTop (Icc 0 T))
    (x : (n : ℕ) → ℕ → Fin (census n) → Bool) (w : ℕ → ℕ → ℝ) (hw : ∀ n k, 0 < w n k)
    (a b : (n : ℕ) → Fin (census n)) (s : LinkedPairState) (H : LinkedPairState → ℝ)
    (hcount : ∀ n j k, j+k+1=generationsAt n T → twoTypeRosterCount (x n k) = (C.count n (generationTime n j)).val)
    (hs : ∀ n, typedPair (x n (generationsAt n T)) (a n) (b n) = s) :
    Tendsto (fun n => pedigreeConditional (census_pos n) (generationsAt n T)
      (x n) (w n) (hw n) (B.reverseSwitch n (generationsAt n T)) (a n) (b n) H)
      atTop (𝓝 ((B.transition 0 T).mulVec H s)) := by
  simp_rw [C.actual_path_conditional B _ _ _ _ _ _ _ _ (hcount _),hs]
  change Tendsto (fun n => ∑ t, C.product B n (generationsAt n T) s t * H t)
    atTop (𝓝 (∑ t, B.transition 0 T s t * H t))
  apply tendsto_finsetSum _ (fun t _ => ?_)
  have h := ((continuous_apply t).comp (continuous_apply s)).continuousAt.tendsto.comp (C.product_limit B hT hc)
  exact h.mul_const (H t)

end CountSchedule
end Rhone.Statistics.LinkedNeutralBackgroundFlow.Background
