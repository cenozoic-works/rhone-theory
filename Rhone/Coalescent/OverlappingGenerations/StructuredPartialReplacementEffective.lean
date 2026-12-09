module

public import Rhone.Coalescent.OverlappingGenerations.GlobalPartialReplacement
public import Rhone.MarkovChain.CanningsReachability
public import Rhone.MarkovChain.CanningsVarianceEffective
public import Rhone.MarkovChain.Lumping

@[expose] public section
noncomputable section
namespace Rhone.MarkovChain.GlobalPartialReplacement

open Finset
variable {M B : ℕ}

theorem pooledUpdate_ancestry (hB : B ≤ M) (x : Fin M → Bool) (e : Event M B) :
    (pooledCount (rosterUpdate hB x e)).val =
      ∑ p ∈ univ.filter (fun i => x i = true), offspring e p := by
  let C := univ.filter (fun i => x i = true)
  let f (i : Fin M) : ℕ := if x i = true then 1 else 0
  have h (i : Fin M) : f i = if i ∈ C then 1 else 0 := by simp [C, f]
  rw [show (pooledCount (rosterUpdate hB x e)).val = ∑ slot, f (parent hB e slot) by
    simp [pooledCount, rosterUpdate, f]
    rfl]
  change _ = ∑ p ∈ C, offspring e p
  rw [sum_parent_apply, show (∑ p ∈ C, offspring e p) = (∑ p ∈ C, (stays e p + born e p)) from rfl,
    sum_add_distrib]
  congr 1
  · unfold stays
    simp only [h, ← sum_filter]
    rw [show e.1.val.filter (fun i => i ∈ C) = C.filter (fun i => i ∈ e.1.val) by
      ext i
      simp [and_comm]]
  · simp only [born, f]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp [Finset.sum_ite_eq, C]

theorem roster_lumps_count (hM : 0 < M) (hB : B ≤ M) :
    (rosterChain hM hB).Lumps pooledCount (model hM hB).countChain := by
  classical
  intro x j
  let w := (model hM hB).w
  let C := univ.filter (fun i : Fin M => x i = true)
  let T := univ.filter (fun i : Fin M => i.val < (pooledCount x).val)
  let g (n : ℕ) : ℝ := if n = j.val then 1 else 0
  have hT : T.card = (pooledCount x).val := by
    simpa [T, Fin.card_filter_val_lt] using Nat.le_of_lt_succ (pooledCount x).isLt
  have hC : C.card = (pooledCount x).val := rfl
  have hl := (model hM hB).sum_subset_law_eq C T (hC.trans hT.symm) g
  have he := FinChain.expect_ofWeightedUpdate w (model hM hB).w_nonneg (model hM hB).sum_w
    (rosterUpdate hB) (fun y => g (pooledCount y).val) x
  change (rosterChain hM hB).expect (fun y => g (pooledCount y).val) x = _ at he
  have hleft : (∑ y with pooledCount y = j, (rosterChain hM hB).P x y) =
      (rosterChain hM hB).expect (fun y => g (pooledCount y).val) x := by
    simp only [FinChain.expect_apply, g, mul_ite, mul_one, mul_zero, ← sum_filter]
    congr 1
  rw [hleft, he]
  simp only [pooledUpdate_ancestry hB]
  change (∑ e, w e * g (∑ p ∈ C, offspring e p)) = _
  rw [show (∑ e, w e * g (∑ p ∈ C, offspring e p)) =
      ∑ e, w e * g (∑ p ∈ T, offspring e p) from hl]
  rw [CanningsModel.countChain_P_apply]
  exact sum_congr rfl fun e _ => by simp [T, g, w, model, mul_ite]

theorem structured_mean (hM : 0 < M) (hB : B ≤ M) (x : Fin M → Bool) :
    (rosterChain hM hB).expect (fun y => ((pooledCount y).val : ℝ) / M) x =
      ((pooledCount x).val : ℝ) / M := by
  change (rosterChain hM hB).expect ((fun i : Fin (M + 1) => (i : ℝ) / M) ∘ pooledCount) x = _
  rw [(roster_lumps_count hM hB).expect_comp, Function.comp_apply, FinChain.expect_apply]
  simp_rw [← mul_div_assoc]
  rw [← sum_div]
  exact congrArg (fun z : ℝ => z / M) ((model hM hB).countChain_expect_count (pooledCount x))

theorem structured_variance (hM : 2 ≤ M) (hB : B ≤ M) (x : Fin M → Bool) :
    (rosterChain (by omega : 0 < M) hB).expect (fun y =>
      (((pooledCount y).val : ℝ) / M - ((pooledCount x).val : ℝ) / M)^2) x =
    EffectiveSpectrum.prC M B * (((pooledCount x).val : ℝ) / M) *
      (1 - ((pooledCount x).val : ℝ) / M) := by
  have hpos : 0 < M := by omega
  let A := model hpos hB
  let F (i : Fin (M + 1)) : ℝ := ((i : ℝ) / M - (pooledCount x : ℝ) / M)^2
  change (rosterChain hpos hB).expect (F ∘ pooledCount) x = _
  rw [(roster_lumps_count hpos hB).expect_comp, Function.comp_apply]
  have h := A.countChain_frequency_variance ⟨0,hpos⟩ (pooledCount x)
  have hc := Rhone.Coalescent.pairCoalProb_eq_offspringVariance A ⟨0,hpos⟩
  rw [show A.pairCoalProb = EffectiveSpectrum.prC M B from pair_clock hM hB] at hc
  change _ = EffectiveSpectrum.prC M B * ((pooledCount x : ℝ) / M) *
    (1 - (pooledCount x : ℝ) / M)
  rw [← hc] at h
  exact h

theorem effective_size_inbreeding_structured_overlap (hM : 2 ≤ M) (hB : 1 ≤ B ∧ B ≤ M) :
    1 / (model (by omega : 0 < M) hB.2).pairCoalProb =
      (M : ℝ)^2 * (M - 1) / (B * (2 * M - B - 1)) := by
  rw [pair_clock hM hB.2, EffectiveSpectrum.pr_Ne M B hM hB]

theorem effective_size_variance_structured_overlap (hM : 2 ≤ M) (hB : 1 ≤ B ∧ B ≤ M)
    (x : Fin M → Bool) (hi : 0 < (pooledCount x).val ∧ (pooledCount x).val < M) :
    Rhone.MarkovChain.haploidVarianceEffective ((pooledCount x : ℝ) / M)
      ((rosterChain (by omega : 0 < M) hB.2).expect (fun y =>
        ((pooledCount y : ℝ) / M - (pooledCount x : ℝ) / M)^2) x) =
      (M : ℝ)^2 * (M - 1) / (B * (2 * M - B - 1)) := by
  rw [structured_variance hM hB.2 x]
  change Rhone.MarkovChain.haploidVarianceEffective
    (EffectiveSpectrum.freq M (pooledCount x).val) _ = _
  have ha := EffectiveSpectrum.pr_var_eff M B hM hB (pooledCount x).val hi
  convert ha using 2
  unfold EffectiveSpectrum.freq
  ring

theorem effective_size_eigenvalue_structured_overlap (hM : 2 ≤ M) (hB : 1 ≤ B ∧ B ≤ M) :
    EffectiveSpectrum.IsPerronRoot
      (EffectiveSpectrum.killedK (model (by omega : 0 < M) hB.2).countKernel)
      (1 - EffectiveSpectrum.prC M B) ∧
    1 / (1 - (1 - EffectiveSpectrum.prC M B)) =
      (M : ℝ)^2 * (M - 1) / (B * (2 * M - B - 1)) := by
  have hpos : 0 < M := by omega
  let A := model hpos hB.2
  have hc := Rhone.Coalescent.pairCoalProb_eq_offspringVariance A ⟨0,hpos⟩
  rw [show A.pairCoalProb = EffectiveSpectrum.prC M B from pair_clock hM hB.2] at hc
  have hc' : 0 < EffectiveSpectrum.prC M B := by
    unfold EffectiveSpectrum.prC
    have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
    have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB.1
    have hBM : (B : ℝ) ≤ M := by exact_mod_cast hB.2
    exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by positivity) (by linarith))
  have h := EffectiveSpectrum.effective_size_eigenvalue_cannings_neutral A ⟨0,hpos⟩ hM
  change
    (_ ∧ (0 < A.offspringVariance ⟨0,hpos⟩ / ((M : ℝ) - 1) →
      EffectiveSpectrum.IsPerronRoot (EffectiveSpectrum.killedK A.countKernel)
        (1 - A.offspringVariance ⟨0,hpos⟩ / ((M : ℝ) - 1)) ∧ _) ∧ _) at h
  rw [← hc] at h
  refine ⟨(h.2.1 hc').1, ?_⟩
  rw [EffectiveSpectrum.pr_one_sub, EffectiveSpectrum.pr_Ne M B hM hB]

end Rhone.MarkovChain.GlobalPartialReplacement
