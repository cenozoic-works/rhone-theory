/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.Identifiability.NeutralEpochs.BoundedEpochJacobian
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Lipschitz stability of the neutral spectrum inverse -/

@[expose] public section

namespace Rhone.Statistics.Identifiability

open Filter Topology Set Finset Matrix Coalescent
open scoped NNReal

private theorem contDiff_canonicalEpochClockMoment {K : ℕ} (r : ℝ) :
    ContDiff ℝ 1 (fun p : NeutralEpochCoordinates K => canonicalEpochClockMoment p r) := by
  unfold canonicalEpochClockMoment canonicalEpochJumpFunctional
  fun_prop

theorem contDiff_canonicalEpochMeanSfs {K : ℕ} (m : ℕ) (θ : ℝ≥0) :
    ContDiff ℝ 1 (canonicalEpochMeanSfs (K := K) m θ) := by
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℝ 1 (fun p : NeutralEpochCoordinates K =>
    ∑ j, kingmanClockToSfsMatrix m θ i j * canonicalEpochClockMoment p (coalRate ((j : ℕ) + 2)))
  exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_canonicalEpochClockMoment _)

private theorem locallyLipschitz_inverse_from_contDiff
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {B : Set E} {S : Set F}
    {f : E → F} (hf : ContDiff ℝ 1 f) (H : B ≃ₜ S) (hH : ∀ p, (H p).val = f p.val)
    (hJ : ∀ p ∈ B, Function.Injective (fderiv ℝ f p)) :
    LocallyLipschitz H.symm := by
  intro y
  let p : E := (H.symm y).val
  have hd : HasStrictFDerivAt f (fderiv ℝ f p) p :=
    hf.contDiffAt.hasStrictFDerivAt (by norm_num)
  have hker : (fderiv ℝ f p).toLinearMap.ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr (hJ p (H.symm y).property)
  have hInd : IsInducing (fderiv ℝ f p) :=
    (LinearMap.isClosedEmbedding_of_injective hker).isInducing
  obtain ⟨C, hC, hbig⟩ := (hd.isTheta_sub hInd).isBigO_symm.exists_nonneg
  let lift (z : S × S) := ((H.symm z.1).val, (H.symm z.2).val)
  have hlift : ContinuousAt lift (y, y) := by fun_prop
  have heq (z : S) : f (H.symm z).val = z.val := by
    exact (hH (H.symm z)).symm.trans (congrArg Subtype.val (H.apply_symm_apply z))
  have hnear : ∀ᶠ z : S × S in 𝓝 (y, y),
      dist (H.symm z.1) (H.symm z.2) ≤ C * dist z.1 z.2 := by
    filter_upwards [hlift.eventually_mem hbig.bound] with z hz
    change ‖(H.symm z.1).val - (H.symm z.2).val‖ ≤
      C * ‖f (H.symm z.1).val - f (H.symm z.2).val‖ at hz
    simpa only [Subtype.dist_eq, dist_eq_norm, heq] using hz
  obtain ⟨A, hA, D, hD, hAD⟩ := mem_nhds_prod_iff.mp hnear
  refine ⟨⟨C, hC⟩, A ∩ D, inter_mem hA hD, lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro x hx z hz
  exact hAD (show (x, z) ∈ A ×ˢ D from ⟨hx.1, hz.2⟩)

theorem lipschitz_canonicalEpochMeanSfs_inverse (K m : ℕ) (hm : 2 * K + 1 ≤ m)
    (θ : ℝ≥0) (hθ : (θ : ℝ) ≠ 0) (gap maxCut minSize maxSize minJump : ℝ)
    (hgap : 0 < gap) (hsize : 0 < minSize) (hjump : 0 < minJump) :
    ∃ L, LipschitzWith L (canonicalEpochMeanSfsHomeomorph K m hm θ hθ gap maxCut
      minSize maxSize minJump hgap hsize hjump).symm := by
  let B := neutralEpochCoordinateBox K gap maxCut minSize maxSize minJump
  let f := canonicalEpochMeanSfs (K := K) m θ
  let S := Set.range (fun p : B => f p.val)
  let H : B ≃ₜ S := canonicalEpochMeanSfsHomeomorph K m hm θ hθ gap maxCut
    minSize maxSize minJump hgap hsize hjump
  let : CompactSpace B :=
    isCompact_iff_compactSpace.mp (isCompact_neutralEpochCoordinateBox K ..)
  let : CompactSpace S :=
    isCompact_iff_compactSpace.mp (isCompact_range
      ((continuous_canonicalEpochMeanSfs m θ).comp continuous_subtype_val))
  suffices hl : LocallyLipschitz H.symm by
    obtain ⟨L, hL⟩ :=
      (locallyLipschitzOn_univ.mpr hl).exists_lipschitzOnWith_of_compact isCompact_univ
    exact ⟨L, lipschitzOnWith_univ.mp hL⟩
  apply locallyLipschitz_inverse_from_contDiff (contDiff_canonicalEpochMeanSfs m θ) H
    (fun _ => rfl)
  intro p hp
  exact canonicalEpochMeanSfs_fderiv_injective
    (isCanonicalEpochCoordinates_of_mem_box hgap hsize hjump hp) hm θ hθ

theorem canonicalEpochMeanSfs_box_bilipschitz (K m : ℕ) (hm : 2 * K + 1 ≤ m)
    (θ : ℝ≥0) (hθ : (θ : ℝ) ≠ 0) (gap maxCut minSize maxSize minJump : ℝ)
    (hgap : 0 < gap) (hsize : 0 < minSize) (hjump : 0 < minJump) :
    ∃ C D : ℝ≥0, ∀ p ∈ neutralEpochCoordinateBox K gap maxCut minSize maxSize minJump,
      ∀ q ∈ neutralEpochCoordinateBox K gap maxCut minSize maxSize minJump,
        dist p q ≤ (C : ℝ) * dist (canonicalEpochMeanSfs m θ p) (canonicalEpochMeanSfs m θ q) ∧
        dist (canonicalEpochMeanSfs m θ p) (canonicalEpochMeanSfs m θ q) ≤ (D : ℝ) * dist p q := by
  let H := canonicalEpochMeanSfsHomeomorph K m hm θ hθ gap maxCut
    minSize maxSize minJump hgap hsize hjump
  obtain ⟨C, hC⟩ :=
    lipschitz_canonicalEpochMeanSfs_inverse K m hm θ hθ gap maxCut
      minSize maxSize minJump hgap hsize hjump
  have hf := (contDiff_canonicalEpochMeanSfs (K := K) m θ).locallyLipschitz
  have hLocal : LocallyLipschitzOn (neutralEpochCoordinateBox K gap maxCut minSize maxSize minJump)
      (canonicalEpochMeanSfs (K := K) m θ) :=
    (locallyLipschitzOn_univ.mpr hf).mono (subset_univ _)
  obtain ⟨D, hD⟩ := hLocal.exists_lipschitzOnWith_of_compact
    (isCompact_neutralEpochCoordinateBox K gap maxCut minSize maxSize minJump)
  refine ⟨C, D, fun p hp q hq => ⟨?_, hD.dist_le_mul _ hp _ hq⟩⟩
  have he := hC.dist_le_mul (H ⟨p, hp⟩) (H ⟨q, hq⟩)
  change dist (H.symm (H ⟨p, hp⟩)) (H.symm (H ⟨q, hq⟩)) ≤
    (C : ℝ) * dist (H ⟨p, hp⟩) (H ⟨q, hq⟩) at he
  rw [H.symm_apply_apply, H.symm_apply_apply] at he
  exact he

end Rhone.Statistics.Identifiability
