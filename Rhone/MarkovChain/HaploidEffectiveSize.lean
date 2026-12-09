/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.InbreedingEffectiveSampling
public import Rhone.MarkovChain.VaryingSizeVarianceEffective
public import Rhone.MarkovChain.WrightFisherGeneratorLimitMoments

/-!
# Neutral haploid Wright–Fisher effective size

Each generation contains exactly `M` gene copies. The variance and
inbreeding ratios use gene copies per generation.

Source: felsenstein_teg2019, § VI.4, pp. 257–259 and § VI.6, p. 266.
-/

@[expose] public section

namespace Rhone.MarkovChain.EffectiveSize

/-- Inbreeding effective size from the reciprocal relative increase in IBD. -/
noncomputable def geneCopyInbreedingEffective (F Fnext : ℝ) : ℝ :=
  ((Fnext - F) / (1 - F))⁻¹

/-- The frequency increment of the count kernel has zero mean and binomial variance. -/
theorem haploid_wf_frequency_moments {M : ℕ} (hM : 0 < M) (i : Fin (M + 1)) :
    (wf M).expect (fun j => (j : ℝ) / M - (i : ℝ) / M) i = 0 ∧
    (wf M).expect (fun j => ((j : ℝ) / M - (i : ℝ) / M) ^ 2) i =
      ((i : ℝ) / M) * (1 - (i : ℝ) / M) / M :=
  ⟨wf_expect_freq_sub hM i, wf_expect_freq_sub_sq hM i⟩

/-- The variance effective size at every polymorphic state is the haploid census. -/
theorem haploid_wf_variance_effective {M : ℕ} (i : Fin (M + 1))
    (hi0 : 0 < i.val) (hiM : i.val < M) :
    haploidVarianceEffective ((i : ℝ) / M)
      ((wf M).expect (fun j => ((j : ℝ) / M - (i : ℝ) / M) ^ 2) i) = M := by
  have hM : 0 < M := by omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hir : (0 : ℝ) < i := by exact_mod_cast hi0
  have hiMr : (i : ℝ) < M := by exact_mod_cast hiM
  have hp : 0 < (i : ℝ) / M := div_pos hir hMr
  have hq : 0 < 1 - (i : ℝ) / M := sub_pos.mpr ((div_lt_one hMr).mpr hiMr)
  rw [(haploid_wf_frequency_moments hM i).2]
  unfold haploidVarianceEffective
  field_simp [ne_of_gt hMr, ne_of_gt hp, ne_of_gt hq, ne_of_gt (sub_pos.mpr hiMr)]

/-- Two distinct offspring draw parents independently and uniformly from the copy census. -/
theorem haploid_wf_pair_coalescence {M : ℕ} (hM : 2 ≤ M) :
    uniformCopyCoincidence M = 1 / (M : ℝ) ∧ (uniformCopyCoincidence M)⁻¹ = M := by
  rw [uniform_copy_coincidence (by omega : 0 < M)]
  simp

/-- The inbreeding ratio is identifiable away from complete identity. The parental
baseline uses distinct copies, while the two offspring's parents are drawn independently. -/
theorem haploid_wf_inbreeding_effective {A : Type*} [DecidableEq A]
    {M : ℕ} (hM : 2 ≤ M) (g : Fin M → A) (hF : distinctCopyIbd M g ≠ 1) :
    geneCopyInbreedingEffective (distinctCopyIbd M g) (offspringCopyIbd M g) = M := by
  have hD : 1 - distinctCopyIbd M g ≠ 0 := sub_ne_zero.mpr (Ne.symm hF)
  have hrate : (offspringCopyIbd M g - distinctCopyIbd M g) / (1 - distinctCopyIbd M g) =
      1 / (M : ℝ) := by
    rw [offspring_copy_ibd_recursion M hM g]
    apply (div_eq_iff hD).2
    ring
  unfold geneCopyInbreedingEffective
  rw [hrate]
  simp

end Rhone.MarkovChain.EffectiveSize
