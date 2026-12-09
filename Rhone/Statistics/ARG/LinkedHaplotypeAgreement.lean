/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.PairLaplace
public import Rhone.Probability.FiniteLaws.FinitePoissonMixtureLimit
public import Rhone.Probability.PoissonSingleEvent
public import Rhone.Probability.Ewens

/-! # The two-tip joint haplotype under Kingman ancestry with recombination

Durrett (2008), §§1.3.1 and 3.1.1. Independent infinite-alleles mutation
on the four terminal branches is composed with the common full ARG law.
Both loci have mutation parameter one. -/

@[expose] public section
noncomputable section

namespace Rhone.Statistics.LinkedHaplotypeAgreement

open Coalescent Coalescent.IntervalProcess MeasureTheory ProbabilityTheory
open Rhone.Probability Rhone.Analysis.ExpNegMoment Rhone.MarkovChain.ClosedForms
open scoped ENNReal NNReal

abbrev Branch := Fin 2 × Fin 2

def marks (q : Fin 2 → GenomicProbe) : Kernel (Genealogy 2) (Branch → ℕ) :=
  (finitePoissonCountKernel (ι := Branch) (1/2)).comap
    (fun g p => (g (q p.1) 0 1).toReal)
    (measurable_pi_iff.mpr fun p =>
      ((measurable_pi_apply (1 : Fin 2)).comp ((measurable_pi_apply (0 : Fin 2)).comp
        (measurable_pi_apply (q p.1)))).ennreal_toReal)

instance (q : Fin 2 → GenomicProbe) : IsMarkovKernel (marks q) := by
  unfold marks
  infer_instance

/-- At each locus an unmutated tip retains the common ancestral label. A tip
with a mark has its own new allele, distinct from every other tip's allele. -/
def haplotype (k : Branch → ℕ) (tip : Fin 2) (locus : Fin 2) : Option (Fin 2) :=
  if k (locus,tip) = 0 then none else some tip

theorem haplotype_eq_iff (k : Branch → ℕ) : haplotype k 0 = haplotype k 1 ↔ k = 0 := by
  constructor
  · intro h
    funext p
    obtain ⟨l,t⟩ := p
    have hl := congrFun h l
    by_cases ha : k (l,0) = 0 <;> by_cases hb : k (l,1) = 0
    · fin_cases t <;> assumption
    all_goals simp [haplotype, ha, hb] at hl
  · rintro rfl
    funext l
    simp [haplotype]

def jointAgreement (R : ℝ) (q : Fin 2 → GenomicProbe) : ℝ≥0∞ :=
  (fullARGGenealogyLaw 2 R ⊗ₘ marks q)
    {z | haplotype z.2 0 = haplotype z.2 1}

theorem agreement_laplace (R : ℝ) (hR : 0 ≤ R) (q : Fin 2 → GenomicProbe) :
    jointAgreement R q =
      ∫⁻ g, expNeg (g (q 0) 0 1 + g (q 1) 0 1) ∂fullARGGenealogyLaw 2 R := by
  have hset : {z : Genealogy 2 × (Branch → ℕ) | haplotype z.2 0 = haplotype z.2 1} =
      Set.univ ×ˢ ({0} : Set (Branch → ℕ)) := by ext z; simp [haplotype_eq_iff]
  rw [jointAgreement, hset, Measure.compProd_apply_prod MeasurableSet.univ
    (measurableSet_singleton _), Measure.restrict_univ]
  apply lintegral_congr_ae
  filter_upwards [fullARGGenealogyLaw_ae_finite 2 R hR] with g hg
  let r (p : Branch) : ℝ≥0 := (1/2) * Real.toNNReal (g (q p.1) 0 1).toReal
  let μ := Measure.pi (fun p => poissonMeasure (r p))
  change μ {fun _ => 0} = _
  have he : μ.real {fun _ => 0} = Real.exp (-(∑ p, (r p : ℝ))) :=
    pi_poisson_real_zero r
  have hs : (∑ p, (r p : ℝ)) =
      (g (q 0) 0 1).toReal + (g (q 1) 0 1).toReal := by
    simp [r, Fintype.sum_prod_type, Fin.sum_univ_two, ENNReal.coe_toNNReal_eq_toReal]
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  change ENNReal.ofReal (μ.real {fun _ => 0}) = _
  rw [he, hs, ← ENNReal.toReal_add (hg _ _ _).ne (hg _ _ _).ne,
    ← expNeg_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr
      ⟨(hg _ _ _).ne, (hg _ _ _).ne⟩)]

/-- The probes are separated by one half of the chromosome. A chromosome-wide
recombination parameter of twice ρ gives exactly ρ between the probes. -/
def probes : Fin 2 → GenomicProbe := ![⟨0, by norm_num⟩, ⟨1/2, by norm_num⟩]

theorem agreement_curve {ρ : ℝ} (hρ : 0 ≤ ρ) :
    jointAgreement (2*ρ) probes =
      ENNReal.ofReal ((ρ^2 + 20*ρ + 80) / (4*(ρ+4)*(ρ+15))) := by
  rw [agreement_laplace _ (by positivity)]
  have h := fullARG_two_probe_pair_laplace (2*ρ) (by positivity) (probes 0) (probes 1)
    (by norm_num [probes]) (show (0:ℝ) ≤ 1 by norm_num) (show (0:ℝ) ≤ 1 by norm_num)
  simp only [ENNReal.ofReal_one, one_mul] at h
  rw [h]
  congr 1
  norm_num [probes, kappa, wn, Eblock]
  field_simp
  ring

theorem one_class_ewens : Rhone.Probability.esf (2:ℝ) (Nat.Partition.indiscrete 2) = 1/3 := by
  norm_num [Rhone.Probability.esf, Nat.Partition.indiscrete_parts (show 2 ≠ 0 by decide),
    Rhone.Combinatorics.partWeight, Nat.factorial, ascPochhammer_succ_eval]

theorem positive_recombination_lt_ewens {ρ : ℝ} (hρ : 0 < ρ) :
    (jointAgreement (2*ρ) probes).toReal <
      Rhone.Probability.esf (2:ℝ) (Nat.Partition.indiscrete 2) := by
  rw [agreement_curve hρ.le, ENNReal.toReal_ofReal (by positivity), one_class_ewens,
    div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg ρ]

theorem ewens_counterexample :
    (jointAgreement 4 probes).toReal = 31/102 ∧
    (jointAgreement 4 probes).toReal ≠
      Rhone.Probability.esf (2:ℝ) (Nat.Partition.indiscrete 2) := by
  have h := agreement_curve (ρ := 2) (by norm_num)
  norm_num at h
  rw [h, one_class_ewens]
  norm_num

end Rhone.Statistics.LinkedHaplotypeAgreement
