/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.BackgroundAncestry.LinkedNeutralBackgroundDiscrete
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! # Uniform generation-scale consistency in a continuously changing background -/

@[expose] public section

namespace Rhone.Statistics.LinkedNeutralBackgroundFlow.Background

open Filter Topology Rhone.MarkovChain Rhone.MarkovChain.TwoTypeAugmented
open scoped Matrix.Norms.Operator

noncomputable def finiteStep (B : Background) (n : ℕ) (s : ℝ) : FinChain LinkedPairState :=
  linkedPairChain (census_pos n) 1 one_pos (B.roundedCount s n) (B.rareSwitch s n) (B.roundedDonor s n)

noncomputable def finiteGenerator (B : Background) (n : ℕ) (s : ℝ) :
    Matrix LinkedPairState LinkedPairState ℝ := (census n : ℝ) • ((B.finiteStep n s).P - 1)

variable {I : Type*} {L : Filter I} {n : I → ℕ} {s : I → ℝ} {t : ℝ}

theorem moving_donor_limit (B : Background) (hn : Tendsto n L atTop) (hs : Tendsto s L (𝓝 t)) :
    Tendsto (fun i => (B.roundedDonor (s i) (n i) : ℝ)) L (𝓝 (B.frequency t)) := by
  have hc := (B.frequency_continuous.tendsto t).comp hs
  have he : Tendsto (fun i => (3:ℝ)/census (n i)) L (𝓝 0) :=
    tendsto_const_nhds.div_atTop (census_infty.comp hn)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [he.eventually_lt_const (half_pos hε),Metric.tendsto_nhds.mp hc (ε/2) (half_pos hε)] with i hi hx
  have hd : dist (B.roundedDonor (s i) (n i) : ℝ) (B.frequency (s i)) < ε/2 :=
    (B.roundedCount_error _ _).trans_lt hi
  change dist (B.frequency (s i)) (B.frequency t) < ε/2 at hx
  exact (dist_triangle _ (B.frequency (s i)) _).trans_lt (by linarith)

theorem moving_switch_limits (B : Background) (hn : Tendsto n L atTop) (hs : Tendsto s L (𝓝 t)) :
    Tendsto (fun i => (B.rareSwitch (s i) (n i) : ℝ)) L (𝓝 0) ∧
    Tendsto (fun i => (census (n i) : ℝ)*(B.rareSwitch (s i) (n i) : ℝ)) L (𝓝 (B.recombination t)) := by
  have hc := (B.recombination_continuous.tendsto t).comp hs
  have h := hc.div_atTop (census_infty.comp hn)
  have he := h.eventually_lt_const (show (0:ℝ)<1 by norm_num)
  constructor
  · exact h.congr' (he.mono fun i hi => (min_eq_right hi.le).symm)
  · apply hc.congr'
    filter_upwards [he] with i hi
    change B.recombination (s i) / census (n i) < 1 at hi
    change B.recombination (s i) = (census (n i) : ℝ)*min 1 _
    rw [min_eq_right hi.le]
    field_simp [show (census (n i) : ℝ) ≠ 0 by exact_mod_cast (census_pos _).ne']

theorem finiteGenerator_moving (B : Background) (hn : Tendsto n L atTop) (hs : Tendsto s L (𝓝 t)) :
    Tendsto (fun i => B.finiteGenerator (n i) (s i)) L (𝓝 (B.generator t)) := by
  apply tendsto_pi_nhds.mpr
  intro a
  apply tendsto_pi_nhds.mpr
  intro z
  rcases a with ⟨b,c⟩ | b
  · have e := tendsto_linkedPairGenerator (fun i => census_pos (n i)) (fun _ => 1) (fun _ => one_pos)
      (fun i => B.roundedCount (s i) (n i)) (fun i => (B.roundedCount_interior (s i) (n i)).1)
      (fun i => (B.roundedCount_interior (s i) (n i)).2)
      (fun i => B.rareSwitch (s i) (n i)) (fun i => B.roundedDonor (s i) (n i))
      (B.frequency_pos _) (B.frequency_lt_one _) (B.moving_donor_limit hn hs)
      (B.moving_switch_limits hn hs).1 (B.moving_switch_limits hn hs).2 (B.moving_donor_limit hn hs)
      b c (fun u v => pairAtom (.inl (u,v)) z) (fun u => pairAtom (.inr u) z)
    simpa [finiteGenerator,finiteStep,linkedPairChain,linkedPairP,Matrix.one_apply,pairAtom,
      generator,linkedPairQ] using e
  · simp [finiteGenerator,finiteStep,linkedPairChain,linkedPairP,Matrix.one_apply,pairAtom,generator,linkedPairQ]
    exact tendsto_const_nhds

theorem finiteGenerator_uniform (B : Background) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn B.finiteGenerator B.generator atTop K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro t ht
  have hs : Tendsto Prod.snd (atTop (α := ℕ) ×ˢ 𝓝[K] t) (𝓝 t) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hQ : Continuous B.generator := continuous_pi fun i => continuous_pi (B.generator_continuous i)
  exact (((hQ.tendsto t).comp hs).prodMk_nhds (B.finiteGenerator_moving tendsto_fst hs)).mono_right
    (nhds_le_uniformity _)

end Rhone.Statistics.LinkedNeutralBackgroundFlow.Background
