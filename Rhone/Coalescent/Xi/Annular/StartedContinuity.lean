/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.Annular.StartedInitial
public import Rhone.Coalescent.Xi.InfiniteSkorokhodPath

/-! # Pathwise continuity in the initial partition on the shared annular source -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter MeasureTheory Rhone.MarkovChain Set Topology
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped NNReal ExchangeablePartition

local instance (n : ℕ) : TopologicalSpace (Setoid (Fin n)) := ⊥
local instance (n : ℕ) : DiscreteTopology (Setoid (Fin n)) := ⟨rfl⟩

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
theorem eventually_prefix_eq_of_tendsto {ι : Type*} {l : Filter ι} {R : ι → EInf} {p : EInf}
    (h : Tendsto R l (𝓝 p)) (n : ℕ) : ∀ᶠ i in l, restrictInf n (R i) = restrictInf n p := by
  have hp := ((continuous_restrictInf n).tendsto p).comp h
  rw [nhds_discrete] at hp
  exact tendsto_pure.mp hp

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularGraphicalPathFrom_eventually_prefix_agreement {ι : Type*} {l : Filter ι}
    {R : ι → EInf} {p : EInf} (h : Tendsto R l (𝓝 p)) (n : ℕ) :
    ∀ᶠ i in l, ∀ (u : XiAnnularGraphicalInput) (t : ℝ≥0),
      restrictInf n (xiAnnularGraphicalPathFrom (R i) u t) =
        restrictInf n (xiAnnularGraphicalPathFrom p u t) :=
  (eventually_prefix_eq_of_tendsto h n).mono fun _ he u t =>
    restrictInf_xiAnnularGraphicalPathFrom_eq_of_initial_prefix_eq u he t

/-- Source: berestycki2009, sec. 1.1, Definition 1.1. -/
theorem dist_xiAnnularGraphicalPathFrom_le (u : XiAnnularGraphicalInput) (R S : EInf)
    (t : ℝ≥0) :
    dist (xiAnnularGraphicalPathFrom R u t) (xiAnnularGraphicalPathFrom S u t) ≤ dist R S := by
  by_cases h : R = S
  · subst S
    simp
  have h' : partitionPrefixes R ≠ partitionPrefixes S :=
    fun he => h (injective_partitionPrefixes he)
  let n := PiNat.firstDiff (partitionPrefixes R) (partitionPrefixes S)
  have hn : dist R S = (1 / 2 : ℝ) ^ n :=
    PiNat.dist_eq_of_ne h'
  rw [hn]
  apply (PiNat.mem_cylinder_iff_dist_le
    (x := partitionPrefixes (xiAnnularGraphicalPathFrom S u t))
    (y := partitionPrefixes (xiAnnularGraphicalPathFrom R u t)) (n := n)).mp
  apply PiNat.mem_cylinder_iff.mpr
  intro m hm
  have he : restrictInf m R = restrictInf m S := by
    exact (PiNat.mem_cylinder_iff.mp ((PiNat.mem_cylinder_iff_dist_le
      (x := partitionPrefixes S) (y := partitionPrefixes R) (n := n)).mpr hn.le)) m hm
  exact restrictInf_xiAnnularGraphicalPathFrom_eq_of_initial_prefix_eq u he t

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem isCadlag_comp_strictMono_continuous {A B E : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace E] [Preorder A] [Preorder B]
    {f : B → E} {g : A → B} (hf : IsCadlag f) (hg : Continuous g) (hm : StrictMono g) :
    IsCadlag (f ∘ g) := by
  constructor
  · intro a
    have hright : Tendsto f (𝓝[>] g a) (𝓝 (f (g a))) := hf.isRightContinuous (g a)
    have hs : ∀ᶠ b in 𝓝[>] a, b ∈ Ioi a := self_mem_nhdsWithin
    have ht : Tendsto g (𝓝[>] a) (𝓝[>] g a) :=
      tendsto_nhdsWithin_iff.mpr ⟨(hg.tendsto a).mono_left nhdsWithin_le_nhds,
        hs.mono fun _ hb => hm hb⟩
    exact hright.comp ht
  · intro a
    obtain ⟨v, hv⟩ := hf.tendsto_nhdsLT (g a)
    have hs : ∀ᶠ b in 𝓝[<] a, b ∈ Iio a := self_mem_nhdsWithin
    have ht : Tendsto g (𝓝[<] a) (𝓝[<] g a) :=
      tendsto_nhdsWithin_iff.mpr ⟨(hg.tendsto a).mono_left nhdsWithin_le_nhds,
        hs.mono fun _ hb => hm hb⟩
    exact ⟨v, hv.comp ht⟩

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
def xiAnnularStartedCompactPath (u : XiAnnularGraphicalInput)
    (hu : ∀ R, IsCadlag (xiAnnularGraphicalPathFrom R u)) (T : ℝ) (R : EInf) :
    D T EInf := by
  let g (t : Icc (0 : ℝ) T) : ℝ≥0 := ⟨t.val, t.property.1⟩
  have hg : Continuous g := continuous_subtype_val.subtype_mk (fun t => t.property.1)
  have hm : StrictMono g := fun _ _ h => h
  exact ⟨xiAnnularGraphicalPathFrom R u ∘ g, isCadlag_comp_strictMono_continuous (hu R) hg hm⟩

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem dist_xiAnnularStartedCompactPath_le (u : XiAnnularGraphicalInput)
    (hu : ∀ R, IsCadlag (xiAnnularGraphicalPathFrom R u)) {T : ℝ} (hT : 0 ≤ T) (R S : EInf) :
    dist (xiAnnularStartedCompactPath u hu T R) (xiAnnularStartedCompactPath u hu T S) ≤
      dist R S := by
  have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
  refine (dist_le_iSup_dist _ _).trans (ciSup_le fun t => ?_)
  exact dist_xiAnnularGraphicalPathFrom_le u R S ⟨t.val, t.property.1⟩

private theorem skorokhod_dist_eval_zero_le {E : Type*} [MetricSpace E] {T : ℝ}
    (hT : 0 ≤ T) (f g : D T E) : dist (f ⟨0, le_rfl, hT⟩) (g ⟨0, le_rfl, hT⟩) ≤ dist f g := by
  rw [dist_eq_j1Dist, j1Dist]
  apply le_ciInf
  intro σ
  refine le_max_of_le_right ?_
  let t : Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
  have he : σ t = t := TimeChange.apply_zero σ hT
  simpa only [he] using le_ciSup (bddAbove_range_dist f g σ) t

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem dist_xiAnnularStartedCompactPath_eq (u : XiAnnularGraphicalInput)
    (hu : ∀ R, IsCadlag (xiAnnularGraphicalPathFrom R u))
    (hstart : ∀ R, xiAnnularGraphicalPathFrom R u 0 = R) {T : ℝ} (hT : 0 ≤ T) (R S : EInf) :
    dist (xiAnnularStartedCompactPath u hu T R) (xiAnnularStartedCompactPath u hu T S) =
      dist R S := by
  apply le_antisymm (dist_xiAnnularStartedCompactPath_le u hu hT R S)
  have h := skorokhod_dist_eval_zero_le hT
    (xiAnnularStartedCompactPath u hu T R) (xiAnnularStartedCompactPath u hu T S)
  change dist (xiAnnularGraphicalPathFrom R u 0) (xiAnnularGraphicalPathFrom S u 0) ≤ _ at h
  rwa [hstart R, hstart S] at h

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
def xiAnnularStartedIntegerPathFamily (u : XiAnnularGraphicalInput)
    (hu : ∀ R, IsCadlag (xiAnnularGraphicalPathFrom R u)) (R : EInf) : XiInfinitePathSpace :=
  fun h => xiAnnularStartedCompactPath u hu (xiIntegerHorizon h) R

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem continuous_xiAnnularStartedIntegerPathFamily (u : XiAnnularGraphicalInput)
    (hu : ∀ R, IsCadlag (xiAnnularGraphicalPathFrom R u)) :
    Continuous (xiAnnularStartedIntegerPathFamily u hu) := by
  apply continuous_pi
  intro h
  apply (LipschitzWith.of_dist_le_mul (K := 1) (f := fun R =>
    xiAnnularStartedCompactPath u hu (xiIntegerHorizon h) R) fun R S => ?_).continuous
  simpa only [NNReal.coe_one, one_mul] using
    dist_xiAnnularStartedCompactPath_le u hu (xiIntegerHorizon_pos h).le R S

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularGraphicalInputLaw_ae_started_isometric_horizons (Ξ : Measure RankedMass)
    [IsFiniteMeasure Ξ] :
    ∀ᵐ u ∂xiAnnularGraphicalInputLaw Ξ (xiKingmanRate Ξ),
      ∃ hu : ∀ R, IsCadlag (xiAnnularGraphicalPathFrom R u),
        (∀ T : ℝ, 0 ≤ T → Isometry (xiAnnularStartedCompactPath u hu T)) ∧
          Continuous (xiAnnularStartedIntegerPathFamily u hu) := by
  filter_upwards [xiAnnularGraphicalInputLaw_ae_started_cadlag Ξ (xiKingmanRate Ξ),
    xiAnnularGraphicalInputLaw_ae_start_all Ξ] with u hu hstart
  refine ⟨hu, fun _ hT => Isometry.of_dist_eq fun R S => ?_, ?_⟩
  · exact dist_xiAnnularStartedCompactPath_eq u hu hstart hT R S
  · exact continuous_xiAnnularStartedIntegerPathFamily u hu

end Rhone.Coalescent.ExchangeablePartition
