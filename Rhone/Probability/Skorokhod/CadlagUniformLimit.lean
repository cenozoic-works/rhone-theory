/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.External.RandomTrees.Skorokhod.Basic
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Uniform limits of càdlàg maps into complete metric states -/

@[expose] public section

namespace Rhone.MarkovChain
open Filter Topology

theorem isCadlag_of_tendstoUniformly {I A E : Type*} [Preorder A] [TopologicalSpace A]
    [MetricSpace E] [CompleteSpace E] {l : Filter I} [l.NeBot]
    {f : I → A → E} {g : A → E} (hf : ∀ i, IsCadlag (f i))
    (h : TendstoUniformly f g l) : IsCadlag g := by
  have hclose := Metric.tendstoUniformly_iff.mp h
  constructor
  · intro a
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨i,hi⟩ := (hclose (ε / 3) (by positivity)).exists
    have hright : Tendsto (f i) (𝓝[>] a) (𝓝 (f i a)) := (hf i).isRightContinuous a
    filter_upwards [Metric.tendsto_nhds.mp hright (ε / 3) (by positivity)] with t ht
    have hta := dist_triangle (g t) (f i t) (g a)
    have htb := dist_triangle (f i t) (f i a) (g a)
    rw [dist_comm (f i a) (g a)] at htb
    linarith [hi t,hi a]
  · intro a
    by_cases hA : (𝓝[<] a).NeBot
    · let : (𝓝[<] a).NeBot := hA
      have hc : Cauchy ((𝓝[<] a).map g) := by
        refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
        intro ε hε
        obtain ⟨i,hi⟩ := (hclose (ε / 4) (by positivity)).exists
        obtain ⟨b,hb⟩ := (hf i).tendsto_nhdsLT a
        let S := {t | dist (f i t) b < ε / 4}
        have hS : S ∈ 𝓝[<] a := Metric.tendsto_nhds.mp hb (ε / 4) (by positivity)
        refine ⟨g '' S,image_mem_map hS,?_⟩
        rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
        change dist (f i u) b < ε / 4 at hu
        change dist (f i v) b < ε / 4 at hv
        have h1 := dist_triangle (g u) (f i u) (g v)
        have h2 := dist_triangle (f i u) b (g v)
        have h3 := dist_triangle b (f i v) (g v)
        rw [dist_comm b (f i v),dist_comm (f i v) (g v)] at h3
        linarith [hi u,hi v]
      exact CompleteSpace.complete hc
    · have hbot : 𝓝[<] a = ⊥ := by
        by_contra hn
        exact hA ⟨hn⟩
      exact ⟨g a, hbot ▸ tendsto_bot⟩

theorem exists_isCadlag_of_uniformly_cauchy_seq {A E : Type*}
    [Preorder A] [TopologicalSpace A] [MetricSpace E] [CompleteSpace E]
    (f : ℕ → A → E) (hf : ∀ n, IsCadlag (f n))
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ a : A,
      dist (f m a) (f n a) < ε) :
    ∃ g : A → E, IsCadlag g ∧ TendstoUniformly f g atTop := by
  have hc (a : A) : CauchySeq (fun n => f n a) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := h ε hε
    exact ⟨N,fun m hm n hn => hN m hm n hn a⟩
  choose g hg using fun a => cauchySeq_tendsto_of_complete (hc a)
  have huv : TendstoUniformly f g atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := h (ε / 2) (by positivity)
    filter_upwards [eventually_ge_atTop N] with n hn
    intro a
    have hlim : Tendsto (fun m => dist (f m a) (f n a)) atTop
        (𝓝 (dist (g a) (f n a))) := (hg a).dist tendsto_const_nhds
    have hbound : ∀ᶠ m in atTop, dist (f m a) (f n a) ≤ ε / 2 :=
      (eventually_ge_atTop N).mono fun m hm => (hN m hm n hn a).le
    exact (le_of_tendsto hlim hbound).trans_lt (by linarith)
  exact ⟨g,isCadlag_of_tendstoUniformly hf huv,huv⟩

open External.RandomTrees.Skorokhod

theorem isCadlag_comp_timeChange {T : ℝ} {E : Type*} [TopologicalSpace E]
    (p : D T E) (σ : TimeChange T) : IsCadlag (fun t => p (σ t)) := by
  constructor
  · intro t
    exact ((isCadlag p).isRightContinuous (σ t)).comp
      σ.continuous.continuousWithinAt (fun _ ht => σ.strictMono ht)
  · intro t
    obtain ⟨l,hl⟩ := (isCadlag p).tendsto_nhdsLT (σ t)
    refine ⟨l,hl.comp (tendsto_nhdsWithin_iff.mpr ?_)⟩
    exact ⟨σ.continuous.continuousWithinAt,
      (show ∀ᶠ u in 𝓝[<] t, u < t from self_mem_nhdsWithin).mono
        (fun _ hu => σ.strictMono hu)⟩

theorem exists_tendsto_compactJ1_of_cauchy_alignment {T : ℝ} {E : Type*}
    [MetricSpace E] [CompleteSpace E] (hT : 0 ≤ T) (p : ℕ → D T E) (σ : ℕ → TimeChange T)
    (hσ : Tendsto (fun n => ⨆ t : Set.Icc (0 : ℝ) T, |(σ n t : ℝ) - t|) atTop (𝓝 0))
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t : Set.Icc (0 : ℝ) T,
      dist (p m (σ m t)) (p n (σ n t)) < ε) :
    ∃ q : D T E, Tendsto p atTop (𝓝 q) := by
  obtain ⟨g,hg,hlim⟩ := exists_isCadlag_of_uniformly_cauchy_seq
    (fun n t => p n (σ n t)) (fun n => isCadlag_comp_timeChange (p n) (σ n)) h
  let q : D T E := ⟨g,hg⟩
  refine ⟨q,tendsto_iff_exists_timeChange.mpr ⟨σ,hσ,?_⟩⟩
  have hn : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0,le_rfl,hT⟩⟩
  have hbd (n : ℕ) : BddAbove (Set.range fun t : Set.Icc (0 : ℝ) T =>
      dist (p n (σ n t)) (q t)) := by
    simp_rw [dist_comm (p n (σ n _))]
    exact bddAbove_range_dist q (p n) (σ n)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hlim (ε / 2) (by positivity)] with n hnε
  have hnon : 0 ≤ ⨆ t : Set.Icc (0 : ℝ) T, dist (p n (σ n t)) (q t) :=
    le_ciSup_of_le (hbd n) ⟨0,le_rfl,hT⟩ dist_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnon]
  exact (ciSup_le fun t => (by
    rw [dist_comm]
    exact (hnε t).le : dist (p n (σ n t)) (q t) ≤ ε / 2)).trans_lt (by linarith)

private theorem timeChange_apply_start {T : ℝ} (hT : 0 ≤ T) (σ : TimeChange T) :
    σ ⟨0,le_rfl,hT⟩ = ⟨0,le_rfl,hT⟩ := by
  let bot : Set.Icc (0 : ℝ) T := ⟨0,le_rfl,hT⟩
  have hle : bot ≤ σ.symm bot := (σ.symm bot).property.1
  have he := σ.monotone hle
  rw [σ.apply_symm_apply] at he
  exact le_antisymm he (σ bot).property.1

theorem exists_timeChange_of_uniformly_cauchy_nondegenerate_clocks {T : ℝ}
    (hT : 0 ≤ T) (σ : ℕ → TimeChange T) {c : ℝ} (hc : 0 < c)
    (hlower : ∀ n, ∀ x y : Set.Icc (0 : ℝ) T, x ≤ y →
      c * ((y : ℝ) - x) ≤ (σ n y : ℝ) - σ n x)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t : Set.Icc (0 : ℝ) T,
      dist (σ m t) (σ n t) < ε) :
    ∃ τ : TimeChange T, TendstoUniformly (fun n t => σ n t) (fun t => τ t) atTop := by
  let A := Set.Icc (0 : ℝ) T
  obtain ⟨f,_,hf⟩ := exists_isCadlag_of_uniformly_cauchy_seq
    (fun n t => σ n t) (fun n => (σ n).continuous.isCadlag) h
  have hfCont : Continuous f := hf.continuous ((Eventually.of_forall fun n => (σ n).continuous).frequently)
  have hmono : StrictMono f := by
    intro a b hab
    have ha := (continuous_subtype_val.tendsto (f a)).comp (hf.tendsto_at a)
    have hb := (continuous_subtype_val.tendsto (f b)).comp (hf.tendsto_at b)
    have hl : c * ((b : ℝ) - a) ≤ (f b : ℝ) - f a :=
      le_of_tendsto_of_tendsto tendsto_const_nhds (hb.sub ha)
        (Eventually.of_forall fun n => hlower n a b hab.le)
    change (f a : ℝ) < f b
    exact sub_pos.mp ((mul_pos hc (sub_pos.mpr (show (a : ℝ) < b from hab))).trans_le hl)
  let a : A := ⟨0,le_rfl,hT⟩
  let b : A := ⟨T,hT,le_rfl⟩
  have ha : f a = a := by
    have h0 (n : ℕ) : σ n a = a := timeChange_apply_start hT _
    exact tendsto_nhds_unique (hf.tendsto_at a) (by simp only [h0,tendsto_const_nhds])
  have hb : f b = b := by
    have h1 (n : ℕ) : σ n b = b := TimeChange.apply_top (σ n) hT
    exact tendsto_nhds_unique (hf.tendsto_at b) (by simp only [h1,tendsto_const_nhds])
  let : PreconnectedSpace A := Subtype.preconnectedSpace isPreconnected_Icc
  have hR : IsPreconnected (Set.range f) := by
    rw [← Set.image_univ]
    exact isPreconnected_univ.image f hfCont.continuousOn
  have hsurj : Function.Surjective f := by
    intro z
    have hza : z ∈ Set.Icc a b := z.property
    have ham : a ∈ Set.range f := ⟨a,ha⟩
    have hbm : b ∈ Set.range f := ⟨b,hb⟩
    exact hR.ordConnected.out ham hbm hza
  exact ⟨hmono.orderIsoOfSurjective f hsurj,hf⟩

theorem exists_tendsto_compactJ1_of_cauchy_composed_alignment {T : ℝ} {E : Type*}
    [MetricSpace E] [CompleteSpace E] (hT : 0 ≤ T) (p : ℕ → D T E) (σ : ℕ → TimeChange T)
    {c : ℝ} (hc : 0 < c)
    (hlower : ∀ n, ∀ x y : Set.Icc (0 : ℝ) T, x ≤ y →
      c * ((y : ℝ) - x) ≤ (σ n y : ℝ) - σ n x)
    (hclock : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t : Set.Icc (0 : ℝ) T,
      dist (σ m t) (σ n t) < ε)
    (hstate : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t : Set.Icc (0 : ℝ) T,
      dist (p m (σ m t)) (p n (σ n t)) < ε) :
    ∃ q : D T E, Tendsto p atTop (𝓝 q) := by
  obtain ⟨τ,hτ⟩ := exists_timeChange_of_uniformly_cauchy_nondegenerate_clocks hT σ hc hlower hclock
  let κ (n : ℕ) := τ.symm.trans (σ n)
  refine exists_tendsto_compactJ1_of_cauchy_alignment hT p κ ?_ ?_
  · have hne : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0,le_rfl,hT⟩⟩
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hτ (ε / 2) (by positivity)] with n hn
    have hnon : 0 ≤ ⨆ t : Set.Icc (0 : ℝ) T, |(κ n t : ℝ) - t| := by
      refine le_ciSup_of_le ⟨T,?_⟩ ⟨0,le_rfl,hT⟩ (abs_nonneg _)
      rintro _ ⟨t,rfl⟩
      exact TimeChange.abs_sub_le (κ n) hT t
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hnon]
    refine (ciSup_le fun t => ?_).trans_lt (by linarith : ε / 2 < ε)
    have hh := (hn (τ.symm t)).le
    rw [τ.apply_symm_apply] at hh
    change |(t : ℝ) - (σ n (τ.symm t) : ℝ)| ≤ ε / 2 at hh
    rw [abs_sub_comm] at hh
    exact hh
  · intro ε hε
    obtain ⟨N,hN⟩ := hstate ε hε
    exact ⟨N,fun m hm n hn t => hN m hm n hn (τ.symm t)⟩

end Rhone.MarkovChain
