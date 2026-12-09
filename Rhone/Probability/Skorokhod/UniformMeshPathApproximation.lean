module
public import Rhone.Probability.Skorokhod.TimeMeshJ1
public import Mathlib.Tactic

/-! # Uniform mesh path approximation -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Finset Set

namespace Rhone.MarkovChain

open Rhone.MarkovChain.External.RandomTrees.Skorokhod

def uniformMesh {T : ℝ} (hT : 0<T) (m : ℕ) : StrictTimeMesh m T :=
  ⟨fun j => ⟨T*(j.val:ℝ)/(m+1:ℝ), by positivity, by
    rw [div_le_iff₀ (by positivity : 0<(m+1:ℝ))]
    have hj : (j.val:ℝ)≤(m+1:ℝ) := by exact_mod_cast (show j.val≤m+1 by omega)
    gcongr⟩,
    by intro j k hjk; change T*(j.val:ℝ)/(m+1:ℝ)<T*(k.val:ℝ)/(m+1:ℝ)
       gcongr; exact_mod_cast hjk,
    by simp, by simp only [Fin.val_last,Nat.cast_add,Nat.cast_one]; exact mul_div_cancel_right₀ _ (by positivity)⟩

def meshLowerIndex {T : ℝ} (hT : 0<T) (m : ℕ) (x : Set.Icc (0:ℝ) T) : Fin (m+2) :=
  (Finset.univ.filter (fun j => (uniformMesh hT m).val j≤x)).max'
    ⟨0,mem_filter.mpr ⟨mem_univ _, (uniformMesh hT m).property.2.1.le.trans x.property.1⟩⟩

theorem meshLower_le {T : ℝ} (hT : 0<T) (m : ℕ) (x : Set.Icc (0:ℝ) T) :
    (uniformMesh hT m).val (meshLowerIndex hT m x)≤x := by
  have hm : meshLowerIndex hT m x∈Finset.univ.filter (fun j : Fin (m+2) => (uniformMesh hT m).val j≤x) :=
    Finset.max'_mem _ _
  exact (mem_filter.mp hm).2

theorem meshLower_gap {T : ℝ} (hT : 0<T) (m : ℕ) (x : Set.Icc (0:ℝ) T) :
    (x:ℝ)-((uniformMesh hT m).val (meshLowerIndex hT m x):ℝ)≤T/(m+1:ℝ) := by
  let j := meshLowerIndex hT m x
  by_cases h : j=Fin.last (m+1)
  · have hz : ((uniformMesh hT m).val (meshLowerIndex hT m x):ℝ)=T :=
      (congrArg (fun i => ((uniformMesh hT m).val i:ℝ)) h).trans (uniformMesh hT m).property.2.2
    linarith [x.property.2,show 0≤T/(m+1:ℝ) by positivity]
  · have hj : j.val<m+1 := by
      have hne : j.val≠m+1 := fun hh => h (Fin.ext hh)
      omega
    let k : Fin (m+2) := ⟨j.val+1,by omega⟩
    have hk : x<(uniformMesh hT m).val k := by
      by_contra! hn
      have hm : k∈Finset.univ.filter (fun i : Fin (m+2) => (uniformMesh hT m).val i≤x) :=
        mem_filter.mpr ⟨mem_univ _,hn⟩
      have hh : k≤j := Finset.le_max' _ _ hm
      exact (Nat.not_succ_le_self _) hh
    change (x:ℝ)-(T*(j.val:ℝ)/(m+1:ℝ))≤T/(m+1:ℝ)
    have hk' : (x:ℝ)<T*((j.val+1:ℕ):ℝ)/(m+1:ℝ) := hk
    rw [Nat.cast_add,Nat.cast_one,mul_add,add_div,mul_one] at hk'
    linarith

def observeUniformMesh {T : ℝ} (hT : 0<T) (m : ℕ) {E : Type*} [TopologicalSpace E]
    (p : D T E) : D T E :=
  timeMeshPath (uniformMesh hT m) (fun i => p ((uniformMesh hT m).val i))

theorem observeUniformMesh_apply {T : ℝ} (hT : 0<T) (m : ℕ) {E : Type*} [TopologicalSpace E]
    (p : D T E) (t : Set.Icc (0:ℝ) T) :
    observeUniformMesh hT m p t = p ((uniformMesh hT m).val (meshLowerIndex hT m t)) := rfl

theorem dist_observeUniformMesh_le {T : ℝ} (hT : 0<T) (m : ℕ) {E : Type*} [MetricSpace E]
    (p : D T E) (ε : ℝ) (h :
      ∀ s t : Set.Icc (0:ℝ) T, s≤t → (t:ℝ)-(s:ℝ)≤T/(m+1:ℝ) → dist (p t) (p s)≤ε) :
    dist p (observeUniformMesh hT m p)≤ε := by
  have : Nonempty (Set.Icc (0:ℝ) T) := ⟨(uniformMesh hT m).val 0⟩
  refine (dist_le_iSup_dist _ _).trans (ciSup_le fun t => ?_)
  rw [observeUniformMesh_apply]
  exact h _ _ (meshLower_le hT m t) (meshLower_gap hT m t)

theorem tendsto_observeUniformMesh_of_continuous {T : ℝ} (hT : 0<T) {E : Type*} [MetricSpace E]
    (p : D T E) (hp : Continuous (fun t => p t)) :
    Tendsto (fun m => observeUniformMesh hT m p) atTop (𝓝 p) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hp) (ε/2) (by positivity)
  have hd : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop := by
    simpa only [Nat.cast_add,Nat.cast_one,Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
  have hh : Tendsto (fun m : ℕ => T/(m+1:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hd
  filter_upwards [hh.eventually (gt_mem_nhds hδ)] with m hm
  rw [dist_comm]
  refine (dist_observeUniformMesh_le hT m p (ε/2) ?_).trans_lt (by linarith)
  intro s t hst hgap
  apply (hmod (a:=t) (b:=s) ?_).le
  change dist (t:ℝ) (s:ℝ)<δ
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (s:ℝ)≤(t:ℝ) from hst))]
  exact hgap.trans_lt hm

end Rhone.MarkovChain
