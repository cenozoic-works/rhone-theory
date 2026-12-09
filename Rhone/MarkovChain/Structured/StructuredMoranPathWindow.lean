module
public import Rhone.MarkovChain.Structured.StructuredMoranMaximalBound
public import Rhone.MarkovChain.JumpProcesses.RateChainGlobalPath

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set Finset
open scoped NNReal ENNReal

namespace Rhone.Probability.StructuredMoranPathWindow

open Rhone.MarkovChain StructuredMoranGrid StructuredMoranMaximalBound StructuredMoranIncrementBound

def rationalDate (s u : ℝ≥0) : ℕ→ℝ≥0
  | 0 => u
  | n+1 => max s (min u (Real.toNNReal ((Encodable.decode (α:=ℚ) n).getD 0 : ℝ)))

theorem rationalDate_mem (s u : ℝ≥0) (hs : s≤u) (n : ℕ) : rationalDate s u n ∈ Set.Icc s u := by
  cases n with
  | zero => exact ⟨hs,le_rfl⟩
  | succ n => exact ⟨le_max_left _ _,max_le hs (min_le_left _ _)⟩

theorem exists_rationalDate_right (s u t : ℝ≥0) (hst : s≤t) (htu : t<u) (δ : ℝ) (hδ : 0<δ) :
    ∃ n, t<rationalDate s u n ∧ dist (rationalDate s u n) t<δ := by
  have ht' : (t:ℝ) < min (u:ℝ) ((t:ℝ)+δ) := lt_min htu (by linarith)
  obtain ⟨r,hr,hru⟩ := exists_rat_btwn ht'
  let v := Real.toNNReal (r:ℝ)
  have hv : (v:ℝ)=(r:ℝ) := Real.coe_toNNReal _ ((t.property).trans hr.le)
  have hv₁ : t<v := by apply NNReal.coe_lt_coe.mp; rwa [hv]
  have hv₂ : v≤u := by
    apply NNReal.coe_le_coe.mp
    rw [hv]
    exact hru.le.trans (min_le_left _ _)
  have he : rationalDate s u (Encodable.encode r+1)=v := by
    simp only [rationalDate,Encodable.encodek,Option.getD_some]
    rw [min_eq_right hv₂,max_eq_right (hst.trans hv₁.le)]
  refine ⟨Encodable.encode r+1,he.symm ▸ hv₁,?_⟩
  rw [he,NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (t:ℝ)≤(v:ℝ) from hv₁.le)),hv]
  linarith [hru.trans_le (min_le_right _ _)]

theorem right_window_seen {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {f : ℝ≥0→A} (hf : IsRightContinuous f)
    {s u t : ℝ≥0} (hst : s≤t) (htu : t≤u) :
    ∃ n, f (rationalDate s u n)=f t := by
  rcases htu.eq_or_lt with he|hlt
  · exact ⟨0,by simp [rationalDate,he]⟩
  have hnh : {v | f v=f t} ∈ 𝓝[Set.Ioi t] t :=
    (hf t).tendsto (IsOpen.mem_nhds (isOpen_discrete {f t}) (Set.mem_singleton _))
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhdsWithin_iff.mp hnh
  obtain ⟨n,hn₁,hn₂⟩ := exists_rationalDate_right s u t hst hlt δ hδ
  exact ⟨n,h ⟨hn₂,hn₁⟩⟩

variable {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}
variable [MeasurableSpace (Grid S N)] [DiscreteMeasurableSpace (Grid S N)]

theorem maximal_window_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℝ≥0→Ω→Grid S N}
    (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j) (i : S) (k : Grid S N)
    (hX : (chain hN q hq).HasFDD k P X)
    (hRC : ∀ᵐ p ∂P, IsRightContinuous (fun t => X t p))
    (r : ℝ) (hr : 0<r) (s T : ℝ≥0) :
    P {p | ∃ t ∈ Set.Icc s (s+T),
        r≤coordinateDifference i (freq (X s p i)) 4 (X t p)}
      ≤ ENNReal.ofReal (windowBound q i N T/r) := by
  let v := rationalDate s (s+T)
  have hs : s≤s+T := le_self_add
  have hdates : ∀ n, v n ∈ Set.Icc s (s+T) := rationalDate_mem s (s+T) hs
  refine (measure_mono_ae (t:={p | ∃ n, r≤coordinateDifference i (freq (X s p i)) 4 (X (v n) p)}) ?_).trans
    (path_countable_window_bound hN q hq i k hX r hr s T v
      (fun n => (hdates n).1) (fun n => (hdates n).2))
  filter_upwards [hRC] with p hp h
  obtain ⟨t,ht,hval⟩ := h
  obtain ⟨n,hn⟩ := right_window_seen hp ht.1 ht.2
  exact ⟨n,by rwa [show X (v n) p=X t p from hn]⟩

theorem chain_maximal_window_bound (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (i : S) (k : Grid S N) (r : ℝ) (hr : 0<r) (s T : ℝ≥0) :
    let R := chain hN q hq
    (R.jumpHoldLaw k) {p | ∃ t ∈ Set.Icc s (s+T),
        r≤coordinateDifference i (freq (R.globalPath s p i)) 4 (R.globalPath t p)}
      ≤ ENNReal.ofReal (windowBound q i N T/r) :=
  maximal_window_bound hN q hq i k
    ((chain hN q hq).hasFDD_globalPath k)
    ((chain hN q hq).ae_isRightContinuous_globalPath k) r hr s T

theorem chain_modulus_bound (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (i : S) (k : Grid S N) (ε : ℝ) (hε : 0<ε) (K M : ℕ) (hM : 0<M) :
    let R := chain hN q hq
    (R.jumpHoldLaw k) {p | ∃ s t : ℝ≥0, s≤t ∧ t≤K ∧ (t:ℝ)-(s:ℝ)≤1/(M:ℝ) ∧
        ε≤dist (freq (R.globalPath t p i)) (freq (R.globalPath s p i))}
    ≤ (K*M+1:ℕ) * ENNReal.ofReal (windowBound q i N (2/(M:ℝ))/(ε/2)^4) := by
  let R := chain hN q hq
  let B (j : Fin (K*M+1)) : ℝ≥0 := (j.val:ℝ≥0)/M
  let U : ℝ≥0 := 2/(M:ℝ≥0)
  let r := (ε/2)^4
  have hr : 0<r := by dsimp [r]; positivity
  let E (j : Fin (K*M+1)) := {p | ∃ t ∈ Set.Icc (B j) (B j+U),
       r≤coordinateDifference i (freq (R.globalPath (B j) p i)) 4 (R.globalPath t p)}
  have hMpos : (0:ℝ)<M := by exact_mod_cast hM
  refine (measure_mono (t:=⋃ j, E j) ?_).trans ((measure_iUnion_le E).trans ?_)
  · intro p hp
    obtain ⟨s,t,hst,htK,hgap,hobs⟩ := hp
    let j := ⌊(s:ℝ)*M⌋₊
    have hjK : j≤K*M := by
      apply Nat.floor_le_of_le
      push_cast
      exact mul_le_mul_of_nonneg_right (show (s:ℝ)≤K from hst.trans htK) (Nat.cast_nonneg _)
    let j' : Fin (K*M+1) := ⟨j,Nat.lt_succ_of_le hjK⟩
    have hB : (B j':ℝ)=(j:ℝ)/M := by simp [B,j']
    have hU : (U:ℝ)=2/(M:ℝ) := by simp [U]
    have hJ1 : (j:ℝ)≤(s:ℝ)*M := Nat.floor_le (by positivity)
    have hJ2 : (s:ℝ)*M<(j:ℝ)+1 := Nat.lt_floor_add_one _
    have hB1 : B j'≤s := by
      apply NNReal.coe_le_coe.mp
      rw [hB,div_le_iff₀ hMpos]
      exact hJ1
    have ht2 : t≤B j'+U := by
      apply NNReal.coe_le_coe.mp
      rw [NNReal.coe_add,hB,hU,← add_div,le_div_iff₀ hMpos]
      have hgap' : ((t:ℝ)-(s:ℝ))*(M:ℝ)≤1 := (le_div_iff₀ hMpos).mp hgap
      rw [sub_mul] at hgap'
      linarith
    let F (u : ℝ≥0) := freq (R.globalPath u p i)
    have ht' : B j'≤t := hB1.trans hst
    have hs' : s≤B j'+U := hst.trans ht2
    have htri := dist_triangle (F t) (F (B j')) (F s)
    have hlarge : ε/2≤dist (F t) (F (B j')) ∨ ε/2≤dist (F s) (F (B j')) := by
      by_contra! h
      rw [dist_comm (F (B j')) (F s)] at htri
      change ε≤dist (F t) (F s) at hobs
      linarith [h.1,h.2]
    have hit (u : ℝ≥0) (hu : ε/2≤dist (F u) (F (B j'))) :
        r≤coordinateDifference i (F (B j')) 4 (R.globalPath u p) := by
      unfold coordinateDifference
      change (ε/2)^4 ≤ (F u-F (B j'))^4
      have hpw := pow_le_pow_left₀ (by positivity : 0≤ε/2) hu 4
      rw [Real.dist_eq,← abs_pow,abs_of_nonneg (by positivity)] at hpw
      exact hpw
    exact Set.mem_iUnion.mpr ⟨j',hlarge.elim
      (fun h => ⟨t,⟨ht',ht2⟩,hit t h⟩) (fun h => ⟨s,⟨hB1,hs'⟩,hit s h⟩)⟩
  · calc
      _ ≤ ∑' _ : Fin (K*M+1), ENNReal.ofReal (windowBound q i N (2/(M:ℝ))/r) := by
        apply ENNReal.tsum_le_tsum
        intro j
        have h := chain_maximal_window_bound hN q hq i k r hr (B j) U
        simpa [R,U,E] using h
      _ = _ := by
        rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end Rhone.Probability.StructuredMoranPathWindow
