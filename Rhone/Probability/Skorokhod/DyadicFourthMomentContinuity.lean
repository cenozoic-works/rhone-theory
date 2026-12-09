module
public import Mathlib.Probability.Process.Kolmogorov
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Tactic

/-! # Dyadic fourth moment continuity -/

@[expose] public section
noncomputable section
open scoped Topology NNReal ENNReal
open Filter MeasureTheory Finset

namespace Rhone.MarkovChain.DyadicFourthMomentContinuity

def grid (n j : ℕ) : ℝ≥0 := j/(2:ℝ≥0)^n

def index (n : ℕ) (t : ℝ≥0) : ℕ := ⌊(t:ℝ)*(2:ℝ)^n⌋₊

def down (n : ℕ) (t : ℝ≥0) : ℝ≥0 := grid n (index n t)

def rho : ℝ≥0 := 7/8

theorem grid_coe (n j : ℕ) : (grid n j:ℝ)=j/(2:ℝ)^n := by simp [grid]

theorem grid_monotone (n : ℕ) : Monotone (grid n) := by
  intro i j h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem grid_double (n j : ℕ) : grid (n+1) (2*j)=grid n j := by
  apply NNReal.eq
  rw [grid_coe,grid_coe,pow_succ,Nat.cast_mul]
  norm_num
  ring

theorem grid_dist (n j : ℕ) : dist (grid n j) (grid n (j+1)) = (1/2:ℝ)^n := by
  rw [dist_comm, NNReal.dist_eq,grid_coe,grid_coe,abs_of_nonneg]
  · push_cast
    rw [div_pow]
    ring
  · exact sub_nonneg.mpr ((grid_monotone n) (Nat.le_succ j))

theorem index_bounds (n : ℕ) (t : ℝ≥0) :
    (index n t:ℝ)≤(t:ℝ)*(2:ℝ)^n ∧ (t:ℝ)*(2:ℝ)^n<(index n t:ℝ)+1 :=
  ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩

theorem index_double (n : ℕ) (t : ℝ≥0) :
    index (n+1) t = 2*index n t ∨ index (n+1) t = 2*index n t+1 := by
  have h := index_bounds n t
  have h' := index_bounds (n+1) t
  rw [pow_succ, ← mul_assoc] at h'
  have h₁ : (2:ℝ)*(index n t:ℝ)≤ index (n+1) t := by
    by_contra! he
    have hh : index (n+1) t<2*index n t := by exact_mod_cast he
    have hz : ((index (n+1) t+1:ℕ):ℝ)≤((2*index n t:ℕ):ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hh)
    push_cast at hz
    linarith [h.1,h'.2]
  have h₂ : (index (n+1) t:ℝ)<2*(index n t:ℝ)+2 := by linarith [h.2,h'.1]
  have H₁ : 2*index n t≤ index (n+1) t := by exact_mod_cast h₁
  have H₂ : index (n+1) t<2*index n t+2 := by exact_mod_cast h₂
  omega

theorem index_le_bound (n K : ℕ) (t : ℝ≥0) (ht : t≤K) : index n t≤K*2^n := by
  apply Nat.floor_le_of_le
  push_cast
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)

theorem down_dist (n : ℕ) (t : ℝ≥0) : dist (down n t) t ≤ (1/2:ℝ)^n := by
  have h := index_bounds n t
  have hp : 0<(2:ℝ)^n := by positivity
  rw [dist_comm,NNReal.dist_eq,down,grid_coe,abs_of_nonneg]
  · rw [div_pow,one_pow, sub_le_iff_le_add, ← add_div,le_div_iff₀ hp]
    simpa only [add_comm] using h.2.le
  · exact sub_nonneg.mpr ((div_le_iff₀ hp).mpr h.1)

theorem tendsto_down (t : ℝ≥0) : Tendsto (fun n => down n t) atTop (𝓝 t) :=
  tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun n => down_dist n t) (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))

theorem index_near (n : ℕ) (s t : ℝ≥0) (hst : dist s t < (1/2:ℝ)^n) :
    (index n s≤ index n t+1) ∧ (index n t≤ index n s+1) := by
  have hp : 0<(2:ℝ)^n := by positivity
  rw [NNReal.dist_eq,div_pow,one_pow] at hst
  have hu := abs_lt.mp hst
  have hi := index_bounds n s
  have hj := index_bounds n t
  have h₁ := (lt_div_iff₀ hp).mp hu.2
  have h₂ := (lt_div_iff₀ hp).mp (show (t:ℝ)-(s:ℝ)<1/(2:ℝ)^n by linarith [hu.1])
  have hleft : (index n s:ℝ)<(index n t:ℝ)+2 := by rw [sub_mul] at h₁; linarith [hi.1,hj.2]
  have hright : (index n t:ℝ)<(index n s:ℝ)+2 := by rw [sub_mul] at h₂; linarith [hj.1,hi.2]
  have hl : index n s< index n t+2 := by exact_mod_cast hleft
  have hr : index n t< index n s+2 := by exact_mod_cast hright
  omega

def goodOn (f : ℝ≥0→ℝ) (K : ℕ) : Prop :=
  ∀ᶠ n in atTop, ∀ j < K*2^n, dist (f (grid n j)) (f (grid n (j+1))) ≤ (rho:ℝ)^n

def Good (f : ℝ≥0→ℝ) : Prop := ∀ K : ℕ, goodOn f K

def limitAt (f : ℝ≥0→ℝ) (t : ℝ≥0) : ℝ := limUnder atTop (fun n => f (down n t))

private theorem neighbor_at_down (f : ℝ≥0→ℝ) (n K : ℕ) {s t : ℝ≥0}
    (hs : s≤K) (ht : t≤K) (hn : ∀ j < K*2^n,
      dist (f (grid n j)) (f (grid n (j+1))) ≤ (rho:ℝ)^n)
    (hst : dist s t < (1/2:ℝ)^n) :
    dist (f (down n s)) (f (down n t)) ≤ (rho:ℝ)^n := by
  have hi := index_near n s t hst
  have hibs := index_le_bound n K s hs
  have hibt := index_le_bound n K t ht
  obtain h|h|h : index n s=index n t ∨ index n s+1=index n t ∨ index n t+1=index n s := by omega
  · simp only [down,h,dist_self]
    positivity
  · unfold down
    rw [← h]
    exact hn _ (by omega)
  · unfold down
    rw [← h,dist_comm]
    exact hn _ (by omega)

private theorem fine_step (f : ℝ≥0→ℝ) (n K : ℕ) {t : ℝ≥0}
    (ht : t≤K) (hn : ∀ j < K*2^(n+1),
      dist (f (grid (n+1) j)) (f (grid (n+1) (j+1))) ≤ (rho:ℝ)^(n+1)) :
    dist (f (down n t)) (f (down (n+1) t)) ≤ (rho:ℝ)^(n+1) := by
  obtain hd|hd := index_double n t
  · simp only [down,hd,grid_double,dist_self]
    positivity
  · have hb := index_le_bound (n+1) K t ht
    unfold down
    rw [hd, ← grid_double]
    exact hn _ (by omega)

private theorem sum_tail (N : ℕ) :
    (∑' j : ℕ, (rho:ℝ)^(N+j+1)) = (rho:ℝ)^(N+1)/(1-(rho:ℝ)) := by
  simp only [show ∀ j : ℕ, N+j+1=N+1+j by omega,pow_add,tsum_mul_left]
  rw [tsum_geometric_of_lt_one]
  · ring
  · positivity
  · norm_num [rho]

theorem limitAt_tendsto (f : ℝ≥0→ℝ) (hg : Good f) (t : ℝ≥0) :
    Tendsto (fun n => f (down n t)) atTop (𝓝 (limitAt f t)) := by
  obtain ⟨K,hK⟩ := exists_nat_ge t
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hg K)
  have hf (n : ℕ) : dist (f (down (n+N) t)) (f (down (n+1+N) t)) ≤ (rho:ℝ)^(n+N+1) := by
    rw [show n+1+N=n+N+1 by omega]
    exact fine_step f (n+N) K hK (hN _ (by omega))
  have hsum : Summable (fun n : ℕ => (rho:ℝ)^(n+N+1)) := by
    have hh : Summable (fun n : ℕ => (rho:ℝ)^n) := summable_geometric_of_lt_one (by positivity) (by norm_num [rho])
    simpa [pow_add,mul_assoc] using (hh.mul_right ((rho:ℝ)^N*(rho:ℝ)))
  have hcs := cauchySeq_of_dist_le_of_summable _ hf hsum
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hcs
  have hz' : Tendsto (fun n => f (down n t)) atTop (𝓝 z) := (tendsto_add_atTop_iff_nat N).mp hz
  exact tendsto_nhds_limUnder ⟨z,hz'⟩

private theorem limitAt_dist (f : ℝ≥0→ℝ) (hg : Good f) (t : ℝ≥0) (K N : ℕ)
    (ht : t≤K) (hn : ∀ n≥N, ∀ j < K*2^n,
      dist (f (grid n j)) (f (grid n (j+1))) ≤ (rho:ℝ)^n) :
    dist (f (down N t)) (limitAt f t) ≤ (rho:ℝ)^(N+1)/(1-(rho:ℝ)) := by
  have hdist (j : ℕ) : dist (f (down (N+j) t)) (f (down (N+j+1) t)) ≤ (rho:ℝ)^(N+j+1) :=
    fine_step f (N+j) K ht (hn _ (by omega))
  have hsum : Summable (fun j : ℕ => (rho:ℝ)^(N+j+1)) := by
    have hh : Summable (fun j : ℕ => (rho:ℝ)^j) := summable_geometric_of_lt_one (by positivity) (by norm_num [rho])
    simpa [pow_add,mul_assoc,mul_comm,mul_left_comm] using (hh.mul_left ((rho:ℝ)^N*(rho:ℝ)))
  have hlim : Tendsto (fun j => f (down (N+j) t)) atTop (𝓝 (limitAt f t)) := by
    have h := (limitAt_tendsto f hg t).comp (tendsto_add_atTop_nat N)
    simpa only [Function.comp_def,add_comm] using h
  rw [← sum_tail]
  exact dist_le_tsum_of_dist_le_of_tendsto₀ _ hdist hsum hlim

theorem continuous_limitAt (f : ℝ≥0→ℝ) (hg : Good f) : Continuous (limitAt f) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_ge (t+1)
  have ht : t≤K := le_trans (by simp) hK
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hg K)
  have hsmall : Tendsto (fun N : ℕ => (rho:ℝ)^N+2*((rho:ℝ)^(N+1)/(1-(rho:ℝ)))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ => (rho:ℝ)^N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num [rho])
    have hsucc := hpow.comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def,zero_div,mul_zero,add_zero] using hpow.add ((hsucc.div_const (1-(rho:ℝ))).const_mul 2)
  obtain ⟨N,hNM,hN⟩ := ((eventually_ge_atTop M).and
    (hsmall.eventually (gt_mem_nhds hε))).exists
  have hpow : 0<(1/2:ℝ)^N := by positivity
  refine ⟨min 1 ((1/2:ℝ)^N),lt_min (by norm_num) hpow, ?_⟩
  intro s hs
  have hst := lt_of_lt_of_le hs (min_le_right _ _)
  have hsk : s≤K := by
    have hdist : dist s t<1 := lt_of_lt_of_le hs (min_le_left _ _)
    have hlt := (abs_lt.mp (by simpa only [NNReal.dist_eq] using hdist)).2
    exact le_trans (show s≤t+1 by exact_mod_cast (show (s:ℝ)≤(t:ℝ)+1 by linarith)) hK
  have hcontrol : ∀ n≥N, ∀ j < K*2^n,
      dist (f (grid n j)) (f (grid n (j+1))) ≤ (rho:ℝ)^n :=
    fun n hn => hM n (le_trans hNM hn)
  have ht1 := limitAt_dist f hg t K N ht hcontrol
  have hs1 := limitAt_dist f hg s K N hsk hcontrol
  have hmid := neighbor_at_down f N K hsk ht (hcontrol N le_rfl) hst
  have hchain := dist_triangle (limitAt f s) (f (down N s)) (limitAt f t)
  have hchain' := dist_triangle (f (down N s)) (f (down N t)) (limitAt f t)
  rw [dist_comm (limitAt f s) (f (down N s))] at hchain
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
  {C : ℝ≥0}

def badEdge (X : ℝ≥0→Ω→ℝ) (n j : ℕ) : Set Ω :=
  {w | (rho:ℝ)^n < dist (X (grid n j) w) (X (grid n (j+1)) w)}

def badLevel (X : ℝ≥0→Ω→ℝ) (K n : ℕ) : Set Ω :=
  ⋃ j : Fin (K*2^n), badEdge X n j.val

private theorem powerTail (hX : ∀ t, Measurable (X t))
    (h : ProbabilityTheory.IsKolmogorovProcess X P 4 2 C) (s t : ℝ≥0)
    (r : ℝ≥0) (hr : r≠0) :
    P {w | (r:ℝ) ≤ dist (X s w) (X t w)} ≤
      ((C:ℝ≥0∞)*edist s t^2)/(r:ℝ≥0∞)^4 := by
  have hm : Measurable (fun w => edist (X s w) (X t w)^4) :=
    ((hX s).edist (hX t)).pow_const 4
  have hh' : (∫⁻ w, edist (X s w) (X t w)^((4:ℕ):ℝ) ∂P) ≤
      (C:ℝ≥0∞)*edist s t^((2:ℕ):ℝ) := h.kolmogorovCondition s t
  have hh : (∫⁻ w, edist (X s w) (X t w)^4 ∂P) ≤ (C:ℝ≥0∞)*edist s t^2 := by
    simpa only [ENNReal.rpow_natCast] using hh'
  have hp := meas_ge_le_lintegral_div (μ:=P) hm.aemeasurable
    (show (r:ℝ≥0∞)^4≠0 by exact pow_ne_zero _ (by exact_mod_cast hr))
    (show (r:ℝ≥0∞)^4≠⊤ by exact ENNReal.pow_ne_top ENNReal.coe_ne_top)
  refine (measure_mono ?_).trans (hp.trans (ENNReal.div_le_div_right hh _))
  intro w hw
  change (r:ℝ≥0∞)^4 ≤ edist (X s w) (X t w)^4
  apply pow_le_pow_left'
  change (r:ℝ≥0∞) ≤ edist (X s w) (X t w)
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hw

private theorem geometric_edge_bound (hX : ∀ t, Measurable (X t))
    (h : ProbabilityTheory.IsKolmogorovProcess X P 4 2 C) (n : ℕ) (s t : ℝ≥0)
    (hd : dist s t ≤ (1/2:ℝ)^n) :
    P {w | (rho:ℝ)^n < dist (X s w) (X t w)} ≤
        ((C*((1024/2401:ℝ≥0)^n)):ℝ≥0∞) := by
  refine (measure_mono (fun w hw => ?_)).trans
    ((powerTail hX h s t (rho^n) (by unfold rho; positivity)).trans ?_)
  · change (↑(rho^n):ℝ) ≤ _
    simpa using (show (rho:ℝ)^n < dist (X s w) (X t w) from hw).le
  · have hcast : ENNReal.ofReal ((1/2:ℝ)^n) = (((1/2:ℝ≥0)^n):ℝ≥0∞) := by
      rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2),← ENNReal.coe_pow,← ENNReal.ofReal_coe_nnreal]
      norm_num
    have he : edist s t ≤ ((((1/2:ℝ≥0)^n)):ℝ≥0∞) := by
      rw [edist_dist,← hcast]
      exact ENNReal.ofReal_le_ofReal hd
    have he' : (C:ℝ≥0∞)*edist s t^2 ≤ (C:ℝ≥0∞)*(((1/2:ℝ≥0)^n):ℝ≥0∞)^2 := by gcongr
    refine (ENNReal.div_le_div_right he' _).trans_eq ?_
    have hne : (rho^n)^4 ≠ 0 := by unfold rho; positivity
    calc
      _ = (((C*((1/2:ℝ≥0)^n)^2)/(rho^n)^4 : ℝ≥0):ℝ≥0∞) := by
        rw [ENNReal.coe_div hne]
        simp only [ENNReal.coe_mul,ENNReal.coe_pow]
      _ = _ := by
        apply ENNReal.coe_inj.mpr
        rw [pow_right_comm (1/2:ℝ≥0) n 2,pow_right_comm rho n 4,mul_div_assoc,← div_pow]
        norm_num [rho]

theorem badLevel_bound (hX : ∀ t, Measurable (X t))
    (h : ProbabilityTheory.IsKolmogorovProcess X P 4 2 C) (K n : ℕ) :
    P (badLevel X K n) ≤ (((K:ℝ≥0)*C*((2048/2401:ℝ≥0)^n)):ℝ≥0∞) := by
  have hEdge (j : Fin (K*2^n)) :
      P (badEdge X n j.val) ≤ ((C*((1024/2401:ℝ≥0)^n)):ℝ≥0∞) :=
    geometric_edge_bound hX h n _ _ (grid_dist n j.val).le
  refine (measure_iUnion_le _).trans ?_
  refine (ENNReal.tsum_le_tsum hEdge).trans_eq ?_
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← ENNReal.coe_natCast,← ENNReal.coe_mul]
  apply ENNReal.coe_inj.mpr
  push_cast
  calc
    _ = (K:ℝ≥0)*C*((2:ℝ≥0)^n*(1024/2401:ℝ≥0)^n) := by ring
    _ = _ := by rw [← mul_pow]; norm_num

theorem ae_good (hX : ∀ t, Measurable (X t))
    (h : ProbabilityTheory.IsKolmogorovProcess X P 4 2 C) :
    ∀ᵐ w ∂P, Good (fun t => X t w) := by
  apply ae_all_iff.mpr
  intro K
  have hgeom : Summable (fun n : ℕ => (2048/2401:ℝ≥0)^n) :=
    NNReal.summable_geometric (by norm_num)
  have ht : (∑' n, P (badLevel X K n)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.tsum_coe_ne_top_iff_summable.mpr (hgeom.mul_left ((K:ℝ≥0)*C)))
      (ENNReal.tsum_le_tsum (badLevel_bound hX h K))
  filter_upwards [ae_eventually_notMem ht] with w hw
  filter_upwards [hw] with n hn
  intro j hj
  apply le_of_not_gt
  intro hbad
  exact hn (Set.mem_iUnion.mpr ⟨⟨j,hj⟩,hbad⟩)

theorem fixed_time_tendsto (hX : ∀ t, Measurable (X t))
    (h : ProbabilityTheory.IsKolmogorovProcess X P 4 2 C) (t : ℝ≥0) :
    ∀ᵐ w ∂P, Tendsto (fun n => X (down n t) w) atTop (𝓝 (X t w)) := by
  let B (n : ℕ) := {w | (rho:ℝ)^n < dist (X (down n t) w) (X t w)}
  have hg : Summable (fun n : ℕ => (1024/2401:ℝ≥0)^n) :=
    NNReal.summable_geometric (by norm_num)
  have hB : (∑' n, P (B n)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.tsum_coe_ne_top_iff_summable.mpr (hg.mul_left C))
      (ENNReal.tsum_le_tsum (fun n => geometric_edge_bound hX h n _ _ (down_dist n t)))
  filter_upwards [ae_eventually_notMem hB] with w hw
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hpow : Tendsto (fun n : ℕ => (rho:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num [rho])
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (hw.mono fun n hn => le_of_not_gt (show ¬ (rho:ℝ)^n < dist (X (down n t) w) (X t w) from hn)) hpow

theorem measurableSet_good (hX : ∀ t, Measurable (X t)) :
    MeasurableSet {w | Good (fun t => X t w)} := by
  have hlevel (K n : ℕ) : MeasurableSet (badLevel X K n) := by
    apply MeasurableSet.iUnion
    intro j
    exact measurableSet_lt measurable_const ((hX _).dist (hX _))
  have heq : {w | Good (fun t => X t w)} =
      ⋂ K : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ _ : N≤n, (badLevel X K n)ᶜ := by
    ext w
    simp [Good,goodOn,eventually_atTop,badLevel,badEdge]
    constructor
    · intro ha K
      obtain ⟨N,hN⟩ := ha K
      exact ⟨N,fun n hn j => hN n hn j.val j.isLt⟩
    · intro ha K
      obtain ⟨N,hN⟩ := ha K
      exact ⟨N,fun n hn j hj => hN n hn ⟨j,hj⟩⟩
  rw [heq]
  exact MeasurableSet.iInter fun K => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => (hlevel K n).compl

open scoped Classical in
def modification (X : ℝ≥0→Ω→ℝ) (t : ℝ≥0) (w : Ω) : ℝ :=
  if Good (fun s => X s w) then limitAt (fun s => X s w) t else 0

omit [MeasurableSpace Ω] in
theorem modification_continuous (X : ℝ≥0→Ω→ℝ) (w : Ω) :
    Continuous (fun t => modification X t w) := by
  by_cases h : Good (fun s => X s w)
  · simpa [modification,h] using continuous_limitAt (fun s => X s w) h
  · simpa [modification,h] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0:ℝ)))

theorem modification_measurable (hX : ∀ t, Measurable (X t)) (t : ℝ≥0) :
    Measurable (modification X t) := by
  classical
  let B := {w | Good (fun s => X s w)}
  let Z (n : ℕ) (w : Ω) := if w∈B then X (down n t) w else 0
  apply measurable_of_tendsto_metrizable (f:=Z)
  · exact fun n => Measurable.piecewise (measurableSet_good hX) (hX _) measurable_const
  · apply tendsto_pi_nhds.mpr
    intro w
    by_cases h : Good (fun s => X s w)
    · simpa [Z,B,modification,h] using limitAt_tendsto (fun s => X s w) h t
    · simp [Z,B,modification,h]

theorem continuous_modification (hX : ∀ t, Measurable (X t))
    (h : ProbabilityTheory.IsKolmogorovProcess X P 4 2 C) :
    ∃ Y : ℝ≥0→Ω→ℝ, (∀ t, Measurable (Y t)) ∧
      (∀ w, Continuous (fun t => Y t w)) ∧ (∀ t, Y t =ᵐ[P] X t) := by
  refine ⟨modification X, modification_measurable hX, modification_continuous X, ?_⟩
  intro t
  filter_upwards [ae_good hX h, fixed_time_tendsto hX h t] with w hw ht
  simp only [modification,hw,ite_true]
  exact tendsto_nhds_unique (limitAt_tendsto (fun s => X s w) hw t) ht

end Rhone.MarkovChain.DyadicFourthMomentContinuity
