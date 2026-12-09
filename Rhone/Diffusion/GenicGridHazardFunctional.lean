/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.GenicRawLimit
public import Rhone.Diffusion.WrightFisher.Selection.GenicObservation
public import Rhone.Diffusion.InterpolatedRiemann

/-! # Multiplicative survival probabilities on the actual genic Wright–Fisher grid -/

@[expose] public section
namespace Rhone.Diffusion
open Filter Topology MeasureTheory MarkovChain Finset
open scoped NNReal ENNReal BoundedContinuousFunction

private theorem product_survival_exp_error (a : ℕ → ℝ) (ha : ∀ k, a k∈Set.Icc 0 1) (m : ℕ) :
    |(∏ k ∈ range m, (1-a k))-Real.exp (-(∑ k ∈ range m, a k))| ≤ ∑ k ∈ range m, (a k)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    let P := ∏ k ∈ range m, (1-a k)
    let E := Real.exp (-(∑ k ∈ range m, a k))
    have he : |E|≤1 := by
      rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
      exact neg_nonpos.mpr (sum_nonneg fun i _ => (ha i).1)
    have hq : |1-a m|≤1 := by rw [abs_of_nonneg (sub_nonneg.mpr (ha m).2)]; exact sub_le_self _ (ha m).1
    have hsmall : |1-a m-Real.exp (-(a m))| ≤ (a m)^2 := by
      have hh := Real.abs_exp_sub_one_sub_id_le (x:= -(a m)) (by simpa [abs_of_nonneg (ha m).1] using (ha m).2)
      rw [show 1-a m-Real.exp (-(a m))= -(Real.exp (-(a m))-1- -(a m)) by ring,abs_neg]
      simpa using hh
    rw [prod_range_succ,sum_range_succ,sum_range_succ,neg_add,Real.exp_add]
    change |P*(1-a m)-E*Real.exp (-(a m))|≤_
    calc
      _ = |(P-E)*(1-a m)+E*((1-a m)-Real.exp (-(a m)))| := by ring_nf
      _ ≤ |(P-E)*(1-a m)|+|E*((1-a m)-Real.exp (-(a m)))| := abs_add_le _ _
      _ ≤ _ := by
        simp only [abs_mul]
        exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hq).trans ih)
          ((mul_le_of_le_one_left (abs_nonneg _) he).trans hsmall)

private theorem exp_neg_contract {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    |Real.exp (-a)-Real.exp (-b)|≤|a-b| := by
  wlog h : a≤b generalizing a b with swap
  · simpa only [abs_sub_comm] using swap hb ha (le_of_not_ge h)
  have ht := Real.add_one_le_exp (-(b-a))
  have he : Real.exp (-b)=Real.exp (-a)*Real.exp (-(b-a)) := by rw [← Real.exp_add]; congr 1; ring
  have h1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  have h2 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr h))
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h))),abs_of_nonpos (sub_nonpos.mpr h),he]
  calc
    _ = Real.exp (-a)*(1-Real.exp (-(b-a))) := by ring
    _ ≤ 1-Real.exp (-(b-a)) := mul_le_of_le_one_left (sub_nonneg.mpr h2) h1
    _ ≤ _ := by linarith

noncomputable def gridSurvival (g : ℝ → ℝ) (N m : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∏ k ∈ range m, (1-g (a k)/N)

noncomputable def pathSurvival (g : ℝ → ℝ) (T : ℝ≥0) (w : C(ℝ≥0,ℝ)) : ℝ :=
  Real.exp (-(∫ u in (0:ℝ)..T, g (w u.toNNReal)))

theorem pathSurvival_continuous {g : ℝ → ℝ} (hg : Continuous g) (T : ℝ≥0) :
    Continuous (pathSurvival g T) := by
  have hj : Continuous fun p : C(ℝ≥0,ℝ) × ℝ => g (p.1 p.2.toNNReal) :=
    hg.comp (continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
  exact Real.continuous_exp.comp (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun w : C(ℝ≥0,ℝ) => fun u : ℝ => g (w u.toNNReal)) hj 0 (T:ℝ)).neg

theorem pathSurvival_mem {g : ℝ → ℝ} (hg : ∀ x, 0≤g x) (T : ℝ≥0) (w : C(ℝ≥0,ℝ)) :
    pathSurvival g T w∈Set.Icc 0 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (intervalIntegral.integral_nonneg_of_forall
    T.2 (fun u => hg (w u.toNNReal))))⟩

theorem gridSurvival_error {N : ℕ} (hN : 0<N) {g : ℝ → ℝ} (gc : Continuous g)
    {G L : ℝ} (hG : ∀ x, g x∈Set.Icc 0 G) (hL : 0≤L)
    (hlip : ∀ x y, |g x-g y|≤L*|x-y|) (hmesh : G≤N)
    (a : ℕ → ℝ) (ha : ∀ k, a k∈Set.Icc 0 1) (T : ℝ≥0) {η : ℝ} (hη : 0≤η)
    (hstep : ∀ k<⌊(N:ℝ)*T⌋₊, |a (k+1)-a k|≤η) :
    |gridSurvival g N ⌊(N:ℝ)*T⌋₊ a-pathSurvival g T (rescaledPath N a)| ≤
      (T:ℝ)*G^2/N + (T:ℝ)*L*η + G/N := by
  let m := ⌊(N:ℝ)*T⌋₊
  let τ := (m:ℝ)/N
  let h (u : ℝ) := g (interpolate a ((N:ℝ)*u))
  let S := (∑ k ∈ range m, g (a k))/N
  let I := ∫ u in (0:ℝ)..(T:ℝ), h u
  have hn : (0:ℝ)<N := Nat.cast_pos.mpr hN
  have hT : 0≤(N:ℝ)*T := mul_nonneg hn.le T.2
  have hm : (m:ℝ)≤N*T := Nat.floor_le hT
  have hτ : τ≤T := (div_le_iff₀ hn).mpr (by simpa [mul_comm] using hm)
  have hgap : (T:ℝ)-τ≤1/N := by
    have hu := Nat.lt_floor_add_one ((N:ℝ)*T)
    dsimp [τ,m]
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hn]
    linarith
  have hproduct := product_survival_exp_error (fun k => g (a k)/N)
    (fun k => ⟨div_nonneg (hG _).1 hn.le,(div_le_one hn).mpr ((hG _).2.trans hmesh)⟩) m
  rw [← sum_div] at hproduct
  have he : |gridSurvival g N m a-Real.exp (-S)| ≤ (T:ℝ)*G^2/N := by
    apply hproduct.trans
    calc
      _ ≤ ∑ _k ∈ range m, (G/(N:ℝ))^2 := sum_le_sum (fun k _ =>
        pow_le_pow_left₀ (div_nonneg (hG _).1 hn.le) (div_le_div_of_nonneg_right (hG _).2 hn.le) 2)
      _ = (m:ℝ)*(G/(N:ℝ))^2 := by simp
      _ ≤ (N*T)*(G/(N:ℝ))^2 := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
      _ = (T:ℝ)*G^2/N := by field_simp
  have hInt : pathSurvival g T (rescaledPath N a)=Real.exp (-I) := by
    unfold pathSurvival
    congr 2
    apply intervalIntegral.integral_congr
    intro u hu
    have hu0 : (0:ℝ)≤u := (le_min le_rfl T.2).trans hu.1
    simp [h,rescaledPath_apply,Real.coe_toNNReal _ hu0]
  have hblock := abs_integral_block_sub_le ha hn 0 m (η:=η) (ε:=L*η)
    (by simpa using hstep) gc (fun x _ y _ hxy => (hlip x y).trans (mul_le_mul_of_nonneg_left hxy hL))
  have hpre : |(∫ u in (0:ℝ)..τ, h u)-S|≤(m:ℝ)*(L*η)/N := by simpa [h,S,τ] using hblock
  have htail : |∫ u in τ..(T:ℝ), h u|≤G/N := by
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a:=τ) (b:=(T:ℝ))
      (C:=G) (f:=h) (fun u _ => by rw [Real.norm_eq_abs,abs_of_nonneg (hG _).1]; exact (hG _).2)
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hτ)] at hbound
    exact hbound.trans (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hgap ((hG 0).1.trans (hG 0).2))
  have hc : Continuous h := continuous_comp_interpolate gc a N
  have hR : |S-I|≤(T:ℝ)*L*η+G/N := by
    rw [abs_sub_comm]
    have hi : I-S=((∫ u in (0:ℝ)..τ, h u)-S)+(∫ u in τ..(T:ℝ),h u) := by
      rw [show I=(∫ u in (0:ℝ)..τ, h u)+(∫ u in τ..(T:ℝ),h u) from
        (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm]
      ring
    rw [hi]
    apply (abs_add_le _ _).trans
    apply add_le_add _ htail
    apply hpre.trans
    calc
      _ = τ*(L*η) := by dsimp [τ]; ring
      _ ≤ (T:ℝ)*(L*η) := mul_le_mul_of_nonneg_right hτ (mul_nonneg hL hη)
      _ = _ := by ring
  rw [hInt]
  apply (abs_sub_le _ (Real.exp (-S)) _).trans
  exact (add_le_add he ((exp_neg_contract (div_nonneg (sum_nonneg (fun k _ => (hG _).1)) hn.le)
    (intervalIntegral.integral_nonneg_of_forall T.2 (fun u => (hG _).1))).trans hR)).trans_eq (by ring)

private theorem gridSurvival_mem {N m : ℕ} (hN : 0<N) (g : ℝ → ℝ) (hG : ∀ x, g x∈Set.Icc 0 (N:ℝ))
    (a : ℕ → ℝ) : gridSurvival g N m a∈Set.Icc 0 1 := by
  induction m with
  | zero => simp [gridSurvival]
  | succ m ih =>
    rw [gridSurvival,prod_range_succ]
    have hp : g (a m)/N∈Set.Icc 0 1 := ⟨div_nonneg (hG _).1 (Nat.cast_nonneg _),
      (div_le_one (Nat.cast_pos.mpr hN)).2 (hG _).2⟩
    exact ⟨mul_nonneg ih.1 (sub_nonneg.mpr hp.2),(mul_le_of_le_one_right ih.1 (sub_le_self _ hp.1)).trans ih.2⟩

theorem wfGenic_gridSurvival_L1 (σ : ℝ) (i : ∀ N : ℕ, Fin (N+1)) (T : ℝ≥0)
    (g : ℝ → ℝ) (gc : Continuous g) {G L : ℝ} (hG : ∀ x, g x∈Set.Icc 0 G)
    (hL : 0≤L) (hlip : ∀ x y, |g x-g y|≤L*|x-y|) :
    Tendsto (fun N => ∫ ω, |gridSurvival g N ⌊(N:ℝ)*T⌋₊ (fun k => wfGridShare (ω k)) -
      pathSurvival g T (rescaledPath N (fun k => wfGridShare (ω k)))| ∂(wfSelectedChain N (σ/N)).pathLaw (i N))
      atTop (𝓝 0) := by
  apply tendsto_zero_of_forall_eventually_abs_le ((T:ℝ)*L+2)
  intro δ hδ
  have hgrid := (tendsto_const_div_atTop_nhds_zero_nat ((T:ℝ)*G^2+G)).eventually_le_const hδ
  filter_upwards [eventually_ge_atTop 1,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop G,hgrid,
    wfGenic_eventually_small_maxJump σ i T.2 hδ hδ] with N hN hmesh hgrid hbad
  let μ := (wfSelectedChain N (σ/N)).pathLaw (i N)
  let m := ⌊(N:ℝ)*(T:ℝ)⌋₊
  let B : Set (ℕ → Fin (N+1)) := {ω | ∃ k≤m, δ≤|wfGridShare (ω (k+1))-wfGridShare (ω k)|}
  let F (ω : ℕ → Fin (N+1)) := |gridSurvival g N m (fun k => wfGridShare (ω k))-
    pathSurvival g T (rescaledPath N (fun k => wfGridShare (ω k)))|
  have hB : MeasurableSet B := by
    have he : B=⋃ k : Fin (m+1), {ω | δ≤|wfGridShare (ω (k.val+1))-wfGridShare (ω k)|} := by
      ext ω
      simp only [B,Set.mem_ofPred_eq,Set.mem_iUnion]
      exact ⟨fun ⟨k,hk,h⟩ => ⟨⟨k,by omega⟩,h⟩,fun ⟨k,h⟩ => ⟨k,by omega,h⟩⟩
    rw [he]
    apply MeasurableSet.iUnion
    intro k
    have hme (t : ℕ) : Measurable fun ω : ℕ → Fin (N+1) => wfGridShare (ω t) :=
      (Measurable.of_discrete (f:=wfGridShare)).comp (measurable_pi_apply t)
    exact measurableSet_le measurable_const (continuous_abs.measurable.comp ((hme _).sub (hme _)))
  have hBm : μ.real B≤δ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad).trans_eq (ENNReal.toReal_ofReal hδ.le)
  have hFme : Measurable F := by
    have he (k : ℕ) : Measurable fun ω : ℕ → Fin (N+1) => g (wfGridShare (ω k)) :=
      (Measurable.of_discrete (f:=fun j => g (wfGridShare j))).comp (measurable_pi_apply _)
    have hp := (pathSurvival_continuous gc T).measurable.comp (measurable_rescaledPath (S:=Fin (N+1)) wfGridShare (N:ℝ))
    unfold F gridSurvival
    fun_prop
  have hFle (ω) : F ω≤1 := by
    have hf := gridSurvival_mem (m:=m) hN g (fun z => ⟨(hG z).1,(hG z).2.trans hmesh⟩) (fun k => wfGridShare (ω k))
    have hh := pathSurvival_mem (fun z => (hG z).1) T (rescaledPath N (fun k => wfGridShare (ω k)))
    exact abs_le.mpr ⟨by linarith [hf.1,hh.2],by linarith [hf.2,hh.1]⟩
  have hfi : Integrable F μ := Integrable.of_bound hFme.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤F ω from abs_nonneg _)]; exact hFle ω)
  let c := (T:ℝ)*G^2/N+(T:ℝ)*L*δ+G/N
  have hc : 0≤c := by
    have hgn := (hG 0).1.trans (hG 0).2
    dsimp [c]
    positivity
  have hpoint (ω) : F ω ≤ c+B.indicator (fun _ => (1:ℝ)) ω := by
    by_cases hb : ω∈B
    · rw [Set.indicator_of_mem hb]; exact (hFle ω).trans (le_add_of_nonneg_left hc)
    · rw [Set.indicator_of_notMem hb,add_zero]
      apply gridSurvival_error hN gc hG hL hlip hmesh _ (fun k => wfGridShare_mem hN _) T hδ.le
      exact fun k hk => le_of_lt (lt_of_not_ge (fun hz => hb ⟨k,hk.le,hz⟩))
  change |∫ ω, F ω ∂μ|≤_
  rw [abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
  have hI := integral_mono hfi ((integrable_const c).add ((integrable_const (1:ℝ)).indicator hB)) hpoint
  change (∫ ω, F ω ∂μ) ≤ ∫ ω, c+B.indicator (fun _ => (1:ℝ)) ω ∂μ at hI
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hB),integral_const,
    probReal_univ,one_smul,integral_indicator_const _ hB,smul_eq_mul,mul_one] at hI
  dsimp only [c] at hI
  rw [add_div] at hgrid
  change (∫ ω, F ω ∂μ) ≤ _
  linarith only [hI,hgrid,hBm]

theorem wfGenic_weighted_gridSurvival (σ : ℝ) (i : ∀ N : ℕ, Fin (N+1)) {x : ℝ}
    (hi : Tendsto (fun N => wfGridShare (i N)) atTop (𝓝 x))
    {P : ProbabilityMeasure C(ℝ≥0,ℝ)} (hP : IsWrightFisherSelectionMutationDiffusionLaw σ 0 0 x P)
    (T : ℝ≥0) (g : ℝ → ℝ) (gc : Continuous g) {G L : ℝ} (hG : ∀ x, g x∈Set.Icc 0 G)
    (hL : 0≤L) (hlip : ∀ x y, |g x-g y|≤L*|x-y|) (F : C(ℝ≥0,ℝ) →ᵇ ℝ) :
    Tendsto (fun N => ∫ ω, F (rescaledPath N fun k => wfGridShare (ω k)) *
      gridSurvival g N ⌊(N:ℝ)*T⌋₊ (fun k => wfGridShare (ω k)) ∂(wfSelectedChain N (σ/N)).pathLaw (i N))
      atTop (𝓝 (∫ w, F w*pathSurvival g T w ∂(P : Measure _))) := by
  let K : C(ℝ≥0,ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (pathSurvival g T)
    (pathSurvival_continuous gc T) 1 (fun w => by
      have hh := pathSurvival_mem (fun z => (hG z).1) T w
      simpa only [Real.norm_eq_abs,abs_of_nonneg hh.1] using hh.2)
  let C (N : ℕ) := wfSelectedChain N (σ/N)
  let μ (N : ℕ) := (C N).pathLaw (i N)
  let U (N : ℕ) (ω : ℕ → Fin (N+1)) := rescaledPath N (fun k => wfGridShare (ω k))
  let R (N : ℕ) (ω : ℕ → Fin (N+1)) := gridSurvival g N ⌊(N:ℝ)*T⌋₊ (fun k => wfGridShare (ω k))
  have hconv := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (wfGenic_interpolatedPathLaw_tendsto σ i hi hP) (F*K)
  have hconv' : Tendsto (fun N => ∫ ω, F (U N ω)*K (U N ω) ∂μ N) atTop
      (𝓝 (∫ w, F w*pathSurvival g T w ∂(P:Measure _))) := by
    refine hconv.congr (fun N => ?_)
    exact integral_chainPathLaw (C N) wfGridShare N (i N) (F*K).continuous
  have hL1 := wfGenic_gridSurvival_L1 σ i T g gc hG hL hlip
  have hdist : Tendsto (fun N => (∫ ω, F (U N ω)*R N ω ∂μ N) -
      (∫ ω, F (U N ω)*K (U N ω) ∂μ N)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa only [mul_zero] using hL1.const_mul ‖F‖)
    filter_upwards [eventually_ge_atTop 1,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop G] with N hN hmesh
    have hmU : Measurable (U N) := measurable_rescaledPath wfGridShare _
    have hmR : Measurable (R N) := by
      have he (k : ℕ) : Measurable fun ω : ℕ → Fin (N+1) => g (wfGridShare (ω k)) :=
        (Measurable.of_discrete (f:=fun j => g (wfGridShare j))).comp (measurable_pi_apply _)
      unfold R gridSurvival
      fun_prop
    have hR (ω) : R N ω∈Set.Icc 0 1 := gridSurvival_mem hN g (fun z => ⟨(hG z).1,(hG z).2.trans hmesh⟩) _
    have hK (ω) : K (U N ω)∈Set.Icc 0 1 := pathSurvival_mem (fun z => (hG z).1) T _
    have hiR : Integrable (fun ω => F (U N ω)*R N ω) (μ N) := Integrable.of_bound
      ((F.continuous.measurable.comp hmU).mul hmR).aestronglyMeasurable ‖F‖ (ae_of_all _ fun ω => by
        rw [norm_mul,Real.norm_eq_abs (R N ω),abs_of_nonneg (hR ω).1]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hR ω).2).trans (F.norm_coe_le_norm _))
    have hiK : Integrable (fun ω => F (U N ω)*K (U N ω)) (μ N) := Integrable.of_bound
      (((F*K).continuous.measurable.comp hmU).aestronglyMeasurable) ‖F*K‖ (ae_of_all _ fun _ => (F*K).norm_coe_le_norm _)
    have hid : Integrable (fun ω => |R N ω-K (U N ω)|) (μ N) := Integrable.of_bound
      (continuous_abs.measurable.comp (hmR.sub (K.continuous.measurable.comp hmU))).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs,abs_abs]
        exact abs_le.mpr ⟨by linarith [(hR ω).1,(hK ω).2],by linarith [(hR ω).2,(hK ω).1]⟩)
    change ‖_ - _‖ ≤ ‖F‖*(∫ ω, |R N ω-K (U N ω)| ∂μ N)
    rw [← integral_sub hiR hiK,← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono (hiR.sub hiK).norm (hid.const_mul _) (fun ω => ?_))
    change ‖F (U N ω)*R N ω-F (U N ω)*K (U N ω)‖ ≤ _
    rw [← mul_sub,norm_mul,Real.norm_eq_abs (R N ω-_)]
    exact mul_le_mul_of_nonneg_right (F.norm_coe_le_norm _) (abs_nonneg _)
  simpa only [sub_add_cancel,zero_add] using hdist.add hconv'

end Rhone.Diffusion
