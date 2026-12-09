module
public import Rhone.MarkovChain.AgeStructure.DiploidAgePhases
public import Rhone.MarkovChain.PerronFrobenius.PrimitiveMatrixEigenlaw
public import Rhone.MarkovChain.StationaryLaw
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # First-order inbreeding effective size for a finite diploid life table -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.DiploidAgePhases
open Finset Filter Matrix
open scoped Topology

def productAge {L : ℕ} (u : Age L → ℝ) (x : Phase L) : ℝ := u x.1*u x.2

theorem productAge_sum {L : ℕ} (u : Age L → ℝ) (hu : ∑ i, u i = 1) :
    ∑ x, productAge u x = 1 := by
  simp [productAge,Fintype.sum_prod_type,← mul_sum, hu]

theorem productAge_stationary {L : ℕ} (p u : Age L → ℝ) (hu : AgeStationary p u)
    (y : Phase L) :
    ∑ x, productAge u x * liveStep p x y = productAge u y := by
  rw [Fintype.sum_prod_type]
  simp only [productAge, liveStep]
  calc
    _ = (∑ i, u i * ageRow p i y.1) * (∑ i, u i * ageRow p i y.2) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [hu y.1, hu y.2]

theorem generationLength_pos {L : ℕ} (p : Age L → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) : 0 < generationLength p := by
  unfold generationLength
  simp only [mul_add, mul_one, sum_add_distrib, hs]
  have hn : 0 ≤ ∑ i, p i * (i.val : ℝ) :=
    sum_nonneg fun i _ => mul_nonneg (hp i) (Nat.cast_nonneg _)
  linarith

def tailMass {L : ℕ} (p : Age L → ℝ) (j : Age L) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Age L => j.val ≤ i.val), p i

theorem tailMass_succ {L : ℕ} (p : Age L → ℝ) (j : Fin L) :
    tailMass p j.castSucc = p j.castSucc + tailMass p j.succ := by
  have hset : (Finset.univ.filter (fun i : Age L => j.castSucc.val ≤ i.val)) =
      insert j.castSucc (Finset.univ.filter (fun i : Age L => j.succ.val ≤ i.val)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.val_castSucc, Fin.val_succ]
    rw [Fin.ext_iff, Fin.val_castSucc]
    omega
  unfold tailMass
  rw [hset, sum_insert (by simp)]

theorem tailMass_last {L : ℕ} (p : Age L → ℝ) :
    tailMass p (Fin.last L) = p (Fin.last L) := by
  have hset : (Finset.univ.filter (fun i : Age L => (Fin.last L).val ≤ i.val)) =
      {Fin.last L} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.val_last, Fin.ext_iff]
    have h := i.isLt
    omega
  unfold tailMass
  rw [hset, sum_singleton]

theorem age_stationary_split {L : ℕ} (p u : Age L → ℝ) (hu : AgeStationary p u)
    (j : Age L) : u j = u 0 * p j + survivorMass p u j := by
  calc
    _ = ∑ i, u i * ageRow p i j := (hu j).symm
    _ = ∑ i, ((if i = 0 then u 0 * p j else 0) +
        (if i = 0 then 0 else u i * ageRow p i j)) := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i = 0 <;> simp [ageRow, hi]
    _ = _ := by simp [sum_add_distrib,survivorMass]

theorem age_stationary_tail {L : ℕ} (p u : Age L → ℝ) (hu : AgeStationary p u)
    (j : Age L) : u j = u 0 * tailMass p j := by
  induction j using Fin.reverseInduction with
  | last => rw [age_stationary_split p u hu, survivorMass_last, add_zero, tailMass_last]
  | cast j ih =>
      rw [age_stationary_split p u hu j.castSucc, survivorMass_castSucc, ih, tailMass_succ, mul_add]

theorem age_stationary_tail_normalized {L : ℕ} (p u : Age L → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ j, p j = 1) (hu1 : ∑ j,u j=1)
    (hu : AgeStationary p u) (j : Age L) :
    u j = tailMass p j / generationLength p := by
  have hT := generationLength_pos p hp hs
  have h0 : u 0 = 1 / generationLength p :=
    (eq_div_iff hT.ne').mpr (newborn_stationary_weight p u hs hu1 hu)
  rw [age_stationary_tail p u hu, h0]
  ring

theorem coefficient_telescope {L : ℕ} (p u κ : Age L → ℝ) :
    (∑ j, κ j*((u j)^2-(survivorMass p u j)^2)) =
      κ 0 * (u 0)^2 + ∑ j : Fin L, (κ j.succ-κ j.castSucc)*(u j.succ)^2 := by
  simp only [mul_sub, sum_sub_distrib]
  rw [Fin.sum_univ_castSucc (f := fun j => κ j*(survivorMass p u j)^2)]
  simp only [survivorMass_castSucc, survivorMass_last, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
  rw [Fin.sum_univ_succ (f := fun j => κ j*(u j)^2)]
  simp [sub_mul, sum_sub_distrib, add_sub_assoc]

theorem felsenstein_coefficient {L : ℕ} (p u κ : Age L → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hu1 : ∑ i,u i=1)
    (hu : AgeStationary p u) :
    generationLength p * (∑ j, κ j*((u j)^2-(survivorMass p u j)^2)) =
      (κ 0+∑ j : Fin L, (κ j.succ-κ j.castSucc)*(tailMass p j.succ)^2)/generationLength p := by
  rw [coefficient_telescope]
  simp_rw [age_stationary_tail_normalized p u hp hs hu1 hu, div_pow]
  have h0 : tailMass p 0 = 1 := by simp [tailMass,hs]
  rw [h0, one_pow]
  simp_rw [← mul_div_assoc, ← sum_div, ← add_div]
  have hT := generationLength_pos p hp hs
  field_simp

theorem phase_perron_of_primitive_eigenlaw {L : ℕ} (p q : Age L → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hq : ∀ i, q i < 1)
    (m : ℕ) (hpower : ∀ i j : Phase L,
      let K : Matrix (Phase L) (Phase L) ℝ := fun x y => killedStep p q x y
      0 < (K^m) i j) (r : ℝ) (v : Phase L → ℝ)
    (hv : IsPositiveMatrixEigenlaw (killedStep p q) r v) :
    EffectiveSpectrum.IsPerronRoot (killedStep p q) r := by
  let K : Matrix (Phase L) (Phase L) ℝ := killedStep p q
  have hn : ∀ i j, 0 ≤ K i j := fun i j => killed_row_nonneg p hp hs q
    (fun i => (hq i).le) i j
  have hsum : 0 < ∑ i, p i := by rw [hs]; norm_num
  obtain ⟨j,_,hj⟩ := (sum_pos_iff_of_nonneg (fun i _ => hp i)).mp hsum
  have he : 0 < K (0,0) (j,j) := by
    apply killed_pos_of_live_pos p q hq
    simpa [liveStep,ageRow] using mul_pos hj hj
  obtain ⟨s,w,hw⟩ := exists_eigenlaw_of_positive_power Kᵀ
    (fun i j => hn j i) ⟨(j,j),(0,0),he⟩ m (fun i j => by
      rw [← transpose_pow]
      exact hpower j i)
  have hleft : v ᵥ* K = r • v := funext hv.2.2.2
  have hright : K *ᵥ w = s • w := by
    rw [← vecMul_transpose]
    exact funext hw.2.2.2
  have hdp : 0 < v ⬝ᵥ w :=
    sum_pos (fun i _ => mul_pos (hv.2.1 i) (hw.2.1 i)) univ_nonempty
  have hmul : r * (v ⬝ᵥ w) = s * (v ⬝ᵥ w) := by
    calc
      _ = (r • v) ⬝ᵥ w := by rw [smul_dotProduct, smul_eq_mul]
      _ = v ⬝ᵥ (s • w) := by rw [← hleft, ← hright, dotProduct_mulVec]
      _ = _ := by rw [dotProduct_smul, smul_eq_mul]
  have hrs := mul_right_cancel₀ hdp.ne' hmul
  exact EffectiveSpectrum.isPerronRoot_of_pos_eigenvector K hn w hw.2.1 r (hrs ▸ hright)

theorem phase_perron_of_eigenlaw {L : ℕ} (p q : Age L → ℝ) (hp : ∀ i, 0 < p i)
    (hs : ∑ i, p i = 1) (hq : ∀ i, q i < 1) (r : ℝ) (v : Phase L → ℝ)
    (hv : IsPositiveMatrixEigenlaw (killedStep p q) r v) :
    EffectiveSpectrum.IsPerronRoot (killedStep p q) r :=
  phase_perron_of_primitive_eigenlaw p q (fun i => (hp i).le) hs hq (L+1)
    (phase_positive_power p q hp hs hq) r v hv

theorem annual_phase_rate_of_primitive {L : ℕ} (p κ : Age L → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hκ : ∀ i, 0 < κ i)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (heps : ∀ n, 0 < ε n)
    (hscale : ∀ n j, ε n * κ j < 1)
    (m : ℕ) (hpower : ∀ q : Age L → ℝ, (∀ j, q j < 1) → ∀ i j : Phase L,
      let K : Matrix (Phase L) (Phase L) ℝ := fun x y => killedStep p q x y
      0 < (K^m) i j) :
    ∃ u : Age L → ℝ, ∃ r : ℕ → ℝ, (∀ i, 0 ≤ u i) ∧ (∑ i, u i = 1) ∧
      AgeStationary p u ∧ (∀ n, r n ∈ Set.Ioo 0 1 ∧
        EffectiveSpectrum.IsPerronRoot (killedStep p (fun j => ε n*κ j)) (r n)) ∧
      Tendsto r atTop (𝓝 1) ∧
      0 < (∑ j, κ j*((u j)^2-(survivorMass p u j)^2)) ∧
      Tendsto (fun n => (1-r n)/ε n) atTop
        (𝓝 (∑ j, κ j*((u j)^2-(survivorMass p u j)^2))) := by
  obtain ⟨u, hu0, hu1, huM⟩ := (ageChain p hp hs).exists_stationary_probability
  have huS : AgeStationary p u := fun j => congrFun huM j
  let K (n : ℕ) : Matrix (Phase L) (Phase L) ℝ := killedStep p (fun j => ε n*κ j)
  let K₀ : Matrix (Phase L) (Phase L) ℝ := killedStep p (fun _ => 0)
  have hnon (n : ℕ) (x y : Phase L) : 0 ≤ K n x y :=
    killed_row_nonneg p hp hs _ (fun i => (hscale n i).le) x y
  have hsum : 0 < ∑ i, p i := by rw [hs]; norm_num
  obtain ⟨j,_,hj⟩ := (sum_pos_iff_of_nonneg (fun i _ => hp i)).mp hsum
  have hentry (n : ℕ) : 0 < K n (0,0) (j,j) := by
    apply killed_pos_of_live_pos p _ (hscale n)
    simpa [liveStep,ageRow] using mul_pos hj hj
  have hpow (n : ℕ) (x y : Phase L) : 0 < (K n ^ m) x y :=
    hpower _ (hscale n) x y
  choose r v hv using fun n => exists_eigenlaw_of_positive_power (K n) (hnon n)
    ⟨(0,0),(j,j),hentry n⟩ m (hpow n)
  let d := deathProb p κ
  have hd0 (x : Phase L) : 0 ≤ d x :=
    sum_nonneg fun y _ => mul_nonneg (hκ y.1).le (eligible_nonneg p hp hs x y)
  have hdpos : 0 < d (0,0) := by
    apply sum_pos' (fun y _ => mul_nonneg (hκ y.1).le (eligible_nonneg p hp hs _ y))
    refine ⟨(j,j), mem_univ _, mul_pos (hκ j) ?_⟩
    simpa [eligibleStep,collisionEligible,liveStep,ageRow] using mul_pos hj hj
  have hid (n : ℕ) : 1-r n=ε n*∑ x, v n x*d x :=
    eigenlaw_kill_rate p κ _ _ _ hs (hv n).2.2.1 (hv n).2.2.2
  have hsum0 (n : ℕ) : 0 ≤ ∑ x, v n x*d x :=
    sum_nonneg fun x _ => mul_nonneg ((hv n).2.1 x).le (hd0 x)
  have hsumpos (n : ℕ) : 0 < ∑ x, v n x*d x :=
    sum_pos' (fun x _ => mul_nonneg ((hv n).2.1 x).le (hd0 x))
      ⟨(0,0),mem_univ _,mul_pos ((hv n).2.1 _) hdpos⟩
  have hupper (n : ℕ) : r n < 1 :=
    sub_pos.mp (hid n ▸ mul_pos (heps n) (hsumpos n))
  have hbound (n : ℕ) : ∑ x, v n x*d x ≤ ∑ x,d x := by
    apply sum_le_sum
    intro x _
    have hvx : v n x ≤ 1 := by
      rw [← (hv n).2.2.1]
      exact single_le_sum (fun j _ => ((hv n).2.1 j).le) (mem_univ x)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hvx (hd0 x)
  have hr : Tendsto r atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun n => 1-ε n*(∑ x,d x)) atTop (𝓝 1) from by
        simpa using (hε.mul_const (∑ x,d x)).const_sub 1)
      tendsto_const_nhds _ (fun n => (hupper n).le)
    intro n
    have h := mul_le_mul_of_nonneg_left (hbound n) (heps n).le
    linarith [hid n]
  have hkconv (i j : Phase L) : Tendsto (fun n => K n i j) atTop (𝓝 (K₀ i j)) := by
    simpa [K,K₀,killedStep,mul_assoc] using
      (hε.mul_const (κ j.1*eligibleStep p i j)).const_sub (liveStep p i j)
  have hk₀ : productAge u ᵥ* K₀ = productAge u := by
    funext y
    simpa [vecMul,dotProduct,K₀,killedStep] using productAge_stationary p u huS y
  have huniq (w : Phase L → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i,w i=1)
      (hwK : w ᵥ* K₀ = w) : w = productAge u :=
    stationary_unique_of_positive_power K₀ m
      (hpower _ (fun _ => zero_lt_one))
      w _ hw0 (fun x => mul_nonneg (hu0 x.1) (hu0 x.2)) hw1 (productAge_sum u hu1) hwK hk₀
  have hvconv := tendsto_eigenlaw_of_unique_stationary K K₀ r v (productAge u) hkconv hr hv huniq
  refine ⟨u,r,hu0,hu1,huS,fun n => ⟨⟨(hv n).1,hupper n⟩,
    phase_perron_of_primitive_eigenlaw p _ hp hs (hscale n) m (hpow n) _ _ (hv n)⟩,hr,?_,?_⟩
  · rw [← stationary_weighted_killing p u κ huS]
    have hT := generationLength_pos p hp hs
    have huP : 0 < u 0 := by
      have hN := newborn_stationary_weight p u hs hu1 huS
      exact pos_of_mul_pos_left (by rw [hN]; norm_num) hT.le
    exact sum_pos' (fun x _ => mul_nonneg (mul_nonneg (hu0 x.1) (hu0 x.2)) (hd0 x))
      ⟨(0,0),mem_univ _,mul_pos (mul_pos huP huP) hdpos⟩
  rw [← stationary_weighted_killing p u κ huS]
  have ht := tendsto_finsetSum univ (fun x _ => (tendsto_pi_nhds.mp hvconv x).mul_const (d x))
  apply ht.congr'
  apply Eventually.of_forall
  intro n
  change (∑ x, v n x*d x) = (1-r n)/ε n
  rw [hid n]
  rw [mul_comm, mul_div_cancel_right₀ _ (heps n).ne']

theorem annual_phase_rate {L : ℕ} (p κ : Age L → ℝ)
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hκ : ∀ i, 0 < κ i)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (heps : ∀ n, 0 < ε n)
    (hscale : ∀ n j, ε n * κ j < 1) :
    ∃ u : Age L → ℝ, ∃ r : ℕ → ℝ, (∀ i, 0 ≤ u i) ∧ (∑ i, u i = 1) ∧
      AgeStationary p u ∧ (∀ n, r n ∈ Set.Ioo 0 1 ∧
        EffectiveSpectrum.IsPerronRoot (killedStep p (fun j => ε n*κ j)) (r n)) ∧
      Tendsto r atTop (𝓝 1) ∧
      0 < (∑ j, κ j*((u j)^2-(survivorMass p u j)^2)) ∧
      Tendsto (fun n => (1-r n)/ε n) atTop
        (𝓝 (∑ j, κ j*((u j)^2-(survivorMass p u j)^2))) :=
  annual_phase_rate_of_primitive p κ (fun i => (hp i).le) hs hκ ε hε heps hscale (L+1)
    (fun q hq => phase_positive_power p q hp hs hq)

theorem generation_effective_limit_of_primitive {L : ℕ} (p κ : Age L → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hκ : ∀ i, 0 < κ i)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (heps : ∀ n, 0 < ε n)
    (hscale : ∀ n j, ε n * κ j < 1)
    (m : ℕ) (hpower : ∀ q : Age L → ℝ, (∀ j, q j < 1) → ∀ i j : Phase L,
      let K : Matrix (Phase L) (Phase L) ℝ := fun x y => killedStep p q x y
      0 < (K^m) i j) :
    ∃ u : Age L → ℝ, ∃ r : ℕ → ℝ, (∀ i, 0 ≤ u i) ∧ (∑ i, u i = 1) ∧ AgeStationary p u ∧
      (∀ n, r n ∈ Set.Ioo 0 1 ∧ EffectiveSpectrum.IsPerronRoot
        (killedStep p (fun j => ε n*κ j)) (r n)) ∧
      Tendsto (fun n => 2*ε n*EffectiveSize.eigenvalueEffective ((r n)^(generationLength p)))
        atTop (𝓝 ((generationLength p * ∑ j, κ j*((u j)^2-(survivorMass p u j)^2))⁻¹)) := by
  obtain ⟨u,r,hu0,hu1,huS,hP,hr,hD,hRate⟩ := annual_phase_rate_of_primitive p κ hp hs hκ ε hε heps hscale m hpower
  refine ⟨u,r,hu0,hu1,huS,hP,?_⟩
  let T := generationLength p
  let D := ∑ j, κ j*((u j)^2-(survivorMass p u j)^2)
  have hT := generationLength_pos p hp hs
  have hd : HasDerivAt (fun x : ℝ => x ^ T) T 1 := by
    simpa using Real.hasDerivAt_rpow_const (x := 1) (p := T) (Or.inl one_ne_zero)
  have hr' : Tendsto r atTop (𝓝[≠] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr,Eventually.of_forall fun n => (hP n).1.2.ne⟩
  have hSlope := (hasDerivAt_iff_tendsto_slope.mp hd).comp hr'
  have hRate' : Tendsto (fun n => (1-(r n)^T)/ε n) atTop (𝓝 (T*D)) := by
    apply (hSlope.mul hRate).congr'
    apply Eventually.of_forall
    intro n
    change slope (fun x : ℝ => x^T) 1 (r n) * ((1-r n)/ε n) = _
    rw [slope_fun_def_field, Real.one_rpow]
    have hne : r n-1 ≠ 0 := sub_ne_zero.mpr (hP n).1.2.ne
    field_simp
    ring
  have hi := hRate'.inv₀ (mul_pos hT hD).ne'
  apply hi.congr'
  apply Eventually.of_forall
  intro n
  unfold EffectiveSize.eigenvalueEffective EffectiveSize.coalescenceEffective
  dsimp only
  rw [inv_div]
  by_cases he : 1 - (r n)^generationLength p = 0
  · simp [he,T]
  · change ε n / (1-(r n)^generationLength p) = _
    field_simp

theorem generation_effective_limit {L : ℕ} (p κ : Age L → ℝ)
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hκ : ∀ i, 0 < κ i)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (heps : ∀ n, 0 < ε n)
    (hscale : ∀ n j, ε n * κ j < 1) :
    ∃ u : Age L → ℝ, ∃ r : ℕ → ℝ, (∀ i, 0 ≤ u i) ∧ (∑ i, u i = 1) ∧ AgeStationary p u ∧
      (∀ n, r n ∈ Set.Ioo 0 1 ∧ EffectiveSpectrum.IsPerronRoot
        (killedStep p (fun j => ε n*κ j)) (r n)) ∧
      Tendsto (fun n => 2*ε n*EffectiveSize.eigenvalueEffective ((r n)^(generationLength p)))
        atTop (𝓝 ((generationLength p * ∑ j, κ j*((u j)^2-(survivorMass p u j)^2))⁻¹)) :=
  generation_effective_limit_of_primitive p κ (fun i => (hp i).le) hs hκ ε hε heps hscale (L+1)
    (fun q hq => phase_positive_power p q hp hs hq)

end Rhone.MarkovChain.DiploidAgePhases
