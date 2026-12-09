/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.FrequencyDependentMoran.PayoffMomentBounds
public import Rhone.Diffusion.FrequencyDependentMoran.PayoffDrift
public import Rhone.Diffusion.Generator
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Polynomial generator limit of the admissible payoff Moran chain -/

@[expose] public section

namespace Rhone.Diffusion

open MarkovChain MeasureTheory Polynomial Filter Topology Set Probability Finset
open scoped NNReal

set_option maxHeartbeats 800000 in
theorem moranPayoff_generatorLimit
    {w a b c d : ℝ} (h : moranPayoffAdmissible w a b c d) :
    GeneratorLimit
      (fun N => moranPayoffChain w a b c d h N)
      moranUpdateClock moranFrequency
      (fun f z => moranAdjustedDrift w a b c d z * deriv f z)
      polynomialFunctions := by
  classical
  let A := 1 - w + w * a
  let B := 1 - w + w * b
  let C := 1 - w + w * c
  let D := 1 - w + w * d
  have hA : 0 < A := h.2.1
  have hD : 0 < D := h.2.2.1
  have hB : 0 ≤ B := h.2.2.2.1
  have hC : 0 ≤ C := h.2.2.2.2
  let m := min A D
  let L := A + D
  have hm : 0 < m := lt_min hA hD
  have hL : 0 < L := add_pos hA hD
  let δ := m / (4 * L)
  have hδ : 0 < δ := div_pos hm (by positivity)
  let FA : ℝ → ℝ := fun z => A * z + B * (1 - z)
  let FB : ℝ → ℝ := fun z => C * z + D * (1 - z)
  let V : ℝ → ℝ := fun z => z * FA z + (1 - z) * FB z
  let E : ℝ → ℝ := fun z => z * A + (1 - z) * D
  have hV (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : m / 2 ≤ V z := by
    have h1 := mul_nonneg (sub_nonneg.mpr (min_le_left A D)) (sq_nonneg z)
    have h2 := mul_nonneg (sub_nonneg.mpr (min_le_right A D)) (sq_nonneg (1 - z))
    have h3 := mul_nonneg (add_nonneg hB hC) (mul_nonneg hz.1 (sub_nonneg.mpr hz.2))
    have h4 := mul_nonneg hm.le (sq_nonneg (z - 1 / 2))
    dsimp [V, FA, FB] at *
    nlinarith
  have hE (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : 0 ≤ E z ∧ E z ≤ L := by
    dsimp [E, L]
    constructor
    · exact add_nonneg (mul_nonneg hz.1 hA.le)
        (mul_nonneg (sub_nonneg.mpr hz.2) hD.le)
    · nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hz.2), mul_nonneg hD.le hz.1]
  have hden (t z : ℝ) (ht : t ∈ Icc (0 : ℝ) δ) (hz : z ∈ Icc (0 : ℝ) 1) :
      0 < V z - t * E z := by
    have he := mul_le_mul ht.2 (hE z hz).2 (hE z hz).1 hδ.le
    have hd : δ * L = m / 4 := by dsimp [δ]; field_simp
    rw [hd] at he
    linarith [hV z hz]
  let F : ℝ → ℝ → ℝ := fun t z =>
    z * (1 - z) * (FA z - FB z - t * (A - D)) / (V z - t * E z)
  have hFc : ContinuousOn (Function.uncurry F) (Icc 0 δ ×ˢ Icc (0 : ℝ) 1) := by
    apply ContinuousOn.div
    · dsimp [F, FA, FB]
      fun_prop
    · dsimp [V, E, FA, FB]
      fun_prop
    · rintro ⟨t, z⟩ ⟨ht, hz⟩
      exact (hden t z ht hz).ne'
  have hFU := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hFc
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) δ := ⟨le_rfl, hδ.le⟩
  have htend : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have hF0 (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
      F 0 z = moranAdjustedDrift w a b c d z := by
    rw [moranAdjustedDrift, clampUnit_of_mem hz]
    dsimp [F, V, FA, FB, moranMeanFitness, moranReplicatorField, A, B, C, D]
    congr 1 <;> ring
  have htU : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝[Icc 0 δ] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨htend, ?_⟩
    filter_upwards [htend.eventually (gt_mem_nhds hδ)] with N hN
    exact ⟨by positivity, hN.le⟩
  have hUN : TendstoUniformlyOn (fun N : ℕ => F (1 / (N : ℝ))) (F 0) atTop
      (Icc (0 : ℝ) 1) := fun u hu => htU.eventually (hFU.tendstoUniformlyOn hzero u hu)
  let q : ℕ → ℝ := fun N => ⨆ i : Fin (N + 1),
    |F (1 / (N : ℝ)) (moranFrequency N i) - F 0 (moranFrequency N i)|
  have hq0 (N : ℕ) : 0 ≤ q N := Real.iSup_nonneg fun i => abs_nonneg _
  have hqt : Tendsto q atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro l hl
      exact Eventually.of_forall fun N => hl.trans_le (hq0 N)
    · intro u hu
      have he := (Metric.tendstoUniformlyOn_iff.mp hUN) (u / 2) (by linarith)
      filter_upwards [he] with N hN
      have hle : q N ≤ u / 2 := by
        apply Real.iSup_le _ (by linarith)
        intro i
        have hh := hN (moranFrequency N i) (moranFrequency_mem_Icc N i)
        rw [Real.dist_eq, abs_sub_comm] at hh
        exact hh.le
      linarith
  have hfinite {N : ℕ} (hN : 3 ≤ N) (ht : 1 / (N : ℝ) ∈ Icc (0 : ℝ) δ)
      (i : Fin (N + 1)) :
      moranPayoffUp w a b c d N i - moranPayoffDown w a b c d N i =
        F (1 / (N : ℝ)) (moranFrequency N i) := by
    have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hn1 : (N : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have ht1 : 0 < 1 - 1 / (N : ℝ) := by
      have : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
      exact sub_pos.mpr ((div_lt_one hn).mpr this)
    let z := moranFrequency N i
    have hfa : moranExcludedFitnessA w a b N i =
        (FA z - 1 / (N : ℝ) * A) / (1 - 1 / (N : ℝ)) := by
      dsimp [moranExcludedFitnessA, moranExcludedPayoffA, FA, z,
        moranFrequency, A, B]
      field_simp
      ring
    have hfb : moranExcludedFitnessB w c d N i =
        (FB z - 1 / (N : ℝ) * D) / (1 - 1 / (N : ℝ)) := by
      dsimp [moranExcludedFitnessB, moranExcludedPayoffB, FB, z,
        moranFrequency, C, D]
      field_simp
      ring
    have hQ : moranTotalFitness w a b c d N i =
        (N : ℝ) * (V z - 1 / (N : ℝ) * E z) / (1 - 1 / (N : ℝ)) := by
      unfold moranTotalFitness
      rw [hfa, hfb]
      dsimp [V, E, z, moranFrequency]
      field_simp
      ring
    have hd : V z - 1 / (N : ℝ) * E z ≠ 0 :=
      (hden _ _ ht (moranFrequency_mem_Icc N i)).ne'
    unfold moranPayoffUp moranPayoffDown
    rw [hfa, hfb, hQ]
    dsimp [F]
    change _ = z * (1 - z) * _ / _
    dsimp [z, moranFrequency] at *
    field_simp
    ring
  refine GeneratorLimit.of_bound fun f hf => ?_
  obtain ⟨p, rfl⟩ := hf
  have hc : ∀ k : ℕ, ∃ M : ℝ, ∀ z ∈ Icc (0 : ℝ) 1,
      |(hasseDeriv k p).eval z| ≤ M := by
    intro k
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hasseDeriv k p).continuousOn (s := Icc (0 : ℝ) 1))
    exact ⟨M, fun z hz => by simpa only [Real.norm_eq_abs] using hM z hz⟩
  choose M hM using hc
  let K : ℝ := ∑ k ∈ Finset.range p.natDegree, |M (2 + k)|
  have hK : 0 ≤ K := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hrem (x y : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
      |p.eval y - p.eval x - p.derivative.eval x * (y - x)| ≤ K * (y - x) ^ 2 := by
    have hexp : p.eval y = ∑ k ∈ Finset.range (p.natDegree + 2),
        (hasseDeriv k p).eval x * (y - x) ^ k := by
      conv_lhs => rw [show y = (y - x) + x by ring]
      rw [← taylor_eval, eval_eq_sum_range' (n := p.natDegree + 2)
        (by rw [natDegree_taylor]; omega)]
      simp only [taylor_coeff]
    have hexp' : p.eval y - p.eval x - p.derivative.eval x * (y - x) =
        ∑ k ∈ Finset.range p.natDegree,
          (hasseDeriv (2 + k) p).eval x * (y - x) ^ (2 + k) := by
      rw [Nat.add_comm p.natDegree 2, Finset.sum_range_add] at hexp
      simp only [Finset.sum_range_succ, Finset.sum_range_zero,
        hasseDeriv_zero', hasseDeriv_one', pow_zero, pow_one, mul_one, zero_add] at hexp
      linarith
    rw [hexp']
    have hxy : |y - x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2, hy.1],
      by linarith [hy.2, hx.1]⟩
    calc
      _ ≤ ∑ k ∈ Finset.range p.natDegree,
          |(hasseDeriv (2 + k) p).eval x * (y - x) ^ (2 + k)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range p.natDegree, |M (2 + k)| * (y - x) ^ 2 := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul, abs_pow, ← sq_abs]
        exact mul_le_mul ((hM (2 + k) x hx).trans (le_abs_self _))
          (pow_le_pow_of_le_one (abs_nonneg _) hxy (by omega)) (by positivity)
          (abs_nonneg _)
      _ = K * (y - x) ^ 2 := by rw [← Finset.sum_mul]
  have hder (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
      |p.derivative.eval z| ≤ |M 1| := by
    simpa only [hasseDeriv_one'] using (hM 1 z hz).trans (le_abs_self _)
  have hRbound {N : ℕ} (hN : 3 ≤ N) (i : Fin (N + 1)) :
      |(moranPayoffChain w a b c d h N).expect
          (fun j => p.eval (moranFrequency N j)) i - p.eval (moranFrequency N i) -
        p.derivative.eval (moranFrequency N i) *
          ((moranPayoffChain w a b c d h N).expect (moranFrequency N) i -
            moranFrequency N i)| ≤ K / (N : ℝ) ^ 2 := by
    let H := moranPayoffChain w a b c d h N
    let z := moranFrequency N i
    let R : Fin (N + 1) → ℝ := fun j =>
      p.eval (moranFrequency N j) - p.eval z -
        p.derivative.eval z * (moranFrequency N j - z)
    have he : H.expect (fun j => p.eval (moranFrequency N j)) i - p.eval z -
        p.derivative.eval z * (H.expect (moranFrequency N) i - z) =
          ∑ j, H.P i j * R j := by
      simp only [FinChain.expect_apply, R, mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ j, H.P i j * p.eval z = p.eval z := by
        rw [← Finset.sum_mul, H.row_sum, one_mul]
      have h2 : ∑ j, H.P i j * (p.derivative.eval z * moranFrequency N j) =
          p.derivative.eval z * ∑ j, H.P i j * moranFrequency N j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      have h3 : ∑ j, H.P i j * (p.derivative.eval z * z) =
          p.derivative.eval z * z := by
        rw [← Finset.sum_mul, H.row_sum, one_mul]
      rw [h1, h2, h3]
    change |H.expect _ i - p.eval z - p.derivative.eval z * (H.expect _ i - z)| ≤ _
    rw [he]
    calc
      _ ≤ ∑ j, |H.P i j * R j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, H.P i j * (K * (moranFrequency N j - z) ^ 2) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_of_nonneg (H.nonneg i j)]
        exact mul_le_mul_of_nonneg_left
          (hrem z _ (moranFrequency_mem_Icc N i) (moranFrequency_mem_Icc N j))
          (H.nonneg i j)
      _ = K * H.expect (fun j => (moranFrequency N j - z) ^ 2) i := by
        rw [FinChain.expect_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ K * (1 / (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (moranPayoff_moment_bounds h hN i).2.1 hK
      _ = K / (N : ℝ) ^ 2 := by ring
  refine ⟨fun N => K / (N : ℝ) + |M 1| * q N, ?_, ?_⟩
  · simpa using (tendsto_const_div_atTop_nhds_zero_nat K).add (hqt.const_mul |M 1|)
  · filter_upwards [eventually_ge_atTop 3, htend.eventually (gt_mem_nhds hδ)]
      with N hN ht i
    have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hfirst : (N : ℝ) *
        ((moranPayoffChain w a b c d h N).expect (moranFrequency N) i -
          moranFrequency N i) =
          moranPayoffUp w a b c d N i - moranPayoffDown w a b c d N i := by
      have hsum (f : ℕ → ℝ) :
          ∑ j ∈ range (N + 1), moranPayoffSourceRow w a b c d N i j * f j =
            moranPayoffStay w a b c d N i * f i +
              moranPayoffUp w a b c d N i * f ((i : ℕ) + 1) +
                moranPayoffDown w a b c d N i * f ((i : ℕ) - 1) := by
        simp only [moranPayoffSourceRow, add_mul, sum_add_distrib, ite_mul, zero_mul]
        rw [sum_ite_eq' (range (N + 1)) (i : ℕ),
          sum_ite_eq' (range (N + 1)) ((i : ℕ) + 1)]
        have himem : (i : ℕ) ∈ range (N + 1) := mem_range.mpr i.2
        have hdsum : (∑ j ∈ range (N + 1),
            if (i : ℕ) = j + 1 then moranPayoffDown w a b c d N i * f j else 0) =
              moranPayoffDown w a b c d N i * f ((i : ℕ) - 1) := by
          rcases Nat.eq_zero_or_pos (i : ℕ) with hiz | hiz
          · simp [hiz, moranPayoffDown]
          · rw [sum_eq_single ((i : ℕ) - 1)]
            · simp [Nat.sub_add_cancel hiz]
            · intro j _ hj
              have : ¬ (i : ℕ) = j + 1 := by omega
              simp [this]
            · intro hnmem
              exact absurd (mem_range.mpr (by omega)) hnmem
        rw [hdsum]
        rcases lt_or_ge (i : ℕ) N with hiLt | hiGe
        · have humem : (i : ℕ) + 1 ∈ range (N + 1) := mem_range.mpr (by omega)
          simp [himem, humem]
        · have hiEq : (i : ℕ) = N := by omega
          simp [hiEq, moranPayoffUp]
      have hexpect : (moranPayoffChain w a b c d h N).expect (moranFrequency N) i =
          moranPayoffStay w a b c d N i * ((i : ℕ) : ℝ) / N +
            moranPayoffUp w a b c d N i * (((i : ℕ) : ℝ) + 1) / N +
              moranPayoffDown w a b c d N i * (((i : ℕ) - 1 : ℕ) : ℝ) / N := by
        rw [FinChain.expect_apply]
        change (∑ j : Fin (N + 1), moranPayoffKernel w a b c d N i j *
          (((j : ℕ) : ℝ) / N)) = _
        simp only [moranPayoffKernel, hN, ite_true]
        rw [Fin.sum_univ_eq_sum_range
            (fun j => moranPayoffSourceRow w a b c d N i j * ((j : ℝ) / N)),
          hsum]
        push_cast
        ring
      rw [hexpect]
      have hNR : (N : ℝ) ≠ 0 := by positivity
      rcases Nat.eq_zero_or_pos (i : ℕ) with hiz | hiz
      · simp [hiz, moranFrequency, moranPayoffUp, moranPayoffDown]
      · rw [Nat.cast_sub hiz]
        simp only [Nat.cast_one, moranFrequency, moranPayoffStay]
        field_simp
        ring
    have hdr := hfirst.trans (hfinite hN ⟨by positivity, ht.le⟩ i)
    let H := moranPayoffChain w a b c d h N
    let z := moranFrequency N i
    let R := H.expect (fun j => p.eval (moranFrequency N j)) i - p.eval z -
      p.derivative.eval z * (H.expect (moranFrequency N) i - z)
    have hDb : |F (1 / (N : ℝ)) z - F 0 z| ≤ q N :=
      le_ciSup (Set.finite_range fun j : Fin (N + 1) =>
        |F (1 / (N : ℝ)) (moranFrequency N j) -
          F 0 (moranFrequency N j)|).bddAbove i
    have herr : generatorError (fun N => moranPayoffChain w a b c d h N)
        moranUpdateClock moranFrequency
        (fun f z => moranAdjustedDrift w a b c d z * deriv f z)
        (fun z => p.eval z) N i =
          (N : ℝ) * R + (F (1 / (N : ℝ)) z - F 0 z) * p.derivative.eval z := by
      dsimp only [generatorError]
      rw [moranUpdateClock, Nat.max_eq_left (show 1 ≤ N by omega),
        (p.hasDerivAt _).deriv, ← hF0 z (moranFrequency_mem_Icc N i)]
      change (N : ℝ) * (H.expect (fun j => p.eval (moranFrequency N j)) i -
        p.eval z) - F 0 z * p.derivative.eval z = _
      change (N : ℝ) * (H.expect (moranFrequency N) i - z) =
        F (1 / (N : ℝ)) z at hdr
      dsimp only [R]
      linear_combination p.derivative.eval z * hdr
    rw [herr]
    calc
      _ ≤ |(N : ℝ) * R| + |(F (1 / (N : ℝ)) z - F 0 z) * p.derivative.eval z| :=
        abs_add_le _ _
      _ = (N : ℝ) * |R| + |F (1 / (N : ℝ)) z - F 0 z| * |p.derivative.eval z| := by
        rw [abs_mul, abs_mul, abs_of_pos hNR]
      _ ≤ (N : ℝ) * (K / (N : ℝ) ^ 2) + q N * |M 1| :=
        add_le_add (mul_le_mul_of_nonneg_left (hRbound hN i) hNR.le)
          (mul_le_mul hDb (hder z (moranFrequency_mem_Icc N i))
            (abs_nonneg _) (hq0 N))
      _ = K / (N : ℝ) + |M 1| * q N := by field_simp

end Rhone.Diffusion
