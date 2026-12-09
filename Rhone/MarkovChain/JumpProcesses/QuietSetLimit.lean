/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.QuietSetTransfer
public import Rhone.MarkovChain.JumpProcesses.PathLawFiniteDim
public import Rhone.MarkovChain.LumpingTrajectory
public import Rhone.LinearAlgebra.MatrixPowerLimitSequence

/-! # Finite-dimensional convergence of projected quiet-set chains -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter MeasureTheory Finset
open scoped Topology

private theorem tendsto_floor_div_mul {c : ℕ → ℝ}
    (hc : ∀ᶠ N in atTop, 0 < c N) (hc₀ : Tendsto c atTop (𝓝 0)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N => (⌊t / c N⌋₊ : ℝ) * c N) atTop (𝓝 t) := by
  have hlo : Tendsto (fun N => t - c N) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub hc₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [hc] with N hN
    have h := (div_lt_iff₀ hN).mp (Nat.lt_floor_add_one (t / c N))
    rw [add_mul, one_mul] at h
    linarith
  · filter_upwards [hc] with N hN
    exact (le_div_iff₀ hN).mp (Nat.floor_le (div_nonneg ht hN.le))

section FiniteChain

variable {K : Type*} [Fintype K] [DecidableEq K] [MeasurableSpace K] [DiscreteMeasurableSpace K]

theorem FinChain.tendsto_pathLaw_real_fdd_of_generator (D : ℕ → FinChain K) (R : RateChain K)
    (c : ℕ → ℝ) (hc : ∀ᶠ N in atTop, 0 < c N) (hc₀ : Tendsto c atTop (𝓝 0))
    (hgen : ∀ i j, Tendsto (fun N => ((D N).P i j - if i = j then 1 else 0) / c N)
      atTop (𝓝 (R.Q i j))) {m : ℕ} (t : Fin m → ℝ) (ht : Monotone t)
    (ht₀ : ∀ i, 0 ≤ t i) (x : K) (y : Fin m → K) :
    Tendsto (fun N => ((D N).pathLaw x).real {ω | ∀ i, ω ⌊t i / c N⌋₊ = y i})
      atTop (𝓝 (R.fddMass x t y)) := by
  let n (N : ℕ) (i : Fin m) := ⌊t i / c N⌋₊
  have hcons (N : ℕ) : (Fin.cons 0 (n N) : Fin (m + 1) → ℕ) =
      fun j => ⌊(Fin.cons 0 t : Fin (m + 1) → ℝ) j / c N⌋₊ := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp
    · simp [n]
  have hcons₀ (j : Fin (m + 1)) : 0 ≤ (Fin.cons 0 t : Fin (m + 1) → ℝ) j := by
    refine Fin.cases ?_ (fun i => ?_) j
    · simp
    · simpa using ht₀ i
  have hsep (i : Fin m) : Tendsto (fun N =>
      ((n N i - (Fin.cons 0 (n N) : Fin (m + 1) → ℕ) i.castSucc : ℕ) : ℝ) * c N)
      atTop (𝓝 (t i - (Fin.cons 0 t : Fin (m + 1) → ℝ) i.castSucc)) := by
    let s : ℝ := (Fin.cons 0 t : Fin (m + 1) → ℝ) i.castSucc
    have hsi : s ≤ t i := sub_nonneg.mp (RateChain.fdd_increment_nonneg ht ht₀ i)
    refine ((tendsto_floor_div_mul hc hc₀ (ht₀ i)).sub
      (tendsto_floor_div_mul hc hc₀ (hcons₀ i.castSucc))).congr' ?_
    filter_upwards [hc] with N hN
    rw [hcons N, Nat.cast_sub, sub_mul]
    exact Nat.floor_le_floor (div_le_div_of_nonneg_right hsi hN.le)
  have hlim : Tendsto (fun N => chainProd (fun i => (D N).stepN
      (n N i - (Fin.cons 0 (n N) : Fin (m + 1) → ℕ) i.castSucc)) x y)
      atTop (𝓝 (R.fddMass x t y)) := by
    unfold chainProd RateChain.fddMass
    refine tendsto_finsetProd _ fun i _ => ?_
    exact Rhone.LinearAlgebra.tendsto_pow_exp_of_mul_tendsto_matrix_apply hc hc₀
      (Rhone.LinearAlgebra.generator_expansion_isLittleO
        (fun N => (D N).P) c R.Q hc hgen) (hsep i) _ _
  apply hlim.congr'
  filter_upwards [hc] with N hN
  exact ((D N).pathLaw_real_fdd (n N)
    (fun _ _ hij => Nat.floor_le_floor (div_le_div_of_nonneg_right (ht hij) hN.le)) x y).symm

end FiniteChain

namespace DiscreteProcess

variable {S : ℕ → Type*} [∀ N, MeasurableSpace (S N)] [∀ N, MeasurableSingletonClass (S N)]
  [∀ N, Countable (S N)] (P : ∀ N, DiscreteProcess (S N))
  {Q : ∀ N, Set (S N)} [∀ N, Fintype (Q N)]
  (hQ : ∀ N, MeasurableSet (Q N))
  (hreturn : ∀ N (y : Q N), ((P N).pathLaw y) {ω | quietReturnTime (Q N) ω = ⊤} = 0)
  {K : Type*} [Fintype K] [DecidableEq K] [MeasurableSpace K] [DiscreteMeasurableSpace K]
  (e : ∀ N, Q N ≃ K)

private noncomputable def labeledQuietChain (N : ℕ) : FinChain K where
  P i j := ((P N).quietTrace (Q N) (hQ N) (hreturn N)).P ((e N).symm i) ((e N).symm j)
  nonneg i j := ((P N).quietTrace (Q N) (hQ N) (hreturn N)).nonneg _ _
  row_sum i := by
    rw [(e N).symm.sum_comp]
    exact ((P N).quietTrace (Q N) (hQ N) (hreturn N)).row_sum _

omit [∀ N, Countable (S N)] [MeasurableSpace K] [DiscreteMeasurableSpace K] in
private theorem labeledQuietChain_lumps (N : ℕ) :
    ((P N).quietTrace (Q N) (hQ N) (hreturn N)).Lumps (e N)
      (labeledQuietChain P hQ hreturn e N) := by
  classical
  intro i j
  have hsingle : (univ.filter fun y : Q N => e N y = j) = {(e N).symm j} := by
    ext y
    simp [← (e N).eq_symm_apply]
  rw [hsingle]
  simp [labeledQuietChain]

theorem tendsto_projected_originalClock_fdd_of_trace_generator
    (p : ∀ N, S N → K) (hp : ∀ N (z : Q N), p N z = e N z)
    (R : RateChain K) (c M : ℕ → ℝ) (hc : ∀ᶠ N in atTop, 0 < c N)
    (hc₀ : Tendsto c atTop (𝓝 0)) (hM₀ : ∀ N, 0 ≤ M N) (hM : Tendsto M atTop (𝓝 0))
    (htail : ∀ N (z : Q N) (n : ℕ),
      (∑ j ∈ range n, (P N).quietAvoidProb (Q N) z (j + 1)) ≤ M N)
    (hgen : ∀ i j, Tendsto (fun N => (((P N).quietTrace (Q N) (hQ N) (hreturn N)).P
        ((e N).symm i) ((e N).symm j) - if i = j then 1 else 0) / c N) atTop (𝓝 (R.Q i j)))
    {m : ℕ} (t : Fin m → ℝ) (ht : Monotone t) (ht₀ : ∀ i, 0 ≤ t i)
    (x : K) (y : Fin m → K) :
    Tendsto (fun N => ((P N).pathLaw ((e N).symm x)).real
      {ω | ∀ i, p N (ω ⌊t i / c N⌋₊) = y i}) atTop (𝓝 (R.fddMass x t y)) := by
  classical
  let D := labeledQuietChain P hQ hreturn e
  let x' (N : ℕ) := (e N).symm x
  let k (i : Fin m) (N : ℕ) := ⌊t i / c N⌋₊
  let C : ℝ := ∑ i : K, |R.Q i i| + 1
  have hC : 0 ≤ C := by
    dsimp [C]
    exact add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) zero_le_one
  have hdiag (i : K) : Tendsto (fun N => (1 - (D N).P i i) / c N) atTop (𝓝 (-R.Q i i)) := by
    simpa only [ite_true, ← neg_div, neg_sub, D, labeledQuietChain] using (hgen i i).neg
  have hCD (i : K) : -R.Q i i < C := by
    have hs : |R.Q i i| ≤ ∑ j : K, |R.Q j j| :=
      single_le_sum (fun j _ => abs_nonneg (R.Q j j)) (mem_univ i)
    dsimp [C]
    linarith [neg_le_abs (R.Q i i)]
  have hExit : ∀ᶠ N in atTop, ∀ z : Q N,
      1 - ((P N).quietTrace (Q N) (hQ N) (hreturn N)).P z z ≤ C * c N := by
    have hAll : ∀ᶠ N in atTop, ∀ i : K, (1 - (D N).P i i) / c N < C :=
      Filter.eventually_all.2 fun i => (hdiag i).eventually (Iio_mem_nhds (hCD i))
    filter_upwards [hc, hAll] with N hcN hN z
    have hz := ((div_lt_iff₀ hcN).mp (hN (e N z))).le
    simpa [D, labeledQuietChain] using hz
  have hMismatch (i : Fin m) := tendsto_originalClock_mismatch_zero P x' hQ hreturn
    (k i) c M hc hc₀ hM₀ hM htail (Fintype.card K)
    (fun N => (Fintype.card_congr (e N)).le) hC
    (K := t i) (by
      filter_upwards [hc] with N hN
      exact (le_div_iff₀ hN).mp (Nat.floor_le (div_nonneg (ht₀ i) hN.le))) hExit
  have hTrace := FinChain.tendsto_pathLaw_real_fdd_of_generator D R c hc hc₀ hgen t ht ht₀ x y
  have hMapped (N : ℕ) : ((P N).pathLaw (x' N)).map
      (fun ω (n : ℕ) => e N (quietTracePath (Q N) (x' N) ω n)) = (D N).pathLaw x := by
    have hmap : Measurable (fun (v : ℕ → Q N) (n : ℕ) => e N (v n)) :=
      measurable_pi_iff.2 fun n => (Measurable.of_discrete (f := e N)).comp (measurable_pi_apply n)
    rw [← Function.comp_def (f := fun (v : ℕ → Q N) (n : ℕ) => e N (v n)),
      ← Measure.map_map hmap (measurable_quietTracePath (hQ N) (x' N)),
      (P N).pathLaw_map_quietTracePath (hQ N) (hreturn N) (x' N),
      (labeledQuietChain_lumps P hQ hreturn e N).map_pathLaw]
    simp [D, x']
  have hEvent (N : ℕ) : MeasurableSet {ω : ℕ → K | ∀ i, ω (k i N) = y i} := by
    have heq : {ω : ℕ → K | ∀ i, ω (k i N) = y i} =
        ⋂ i, (fun ω : ℕ → K => ω (k i N)) ⁻¹' {y i} := by ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun i => measurable_pi_apply (k i N) (measurableSet_singleton _)
  have hTrace' : Tendsto (fun N => ((P N).pathLaw (x' N)).real
      {ω | ∀ i, p N (quietTracePath (Q N) (x' N) ω (k i N)) = y i})
      atTop (𝓝 (R.fddMass x t y)) := by
    refine hTrace.congr fun N => ?_
    simp only [measureReal_def]
    congr 1
    change ((D N).pathLaw x) {ω | ∀ i, ω (k i N) = y i} = _
    have hmeas : Measurable (fun (ω : ℕ → S N) (n : ℕ) =>
        e N (quietTracePath (Q N) (x' N) ω n)) :=
      measurable_pi_iff.2 fun n => (Measurable.of_discrete (f := e N)).comp
        ((measurable_pi_apply n).comp (measurable_quietTracePath (hQ N) (x' N)))
    rw [← hMapped N, Measure.map_apply hmeas (hEvent N)]
    congr 1
    ext ω
    simp [hp]
  exact tendsto_originalClock_fdd_of_trace P x' p k {z | ∀ i, z i = y i} hMismatch hTrace'

end DiscreteProcess

end Rhone.MarkovChain
