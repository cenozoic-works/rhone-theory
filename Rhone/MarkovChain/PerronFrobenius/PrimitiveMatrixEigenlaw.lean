module
public import Rhone.MarkovChain.PerronFrobenius.PositiveMatrixEigenlaw

/-! # Positive finite eigenlaws for a nonnegative matrix with a positive power -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain
open Finset Matrix Filter Set
open scoped Topology

variable {X : Type*} [Fintype X] [Nonempty X] [DecidableEq X]

theorem exists_eigenlaw_of_positive_power (K : Matrix X X ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hentry : ∃ i j, 0 < K i j)
    (n : ℕ) (hn : ∀ i j, 0 < (K^n) i j) :
    ∃ r v, IsPositiveMatrixEigenlaw K r v := by
  obtain ⟨r,v,hv⟩ := exists_isPositiveMatrixEigenlaw (K^n) hn
    (∑ i, ∑ j, (K^n) i j)
    (fun i => single_le_sum (fun i _ => sum_nonneg fun j _ => (hn i j).le) (mem_univ i))
  have hV : v ᵥ* K^n = r • v := funext hv.2.2.2
  let A := v ᵥ* K
  let s := ∑ j, A j
  have ha (j : X) : 0 ≤ A j := by
    exact sum_nonneg fun i _ => mul_nonneg (hv.2.1 i).le (hK i j)
  have hs : 0 < s := by
    obtain ⟨i,j,h⟩ := hentry
    apply sum_pos' (fun j _ => ha j)
    refine ⟨j, mem_univ j, ?_⟩
    exact sum_pos' (fun i _ => mul_nonneg (hv.2.1 i).le (hK i j))
      ⟨i, mem_univ i, mul_pos (hv.2.1 i) h⟩
  let w := s⁻¹ • A
  have hwneg (j : X) : 0 ≤ w j := mul_nonneg (inv_nonneg.mpr hs.le) (ha j)
  have hw1 : ∑ j, w j = 1 := by
    simp only [w, Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ hs.ne'
  have hwEig : w ᵥ* K^n = r • w := by
    dsimp only [w, A]
    rw [smul_vecMul, vecMul_vecMul, ← pow_succ', pow_succ, ← vecMul_vecMul, hV, smul_vecMul]
    rw [smul_comm]
  have hwLaw : IsPositiveMatrixEigenlaw (K^n) r w :=
    isPositiveMatrixEigenlaw_of_nonneg hn hwneg hw1 (congrFun hwEig)
  have hwv : w = v := (isPositiveMatrixEigenlaw_unique hn hwLaw hv).2
  refine ⟨s, v, hs, hv.2.1, hv.2.2.1, ?_⟩
  intro j
  have hj := congrFun hwv j
  change s⁻¹ * A j = v j at hj
  change A j = s * v j
  rw [← hj, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]

theorem stationary_unique_of_positive_power (K : Matrix X X ℝ) (n : ℕ)
    (hn : ∀ i j, 0 < (K^n) i j) (u v : X → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hu1 : ∑ i, u i = 1) (hv1 : ∑ i, v i = 1)
    (huK : u ᵥ* K = u) (hvK : v ᵥ* K = v) : u = v := by
  have hpow (w : X → ℝ) (hw : w ᵥ* K = w) (j : ℕ) : w ᵥ* K^j = w := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ← vecMul_vecMul, ih, hw]
  have hu' : IsPositiveMatrixEigenlaw (K^n) 1 u :=
    isPositiveMatrixEigenlaw_of_nonneg hn hu hu1 fun i => by simpa [vecMul, dotProduct] using congrFun (hpow u huK n) i
  have hv' : IsPositiveMatrixEigenlaw (K^n) 1 v :=
    isPositiveMatrixEigenlaw_of_nonneg hn hv hv1 fun i => by simpa [vecMul, dotProduct] using congrFun (hpow v hvK n) i
  exact (isPositiveMatrixEigenlaw_unique hn hu' hv').2

omit [DecidableEq X] [Nonempty X] in
theorem tendsto_eigenlaw_of_unique_stationary (K : ℕ → Matrix X X ℝ) (K₀ : Matrix X X ℝ)
    (r : ℕ → ℝ) (v : ℕ → X → ℝ) (π : X → ℝ)
    (hK : ∀ i j, Tendsto (fun n => K n i j) atTop (𝓝 (K₀ i j)))
    (hr : Tendsto r atTop (𝓝 1))
    (hv : ∀ n, IsPositiveMatrixEigenlaw (K n) (r n) (v n))
    (huniq : ∀ w : X → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i = 1) → w ᵥ* K₀ = w → w = π) :
    Tendsto v atTop (𝓝 π) := by
  let box : Set (X → ℝ) := Set.pi Set.univ (fun _ => Set.Icc 0 1)
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hin (n : ℕ) : v n ∈ box := by
    intro i _
    refine ⟨(hv n).2.1 i |>.le, ?_⟩
    rw [← (hv n).2.2.1]
    exact single_le_sum (fun j _ => ((hv n).2.1 j).le) (mem_univ i)
  apply hbox.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hin)
  intro w hw hcl
  obtain ⟨ψ,hψ,ht⟩ := hcl.tendsto_subseq
  have hcoord (i : X) : Tendsto (fun n => v (ψ n) i) atTop (𝓝 (w i)) :=
    tendsto_pi_nhds.mp ht i
  have hnormal := tendsto_finsetSum univ (fun i _ => hcoord i)
  have hN : ∑ i, w i = 1 := tendsto_nhds_unique hnormal
    (by simpa only [(hv _).2.2.1] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
  apply huniq w (fun i => (hw i (Set.mem_univ i)).1) hN
  ext j
  have hleft := tendsto_finsetSum univ (fun i _ => (hcoord i).mul ((hK i j).comp hψ.tendsto_atTop))
  have hright := (hr.comp hψ.tendsto_atTop).mul (hcoord j)
  have heq : ∀ n, (∑ i, v (ψ n) i * K (ψ n) i j) = r (ψ n) * v (ψ n) j :=
    fun n => (hv (ψ n)).2.2.2 j
  change ∑ i, w i * K₀ i j = w j
  rw [← one_mul (w j)]
  exact tendsto_nhds_unique hleft (hright.congr fun n => (heq n).symm)

end Rhone.MarkovChain
