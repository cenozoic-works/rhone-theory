module

public import Rhone.Coalescent.OverlappingGenerations.DiploidAdultOverlapModes

/-! # The genotype-count form of the physical diploid partial-replacement law -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.DiploidAdultRetention
open Finset

variable {N B : ℕ}

def genotype (a : Adult) : Fin 3 :=
  ⟨(if a 0 then 1 else 0)+(if a 1 then 1 else 0), by
    by_cases h₀ : a 0 <;> by_cases h₁ : a 1 <;> simp [h₀,h₁]⟩

theorem dose_genotype (a : Adult) :
    dose a = ((genotype a).val : ℝ) := by
  simp only [dose,Fin.sum_univ_two]
  cases h₀ : a 0 <;> cases h₁ : a 1 <;> norm_num [mark,genotype,h₀,h₁]

theorem heterozygote_genotype (a : Adult) : heterozygote a = if genotype a = 1 then 1 else 0 := by
  cases h₀ : a 0 <;> cases h₁ : a 1 <;>
    norm_num [heterozygote,genotype,Fin.ext_iff,h₀,h₁]

def histogram (g : Roster N) (k : Fin 3) : ℕ :=
  (univ.filter fun i => genotype (g i) = k).card

def GenotypeCount (N : ℕ) : Type := {c : Fin 3 → ℕ // c ∈ Set.range (histogram (N:=N))}

def count (g : Roster N) : GenotypeCount N := ⟨histogram g,⟨g,rfl⟩⟩

instance : DecidableEq (GenotypeCount N) := Classical.decEq _

instance : Fintype (GenotypeCount N) := by
  exact Fintype.ofSurjective count (by rintro ⟨_,⟨g,rfl⟩⟩; exact ⟨g,rfl⟩)

def representative (c : GenotypeCount N) : Roster N := Classical.choose c.property

theorem count_representative (c : GenotypeCount N) : count (representative c) = c :=
  Subtype.ext (Classical.choose_spec c.property)

def countFreq (c : GenotypeCount N) : ℝ := (∑ k, (c.val k : ℝ) * k.val)/(2*(N : ℝ))
def countH (c : GenotypeCount N) : ℝ := (c.val 1 : ℝ)/(N : ℝ)
def countD (c : GenotypeCount N) : ℝ := 2*countFreq c*(1-countFreq c)

theorem sum_genotype (g : Roster N) (f : Fin 3 → ℝ) :
    ∑ i, f (genotype (g i)) = ∑ k, (histogram g k : ℝ)*f k := by
  classical
  rw [← sum_fiberwise_of_maps_to (s:=univ) (t:=univ)
    (g := fun i => genotype (g i)) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro k _
  rw [show (∑ i ∈ univ.filter (fun i => genotype (g i) = k), f (genotype (g i))) =
        ∑ _i ∈ univ.filter (fun i => genotype (g i) = k), f k by
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]]
  simp [histogram,nsmul_eq_mul]

theorem countFreq_eq (g : Roster N) : countFreq (count g) = frequency g := by
  change (∑ k, (histogram g k : ℝ) * k.val)/(2*(N : ℝ)) = _
  have he := sum_genotype g (fun k => (k.val : ℝ))
  unfold frequency
  simp_rw [dose_genotype]
  rw [he]

theorem countH_eq (g : Roster N) : countH (count g) = H g := by
  change (histogram g 1 : ℝ)/(N : ℝ) = _
  unfold H
  have he := sum_genotype g (fun k => if k=1 then (1 : ℝ) else 0)
  simp_rw [heterozygote_genotype]
  rw [he]
  simp

theorem countD_eq (g : Roster N) : countD (count g) = D g := by
  simp [countD,D,countFreq_eq]

def genotypeChain (hN : 0 < N) (hB : B ≤ N) : FinChain (GenotypeCount N) :=
  FinChain.ofWeightedUpdate eventWeight eventWeight_nonneg (eventWeight_sum hN)
    (fun c e => count (updateRoster hB (representative c) e))

theorem genotype_expect (hN : 0 < N) (hB : B ≤ N) (c : GenotypeCount N)
    (f : GenotypeCount N → ℝ) :
    (genotypeChain hN hB).expect f c = (adultChain hN hB).expect (f ∘ count) (representative c) := by
  unfold genotypeChain adultChain
  rw [FinChain.expect_ofWeightedUpdate,FinChain.expect_ofWeightedUpdate]
  rfl

theorem genotype_PH (hN : 0 < N) (hB : B ≤ N) (c : GenotypeCount N) :
    (genotypeChain hN hB).expect countH c = (1-beta N B)*countH c+beta N B*countD c := by
  rw [genotype_expect]
  have hEq : countH ∘ count = (H : Roster N → ℝ) := funext countH_eq
  rw [hEq,PH hN hB,← countH_eq,← countD_eq,count_representative]

theorem genotype_PD (hN : 1 < N) (hB : B ≤ N) (c : GenotypeCount N) :
    (genotypeChain (by omega) hB).expect countD c = alpha N B*countH c+delta N B*countD c := by
  rw [genotype_expect]
  have hEq : countD ∘ count = (D : Roster N → ℝ) := funext countD_eq
  rw [hEq,PD hN hB,← countH_eq,← countD_eq,count_representative]

end Rhone.MarkovChain.DiploidAdultRetention
