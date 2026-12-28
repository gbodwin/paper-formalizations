import Shifts
namespace BH.Source
open MeasureTheory Set

/-- The bounds on C and D guarantee an available integer within 1/2. -/
theorem half_step (C : ℤ) (d t : ℝ) (hd : 1 ≤ d) (hd' : d ≤ C)
    (ht : t ∈ Ioo (0:ℝ) 1) (x : ℤ)
    (best : ∀ y : ℤ, 0 ≤ y → y ≤ C → |(x:ℝ)+t-d| ≤ |(y:ℝ)+t-d|) :
    |(x:ℝ)+t-d| ≤ 1/2 := by
  let j : ℤ := ⌊d+1/2-t⌋
  have a : (j:ℝ) ≤ d+1/2-t := Int.floor_le _
  have b : d+1/2-t < (j:ℝ)+1 := Int.lt_floor_add_one _
  have jl : 0 ≤ j := by
    have h : (-1:ℤ) < j := by
      rw [← Int.cast_lt (R:=ℝ)]
      norm_num
      linarith [ht.2]
    omega
  have jh : j ≤ C := by
    have h : j < C+1 := by
      rw [← Int.cast_lt (R:=ℝ),Int.cast_add,Int.cast_one]
      linarith [ht.1]
    omega
  exact (best j jl jh).trans (abs_le.mpr ⟨by linarith,by linarith⟩)

/-- Fresh-shift version of L3, conditioning on any prefix that meets.
Any nearest-step rule with either tie break works. -/
theorem lemma3 (d e : ℝ) (de : d ≤ e) (x y : ℝ → ℤ)
    (hx : ∀ t ∈ Ioo (0:ℝ) 1, |(x t:ℝ)+t-d| ≤ 1/2)
    (hy : ∀ t ∈ Ioo (0:ℝ) 1, |(y t:ℝ)+t-e| ≤ 1/2) :
    ENNReal.ofReal (min (e-d) 1) ≤ volume {t ∈ Ioo (0:ℝ) 1 | x t ≠ y t} := by
  let a := min (e-d) 1
  let i : ℤ := ⌊d+1/2⌋
  let f := d+1/2-(i:ℝ)
  have h₀ : 0 ≤ a := le_min (by linarith) (by norm_num)
  have h₁ : a ≤ 1 := min_le_right _ _
  have h₂ : a ≤ e-d := min_le_left _ _
  have hf : 0 ≤ f := sub_nonneg.mpr (Int.floor_le _)
  have hf' : f < 1 := by unfold f i; linarith [Int.lt_floor_add_one (d+1/2)]
  have split (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (j : ℤ)
      (ha : d+1/2 < j+t) (hb : j+t < e+1/2) : x t ≠ y t := by
    have hi : (x t:ℝ) < j := by linarith [(abs_le.mp (hx t ht)).2]
    have hj : (j:ℝ) < y t + (1:ℝ) := by linarith [(abs_le.mp (hy t ht)).1]
    rw [← Int.cast_one,← Int.cast_add,Int.cast_lt] at hj
    rw [Int.cast_lt] at hi
    omega
  by_cases h : f+a ≤ 1
  · have sub : Ioo f (f+a) ⊆ {t ∈ Ioo (0:ℝ) 1 | x t ≠ y t} := by
      rintro t ⟨ht,ht'⟩
      have mem : t ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
      refine ⟨mem,split t mem i ?_ ?_⟩ <;> unfold f at * <;> linarith
    apply le_trans _ (measure_mono sub)
    rw [Real.volume_Ioo,add_sub_cancel_left]
  · have sub : Ioo f 1 ∪ Ioo 0 (f+a-1) ⊆ {t ∈ Ioo (0:ℝ) 1 | x t ≠ y t} := by
      rintro t (⟨ht,ht'⟩|⟨ht,ht'⟩)
      · have mem : t ∈ Ioo (0:ℝ) 1 := ⟨by linarith,ht'⟩
        refine ⟨mem,split t mem i ?_ ?_⟩ <;> unfold f at * <;> linarith
      · have mem : t ∈ Ioo (0:ℝ) 1 := ⟨ht,by linarith⟩
        refine ⟨mem,split t mem (i+1) ?_ ?_⟩ <;> rw [Int.cast_add,Int.cast_one] <;>
          unfold f at * <;> linarith
    have dis : Disjoint (Ioo f 1) (Ioo 0 (f+a-1)) :=
      Set.disjoint_left.mpr fun t ht ht' => by linarith [ht.1,ht'.2]
    apply le_trans _ (measure_mono sub)
    rw [measure_union dis measurableSet_Ioo,Real.volume_Ioo,Real.volume_Ioo,
        ← ENNReal.ofReal_add (by linarith) (by linarith),show 1-f+(f+a-1-0) = a by ring]

end BH.Source
#print axioms BH.Source.lemma3
