import Spanning.UnionBound

namespace Spanning.Multi
open Finset Color
variable {n δ b : ℕ} {G : Graph (Vertex n)}

abbrev Positions (n : ℕ) := Fin (Nat.clog 2 (Fintype.card (Vertex n))+1)

def level (n b : ℕ) := scales (Fintype.card (Vertex n)) b

def occupied (G : Graph (Vertex n)) (b : ℕ) : Finset (Positions n) :=
  univ.filter fun i => ∃ v, level n b i ≤ deg G v ∧ deg G v < 2*level n b i

abbrev Axis (G : Graph (Vertex n)) (b : ℕ) := ↥(occupied G b)

def ellAt (G : Graph (Vertex n)) (b : ℕ) (i : Axis G b) := level n b i.val

theorem axis_count (G : Graph (Vertex n)) (b : ℕ) :
    Fintype.card (Axis G b) ≤ Nat.clog 2 n+1 := by
  have p := card_le_univ (occupied G b)
  rw [Fintype.card_fin,Fintype.card_fin] at p
  simpa only [Axis,Fintype.card_coe] using p

theorem positive (pos : 0 < b) (i : Axis G b) : 0 < ellAt G b i :=
  Nat.mul_pos (Nat.two_pow_pos _) pos

theorem bounded (i : Axis G b) : ellAt G b i ≤ n := by
  obtain ⟨v,a,_⟩ := (mem_filter.mp i.property).2
  have d : deg G v ≤ Fintype.card (Vertex n) := card_le_univ _
  rw [Fintype.card_fin] at d
  exact a.trans d

/-- b is the integer low-degree cutoff. The analysis parameter δ may
be larger when all vertices have higher degree. -/
def Threshold (G : Graph (Vertex n)) (b δ : ℕ) :=
  b ≤ δ ∧ (b = δ ∨ ∀ v, δ ≤ deg G v)

theorem lower (h : Threshold G b δ) (i : Axis G b) : δ ≤ 2*ellAt G b i := by
  obtain ⟨v,_,hi⟩ := (mem_filter.mp i.property).2
  rcases h.2 with eq|d
  · have z : b ≤ ellAt G b i := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    omega
  · exact (d v).trans hi.le

theorem occupied_cover (pos : 0 < b) (h : Threshold G b δ) :
    Covers G (ellAt G b) δ := by
  intro e he
  dsimp only
  intro high
  obtain ⟨i,l,u⟩ := dyadic G b pos e he (h.1.trans high)
  have a : i ∈ occupied G b := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases le_total (deg G e.1) (deg G e.2) with le|le
    · rw [min_eq_left le] at l u
      exact ⟨e.1,l,u⟩
    · rw [min_eq_right le] at l u
      exact ⟨e.2,l,u⟩
  exact ⟨⟨i,a⟩,l,u⟩

end Spanning.Multi
