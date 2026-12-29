import Spanning.BucketSize
import Spanning.OutputThree

/-! Joint coverage, center count and row-sampling events at each
scale of the general-graph constructions on printed pp. 16–23. -/
namespace Spanning.Multi
open Finset Color
variable {n l r j : ℕ} {G : Graph (Vertex n)} {m : Mode}

def colors (n l : ℕ) := words (Vertex n) (range l)
def excluded (l j : ℕ) := range (l-2*j)

noncomputable def live (G : Graph (Vertex n)) (l j : ℕ) (w : Vertex n → ℕ) :=
  fun v => (assign G (excluded l j) w v).isSome

def space (G : Graph (Vertex n)) (l r j : ℕ) :=
  colors n l ×ˢ pool G (2*r*j)

theorem space_live (G : Graph (Vertex n)) (lp : 0 < l) (r j : ℕ) :
    (space G l r j).Nonempty :=
  (Fintype.piFinset_nonempty.mpr fun _ => ⟨0,mem_range.mpr lp⟩).product (pool_live ..)

noncomputable def centerBad (G : Graph (Vertex n)) (l j : ℕ) :=
  unclustered G (Color.targets G l) l (2*j) ∪
    many (Vertex n) (range l) (excluded l j) (limit n (2*j) l + j)

noncomputable def rowBad (G : Graph (Vertex n)) (m : Mode) (l r j : ℕ)
    (w : Vertex n → ℕ) :=
  rowFailures G (Spanning.targets G m (label G (excluded l j) w) (live G l j w) l)
    l r (2*r*j)

noncomputable def bad (G : Graph (Vertex n)) (m : Mode) (l r j : ℕ) :=
  trials_bad (colors n l) (pool G (2*r*j)) (centerBad G l j) (rowBad G m l r j)

theorem center_bound (G : Graph (Vertex n)) (lp : 0 < l) (jp : 0 < j) :
    2^j * (centerBad G l j).card ≤ (n+1)*(colors n l).card := by
  have sp : 0 < 2*j := by omega
  have high : ∀ v ∈ Color.targets G l, l*j ≤ (hood G v).card*(2*j) :=
    fun _ h => Nat.mul_le_mul (mem_filter.mp h).2 (by omega)
  have t := (threshold G _ _ _ _ jp high).trans (Nat.mul_le_mul_right _ (card_le_univ _))
  rw [Fintype.card_fin] at t
  have u := center_tail (V := Vertex n) lp sp (enough_limit _ _ lp) j
  rw [Fintype.card_fin] at u
  unfold centerBad
  apply le_trans (Nat.mul_le_mul_left _ (card_union_le ..))
  rw [Nat.mul_add,Nat.add_mul,one_mul]
  exact Nat.add_le_add t u

theorem scale_bound (G : Graph (Vertex n)) (m : Mode) (lp : 0 < l) (jp : 0 < j) (r : ℕ) :
    2^j * (bad G m l r j).card ≤ (n+1+n^2)*(space G l r j).card := by
  apply trials_bound (center_bound G lp jp)
  intro w _
  unfold rowBad
  have h := bucket_miss G m (label G (excluded l j) w) (live G l j w) lp jp r
  rw [Fintype.card_fin] at h
  exact h

end Spanning.Multi
