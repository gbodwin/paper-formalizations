import Spanning.EarlyScan
import Spanning.CenterWork
import Spanning.ScanLaw

namespace Spanning.Scan
open Color Multi Finset
variable {n l j r : ℕ} {G : Graph (Vertex n)} {o : Rows n} {w : Vertex n → ℕ}

/-- A slow event for the assignment branch actually used at a scale. -/
def slow (G : Graph (Vertex n)) (o : Rows n) (l j : ℕ) :=
  if volume G ≤ n*l^2 then overfull G l j else late o l j

theorem slow_bound (lp : 0 < l) (jp : 0 < j)
    (perm : ¬volume G ≤ n*l^2 → Shuffled G o) :
    2^j * (slow G o l j ×ˢ pool G (2*r*j)).card ≤
      (n+1+n^2)*(space G l r j).card := by
  rw [space,card_product,card_product,← mul_assoc,← mul_assoc]
  apply Nat.mul_le_mul_right
  rw [slow]
  split
  · have le : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    exact (overfull_tail G lp jp).trans (Nat.mul_le_mul_right _ (by omega))
  · exact (late_tail (perm (by assumption)) lp jp).trans (Nat.mul_le_mul_right _ (by omega))

def delays (G : Graph (Vertex n)) (b : ℕ) (o : Axis G b → Rows n) (r j : ℕ) :=
  univ.biUnion (slice (fun i => space G (ellAt G b i) r j)
    (fun i => slow G (o i) (ellAt G b i) j ×ˢ pool G (2*r*j)))

theorem delay_tail (hn : 2 ≤ n) {b : ℕ} (bp : 0 < b) {a : Axis G b → Rows n}
    (leg : a ∈ orders G b) (r : ℕ) :
    let j := 100*Nat.clog 2 n
    n^95*(delays G b a r j).card ≤ (productSpace G (ellAt G b) r j).card := by
  intro j
  have jp : 0 < j := Nat.mul_pos (by decide) (Nat.clog_pos (by decide) hn)
  apply high_confidence hn (axis_count G b)
  exact simultaneous _ _ fun i => slow_bound (positive bp i) jp (shuffled leg i)

theorem no_delay {b : ℕ} {a : Axis G b → Rows n} {u : Axis G b → Choices n}
    (leg : u ∈ productSpace G (ellAt G b) r j)
    (ok : u ∉ delays G b a r j) (i : Axis G b) :
    (u i).1 ∉ slow G (a i) (ellAt G b i) j := by
  intro bad
  apply ok
  refine mem_biUnion.mpr ⟨i,mem_univ _,Fintype.mem_piFinset.mpr ?_⟩
  intro t
  by_cases eq : t = i
  · subst t
    rw [ite_eq_left rfl]
    exact mem_product.mpr ⟨bad,(mem_product.mp (Fintype.mem_piFinset.mp leg i)).2⟩
  · rw [ite_eq_right eq]
    exact Fintype.mem_piFinset.mp leg t

end Spanning.Scan
