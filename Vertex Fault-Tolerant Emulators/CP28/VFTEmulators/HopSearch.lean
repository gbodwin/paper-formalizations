import VFTEmulators.HopTrace
namespace VFTEmulators.FullHop
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000
open Pt

open Finder
variable {A : Finset Pt} {x y : Pt} {t : ℕ}
theorem link (hx : x ∉ A) (hy : y ∉ A) (ne : x ≠ y)
    (g : s(x,y) ∈ G) (m : s(x,y) ∈ H) (r : cost G H unitW A y v ≤ t) :
    cost G H unitW A x v ≤ ((t+1 : ℕ) : ℝ≥0∞) := by
  rw [Nat.cast_add,Nat.cast_one,add_comm]
  exact (tri H (dist G unitW A) A x y v).trans
    (add_le_add ((edge _ hx hy ⟨ne,m⟩).trans (edge unitW hx hy ⟨ne,g⟩)) r)
theorem shortOne : cost G H unitW ∅ u v ≤ 2 := by
  suffices cost G H unitW ∅ u v ≤ ((2:ℕ) : ℝ≥0∞) by simpa
  apply link (y:=z) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply link (y:=v) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp [cost,self _ _ (by decide : v ∉ (∅ : Finset Pt))]
theorem shortTwo : cost G H unitW {z} u v ≤ ((5:ℕ) : ℝ≥0∞) := by
  apply link (y:=a) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply link (y:=b) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply link (y:=c) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply link (y:=h) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply link (y:=v) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp [cost,self _ _ (by decide : v ∉ ({z} : Finset Pt))]
theorem used (fuel : ℕ) (A : Finset Pt) :
    A ⊆ (loop G H u v 5 fuel A).1 := by
  induction fuel generalizing A with
  | zero => exact Subset.rfl
  | succ i ih =>
    rw [loop];dsimp only;split
    · exact Subset.rfl
    exact Subset.trans subset_union_left (ih _)
theorem overloaded (fuel : ℕ) :
    4 < (loop G H u v 5 (fuel+2) ∅).1.card := by
  rw [loop];dsimp only;split
  · rename_i g
    apply (Finder.miss g _).elim
    exact shortOne.trans (by norm_num)
  rename_i S s1
  rw [firstStep shortOne (found s1),loop]
  dsimp only;split
  · rename_i g;exact (Finder.miss g shortTwo).elim
  rename_i T s2
  exact lt_of_lt_of_le (secondStep (found s2)) (card_le_card (used fuel _))
theorem noUV : (algorithm3 G H u v 3 1).1 = false := by
  unfold algorithm3;split
  · rfl
  dsimp only
  apply decide_eq_false
  have eq : Fintype.card Pt = 7 := by decide
  rw [eq]
  exact (overloaded 6).not_ge
theorem noBC : (algorithm3 G H b c 3 1).1 = false := by
  unfold algorithm3
  rw [ite_eq_left (by decide : b ≠ c ∧ s(b,c) ∈ H)]

end
end VFTEmulators.FullHop
