import VFTEmulators.HopGraph
namespace VFTEmulators.FullHop
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000
open Pt

def F : Finset Pt := {z}
theorem potential {A : Net} {w : Weight Pt} (p : Pt → ℕ)
    (lips : ∀ i j, i ∉ F → j ∉ F → Adj A i j → (p i : ℝ≥0∞) ≤ w i j + p j)
    (x y : Pt) : (p x : ℝ≥0∞) ≤ dist A w F x y + p y := by
  rw [← tsub_le_iff_right]
  apply le_dist
  intro cost1 path
  rw [tsub_le_iff_right]
  induction path with
  | nil hx => simp
  | cons hi edge1 sub ih =>
    rw [add_assoc]
    exact (lips _ _ hi sub.start edge1).trans (add_le_add le_rfl ih)
theorem expensive : 5 ≤ dist G (undirected W) F b c := by
  have lip : ∀ i j, i ∉ F → j ∉ F → Adj G i j →
      (base i : ℝ≥0∞) ≤ undirected W i j + base j := by
    intro i j hx hy m
    unfold undirected W
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (baseBound i j (by simpa [F] using hx) (by simpa [F] using hy) m.2)
  simpa [base] using potential base lip b c
theorem unitLower {x y : Pt} (ne : x ≠ y) : 1 ≤ dist G (undirected W) F x y := by
  apply le_dist
  intro d r
  cases r with
  | nil => contradiction
  | @cons i j l r1 _ _ _ =>
    apply le_trans _ (le_add_right le_rfl)
    unfold undirected W fee;split <;> norm_num
theorem nine : 9 ≤ cost G H (undirected W) F u v := by
  have lip : ∀ i j, i ∉ F → j ∉ F → Adj H i j →
      (mixed i : ℝ≥0∞) ≤ dist G (undirected W) F i j + mixed j := by
    intro i j hx hy e
    rcases mixedBound i j (by simpa [F] using hx) (by simpa [F] using hy) e.2 with m|⟨rfl,rfl⟩
    · apply le_trans _ (add_le_add (unitLower e.1) le_rfl)
      exact_mod_cast m
    apply le_trans _ (add_le_add expensive le_rfl)
    norm_num [mixed]
  simpa [mixed,cost] using potential mixed lip u v
theorem one : dist G (undirected W) F u v ≤ 1 := by
  apply le_trans (edge _ (by decide : u ∉ F) (by decide : v ∉ F) (G:=G) ⟨by decide,by decide⟩)
  change ((fee s(u,v) : ℕ) : ℝ≥0∞) ≤ _
  rw [show fee s(u,v) = 1 by decide];simp
theorem fails : ¬Emulator G H (undirected W) 1 5 := by
  intro ok
  have m := (ok F (by decide) u v (by decide) (by decide)).2
  have h1 := nine.trans (m.trans (mul_le_mul' le_rfl one))
  norm_num at h1

end
end VFTEmulators.FullHop
