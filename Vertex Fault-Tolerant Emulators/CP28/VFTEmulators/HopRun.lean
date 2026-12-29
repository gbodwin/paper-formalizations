import VFTEmulators.HopUpdate
import VFTEmulators.HopSearch
namespace VFTEmulators.FullHop
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000
open Pt

variable {d B : ℕ} (hd : 1 < d) (bound : 4 < B)
include bound
theorem firstEight : pre.foldl (step B (coins hd)) ([],∅) = (initial,H) := by
  obtain ⟨ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7⟩ := earlier
  rw [← start]
  unfold pre
  simp only [List.foldl_cons,List.foldl_nil]
  rw [forward hd bound (before 0) u a ok0 (by intro e;exfalso;exact (by decide : s(u,a) ≠ s(z,c)) e),
    show target (before 0) (u,a) = before 1 by decide]
  rw [forward hd bound (before 1) a b ok1 (by intro e;exfalso;exact (by decide : s(a,b) ≠ s(z,c)) e),
    show target (before 1) (a,b) = before 2 by decide]
  rw [forward hd bound (before 2) b z ok2 (by intro e;exfalso;exact (by decide : s(b,z) ≠ s(z,c)) e),
    show target (before 2) (b,z) = before 3 by decide]
  rw [forward hd bound (before 3) z c ok3 (by intro _;decide),
    show target (before 3) (z,c) = before 4 by decide]
  rw [forward hd bound (before 4) c h ok4 (by intro e;exfalso;exact (by decide : s(c,h) ≠ s(z,c)) e),
    show target (before 4) (c,h) = before 5 by decide]
  rw [forward hd bound (before 5) h v ok5 (by intro e;exfalso;exact (by decide : s(h,v) ≠ s(z,c)) e),
    show target (before 5) (h,v) = before 6 by decide]
  rw [forward hd bound (before 6) u z ok6 (by intro e;exfalso;exact (by decide : s(u,z) ≠ s(z,c)) e),
    show target (before 6) (u,z) = before 7 by decide]
  rw [forward hd bound (before 7) z v ok7 (by intro e;exfalso;exact (by decide : s(z,v) ≠ s(z,c)) e),
    show target (before 7) (z,v) = before 8 by decide]
  exact finish
theorem result : order.foldl (step B (coins hd)) ([],∅) = (initial,H) := by
  rw [order,List.foldl_append,firstEight hd bound]
  simp only [List.foldl_cons,List.foldl_nil]
  have a1 : step B (coins hd) (initial,H) (u,v) = (initial,H) := by
    simp only [step,noUV,Bool.false_eq_true,ite_false]
  rw [a1]
  simp only [step,noBC,Bool.false_eq_true,ite_false]

end
end VFTEmulators.FullHop
