import VFTEmulators.HopGraph
namespace VFTEmulators.FullHop
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000
open Pt

open Length
variable {d : ℕ} (hd : 1 < d)
def selected : Length.Tape Pt d 3 := fun j key =>
  if key.1 = s(z,c) ∧ key.2.toList = [b,z,c] then ⟨0,pow_pos (by omega) _⟩
  else if h1 : 1 < d^j.val then ⟨1,h1⟩ else ⟨0,pow_pos (by omega) _⟩
def coins := Length.full (show 0 < d by omega) (selected hd)
theorem picked : (coins hd s(z,c) [b,z,c]).val = 0 := by
  simp [coins,Length.full,selected]
theorem only {e : E} {p : List Pt} (lo : 3 ≤ p.length) (hi : p.length ≤ 4)
    (win : (coins hd e p).val = 0) : e = s(z,c) ∧ p = [b,z,c] := by
  have a1 : 1 < d^(p.length-2) := by
    have h1 := Nat.pow_le_pow_right (by omega : 0 < d) (show 1 ≤ p.length-2 by omega)
    rw [pow_one] at h1;omega
  have range : 2 ≤ p.length ∧ p.length-2 < 3 := by omega
  by_contra bad
  simp [coins,Length.full,range,selected,bad,a1] at win

def extra (e : E) : Net := if e = s(z,c) then {s(b,c)} else ∅
theorem upper {B : ℕ} (l : L) (x y : Pt) {e : E}
    (m : e ∈ paths B 3 d (coins hd) l x y ∅) :
    e ∈ insert s(x,y) (extra s(x,y)) := by
  obtain ⟨⟨i,j⟩,m1,rfl⟩ := mem_image.mp m
  obtain ⟨_,_,p,g,win⟩ := mem_filter.mp m1
  change s(i,j) ∈ _
  rcases Gadget.casesList g with eq|⟨q,rfl,_,_⟩
  · exact mem_insert.mpr (.inl eq)
  have lq : 3 ≤ (Gadget.word q).length := by rcases q with ⟨_,_,_,_|_⟩ <;> simp [Gadget.word]
  obtain ⟨e1,p1⟩ := only hd lq g.2.2.1 win
  have hl := g.1
  have hr := g.2.1
  rw [p1] at hl hr
  simp at hl hr
  simp [e1,extra,← hl,← hr]

end
end VFTEmulators.FullHop
