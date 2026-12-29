import VFTEmulators.BernLaw
namespace VFTEmulators.Bern
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000

structure Shape where
  f : ℕ
  t : ℕ
  pad : ℕ
def Shape.d (s : Shape) := s.f + s.t
abbrev Pt (s : Shape) := (Bool × Option (Fin s.t)) ⊕ (Fin s.f ⊕ Fin s.pad)
theorem order (s : Shape) : Fintype.card (Pt s) = 2*(s.t+1)+(s.f+s.pad) := by
  simp [Pt]

variable {s : Shape}
local notation "V" => Pt s

def core (i : Bool) : V := .inl (i,none)
def leaf (i : Bool) (k : Fin s.t) : V := .inl (i,some k)
def shared (j : Fin s.f) : V := .inr (.inl j)
def faults (s : Shape) := univ.image (@shared s)
def tails (s : Shape) (i : Bool) := univ.image (@leaf s i)
def side (s : Shape) (i : Bool) := insert (core i) (tails s i)
def kept : V → Finset V
  | .inl (i,none) => faults s ∪ tails s i
  | .inl (i,some _) => {core i}
  | .inr (.inl _) => {core false,core true}
  | .inr (.inr _) => ∅
def actual : V → Finset V
  | .inl (i,none) => insert (core (!i)) (kept (core i))
  | v => kept v
def graph (s : Shape) := (univ.filter fun p : Pt s × Pt s => p.2 ∈ actual p.1).image fun p => s(p.1,p.2)
theorem symm (x y : V) : y ∈ actual x ↔ x ∈ actual y := by
  rcases x with ⟨i,_|k⟩|⟨j|l⟩ <;> rcases y with ⟨m,_|n⟩|⟨a|p⟩ <;>
    simp [actual,kept,core,leaf,faults,shared,tails]
  cases i <;> cases m <;> decide
theorem irreflexive (x : V) : x ∉ actual x := by
  rcases x with ⟨i,_|k⟩|⟨j|l⟩ <;>
    simp [actual,kept,core,leaf,faults,shared,tails]
theorem mem (x y : V) : s(x,y) ∈ graph s ↔ y ∈ actual x := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,m,eq⟩ := mem_image.mp h
    have a : j ∈ actual i := (mem_filter.mp m).2
    change s(i,j) = s(x,y) at eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    exact a
    exact (symm ..).mp a
  intro m
  exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,m⟩,rfl⟩
theorem simple (x y : V) (h : s(x,y) ∈ graph s) : x ≠ y := by
  rintro rfl; exact irreflexive _ ((mem ..).mp h)
theorem neighborhood (x : V) : nbr (graph s) x = actual x := by
  ext y;rw [mem_nbr,Adj,and_iff_right_of_imp (simple x y),mem]

end
end VFTEmulators.Bern
