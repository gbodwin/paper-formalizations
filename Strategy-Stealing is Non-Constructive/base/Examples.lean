import Hex
import Poset
namespace Steal

theorem relabel {X : Type} {R B : Goal X} {A C : Hand X} {t : Bool}
    (p : X → X) (inv : ∀ x, p (p x) = x)
    (rb : ∀ S, R S ↔ B (fun x => S (p x)))
    (br : ∀ S, B S ↔ R (fun x => S (p x)))
    (h : Force R B t A C) : Force B R t (fun x => A (p x)) (fun x => C (p x)) := by
  have e (S : Hand X) (i : X) :
      (fun x => put S i (p x)) = put (fun x => S (p x)) (p i) := by
    funext x
    have m : p x = i ↔ x = p i := by
      constructor
      · intro g; rw [← g,inv]
      · intro g; rw [g,inv]
    simp [put,m]
  induction h with
  | done a n => exact .done ((rb _).mp a) (fun h => n ((br _).mpr h))
  | @play A C i n f _ ih =>
    rw [e] at ih
    exact .play (fun g => n ((br _).mpr g)) (by simp only [Free,inv]; exact f) ih
  | @wait A C n live _ ih =>
    obtain ⟨i,f⟩ := live
    refine .wait (fun g => n ((br _).mpr g)) ⟨p i,by simp only [Free,inv]; exact f⟩ ?_
    intro j g
    have l := ih (p j) g
    rw [e,inv] at l
    exact l

namespace Hex
variable {n : Nat}
def tr (x : Cell n) : Cell n := (x.2,x.1)
theorem flipEdge (x y : Cell n) (h : edge x y = true) : edge (tr x) (tr y) = true := by
  simp [edge,tr] at *
  omega
theorem crossFlip (z : Bool) (S : Hand (Cell n)) (h : Cross z S) :
    Cross (!z) (fun x => S (tr x)) := by
  obtain ⟨x,f,w⟩ := h
  refine ⟨tr x,by cases z <;> exact f,?_⟩
  clear f
  induction w with
  | first a b => exact .first (by cases z <;> exact a) b
  | step _ e b ih => exact .step ih (flipEdge _ _ e) b

theorem theorem11 (hex : HexTheorem) (pos : 0 < n) :
    Force (Cross (n := n) true) (Cross false) true nil nil := by
  have d := hex n pos
  have s : Sep (nil : Hand (Cell n)) nil := fun _ h => False.elim h
  apply (determined _ (allCells n) (crossUp _) (crossUp _) d s).resolve_right
  intro g
  have f : Force (Cross (n := n) true) (Cross false) false nil nil := by
    apply relabel tr (fun _ => rfl) _ _ g
    · exact fun S => ⟨crossFlip false S,crossFlip true _⟩
    · exact fun S => ⟨crossFlip true S,crossFlip false _⟩
  exact (holdDefense (crossUp _) d).blocks g (.inl ⟨nil,fun _ h => h,s,f⟩)
end Hex

namespace Chomp
open Order
abbrev Square (m n : Nat) := Fin (m+1) × Fin (n+1)
def poison (m n : Nat) : Square m n := (Fin.last m,Fin.last n)
abbrev Safe (m n : Nat) := {x : Square m n // x ≠ poison m n}
def bar (m n : Nat) : Order (Safe m n) where
  le x y := (x.val.1.val ≤ y.val.1.val) && (x.val.2.val ≤ y.val.2.val)
  refl := by simp
  trans := by intro x y z; simp; omega
  antisymm := by
    intro x y
    simp
    intro a b c d
    exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
theorem coverBar (m n : Nat) : ∃ L : List (Safe m n), Covers L := by
  let L := (List.finRange (m+1)).flatMap fun x =>
    (List.finRange (n+1)).map fun y => (x,y)
  refine ⟨L.filterMap (fun x => if h : x ≠ poison m n then some ⟨x,h⟩ else none),?_⟩
  rintro ⟨⟨x,y⟩,h⟩
  exact List.mem_filterMap.mpr ⟨(x,y),List.mem_flatMap.mpr
    ⟨x,List.mem_finRange _,List.mem_map.mpr ⟨y,List.mem_finRange _,rfl⟩⟩,by simp [h]⟩

theorem singleton : Result (bar 0 0) full false := by
  apply Result.lose
  rintro ⟨⟨x,y⟩,ne⟩ _
  exact False.elim (ne (Prod.ext (Fin.ext (by simp [poison])) (Fin.ext (by simp [poison]))))

theorem theorem12 (m n : Nat) :
    Result (bar m n) full true ↔ 0 < m+n := by
  constructor
  · intro w
    by_cases z : 0 < m+n
    · exact z
    · have a : m = 0 := by omega
      have b : n = 0 := by omega
      subst m; subst n
      exact False.elim (unique w singleton)
  · intro h
    have ok : ((0,0) : Square m n) ≠ poison m n := by
      intro e
      have a := congrArg (fun x : Square m n => x.1.val) e
      have b := congrArg (fun x : Square m n => x.2.val) e
      simp [poison] at a b
      omega
    obtain ⟨L,c⟩ := coverBar m n
    obtain ⟨x,w⟩ := minimumWins L c (bar m n) ⟨(0,0),ok⟩ (by simp [bar])
    exact .win (x := x) trivial w
end Chomp
end Steal
