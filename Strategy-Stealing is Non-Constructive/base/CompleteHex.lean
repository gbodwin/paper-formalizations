import Separate
import Stream
namespace Steal.Hex.Parity
variable {n : Nat}

theorem jump (x y i j : Cell n) (e : edge x y) (f : edge i j)
    (a : x ≠ i) (b : x ≠ j) (c : y ≠ i) (d : y ≠ j) :
    (hit x y i ^^ hit x y j) = (cap x i j ^^ cap y i j) := by
  by_cases g : row i = row j
  · exact horizontal x y i j e f a b c d g
  by_cases u : row i < row j
  · exact descending x y i j e f a b c d u
  have eq (z : Cell n) : cap z j i = cap z i j := by simp [cap,or_comm]
  have h := descending x y j i e (reverseEdge _ _ f) b a d c (by omega)
  rwa [eq,eq,Bool.xor_comm (hit _ _ j)] at h

theorem compose (a b c d e f : Bool) (p : (a ^^ b) = e) (q : (c ^^ d) = (e ^^ f)) :
    (a ^^ c ^^ (b ^^ d)) = f := by
  subst e
  cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> first | rfl | contradiction

theorem stone {red : Bool} {S : Hand (Cell n)} {x : Cell n} (h : Reach red S x) : S x := by
  cases h <;> assumption

/-- Each red path prefix defines a parity on the blue cells. The only
    possible variation along a blue edge comes from its current endpoint. -/
theorem potential {A : Hand (Cell n)} {x : Cell n} (p : Reach true A x) :
    ∃ m : Cell n → Bool,
      (∀ i, ¬ A i → start false i → m i = false) ∧
      (∀ i, ¬ A i → finish false i → m i = side x i) ∧
      ∀ i j, ¬ A i → ¬ A j → edge i j → (m i ^^ m j) = cap x i j := by
  induction p with
  | @first x s a =>
    refine ⟨initial x,?_,?_,?_⟩
    · intro i _ h
      simp [initial,row,col,coord,start] at *
      omega
    · intro i b h
      have ne : x ≠ i := fun e => b (e ▸ a)
      apply Bool.eq_iff_iff.mpr
      simp [initial,side,row,col,finish,coord,start,Prod.ext_iff,Fin.ext_iff] at *
      omega
    · intro i j b c f
      exact base _ _ _ s (fun e => b (e ▸ a)) (fun e => c (e ▸ a)) f
  | @step x y p e a ih =>
    obtain ⟨m,left,rightEnd,h⟩ := ih
    have ne (i : Cell n) (b : ¬ A i) : x ≠ i := fun u => b (u ▸ stone p)
    have ny (i : Cell n) (b : ¬ A i) : y ≠ i := fun u => b (u ▸ a)
    refine ⟨fun i => m i ^^ hit x y i,?_,?_,?_⟩
    · intro i b l
      dsimp only
      rw [left i b l]
      simp [start,coord] at l
      simp [hit,col,l]
    · intro i b r
      dsimp only
      rw [rightEnd i b r]
      exact right _ _ _ e (ne i b) (ny i b) r
    · intro i j b c f
      exact compose _ _ _ _ _ _ (h i j b c f)
        (jump x y i j e f (ne i b) (ne j c) (ny i b) (ny j c))

theorem disjoint (A : Hand (Cell n)) (r : Cross true A) :
    ¬ Cross false (fun i => ¬ A i) := by
  obtain ⟨x,finishRed,p⟩ := r
  obtain ⟨m,left,rightEnd,step⟩ := potential p
  have endcap (i j : Cell n) : cap x i j = false := by
    simp [coord,finish] at finishRed
    simp [cap,row]
    omega
  have zero (j : Cell n) (q : Reach false (fun i => ¬ A i) j) : m j = false := by
    induction q with
    | first a b => exact left _ b a
    | @step i j g f b ih =>
      have a := step i j (stone g) b f
      simpa [ih,endcap] using a
  rintro ⟨j,b,g⟩
  have a := rightEnd j (stone g) b
  rw [zero j g] at a
  simp [coord,finish] at finishRed
  simp [side,row] at a
  omega

theorem crossing : HexTheorem := by
  intro n pos S
  exact ⟨disjoint _,fun h => (existsCross n pos S).resolve_right h⟩
end Steal.Hex.Parity

namespace Steal
namespace Hex
theorem emptyBoard {n : Nat} (positive : 0 < n) :
    Force (Cross (n := n) true) (Cross false) true nil nil :=
  theorem11 Parity.crossing positive

theorem exactOpening {n : Nat} (positive : 0 < n) (Q : Board n) (x : Tile (Blank Q)) :
    Best (build Q).wins x ↔
      (decision Q ∧ x = Tile.r) ∨ (¬ decision Q ∧ x = Tile.b) :=
  uniqueToken Parity.crossing positive Q x
end Hex
namespace Code.Stream
theorem main15 (reisch : Reisch22) :
    (Hard SMMMove ∧ Storage.smmBits) ∧ (Hard General.problem ∧ General.Upper) :=
  theorem15 Hex.Parity.crossing reisch

theorem main18 (grier : Grier27) : Hard MPMove ∧ Storage.mpBits := theorem18 grier
end Code.Stream
end Steal
