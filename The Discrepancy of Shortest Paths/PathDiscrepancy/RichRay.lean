import PathDiscrepancy.SquareRows

namespace PathDiscrepancy.Square
open Finset
variable {p : Site} {N H r : ℕ} {l : Tag}

def backStep (N : ℕ) (l : Tag) (p : Site) (j : ℕ) : Site :=
  (p.1-l.1.1*j, flip N l.2.1 (flip N l.2.1 p.2-l.1.2*j))

theorem back (hp : p ∈ row N l) (j : ℕ)
    (x : l.1.1*j ≤ p.1) (y : l.1.2*j ≤ flip N l.2.1 p.2) :
    backStep N l p j ∈ row N l := by
  obtain ⟨u,v⟩ := coords.mp (in_row.mp hp).1
  have t := (Nat.sub_le (flip N l.2.1 p.2) (l.1.2*j)).trans_lt ((flip_ok l.2.1 v).1)
  refine in_row.mpr ⟨coords.mpr ⟨(Nat.sub_le _ _).trans_lt u,(flip_ok l.2.1 t).1⟩,?_⟩
  rw [← (in_row.mp hp).2]
  simp only [mark,backStep,(flip_ok l.2.1 t).2,Int.natCast_sub x,Int.natCast_sub y]
  push_cast
  ring

theorem ray (hp : p ∈ row N l) (a : 0 < l.1.1) (x : l.1.1 ≤ H) (y : l.1.2 ≤ H)
    (space : (p.1 + H*(r-1) < N ∧ flip N l.2.1 p.2 + H*(r-1) < N) ∨
      (H*(r-1) ≤ p.1 ∧ H*(r-1) ≤ flip N l.2.1 p.2)) : r ≤ (row N l).card := by
  have cap (i : ℕ) (hi : i ∈ range r) :
      l.1.1*i ≤ H*(r-1) ∧ l.1.2*i ≤ H*(r-1) := by
    have le := Nat.le_sub_one_of_lt (mem_range.mp hi)
    exact ⟨Nat.mul_le_mul x le,Nat.mul_le_mul y le⟩
  rcases space with ⟨u,v⟩|⟨u,v⟩
  · have sub : (range r).image (atStep N l p) ⊆ row N l := by
      intro q hq
      obtain ⟨i,m,rfl⟩ := mem_image.mp hq
      obtain ⟨h,k⟩ := cap i m
      exact fill hp i ((Nat.add_le_add_left h _).trans_lt u) ((Nat.add_le_add_left k _).trans_lt v)
    have inj : Function.Injective (atStep N l p) := fun _ _ e =>
      Nat.eq_of_mul_eq_mul_left a (Nat.add_left_cancel (congrArg Prod.fst e))
    exact (by rw [card_image_of_injective _ inj,card_range] : r ≤
      ((range r).image (atStep N l p)).card).trans (card_le_card sub)
  have sub : (range r).image (backStep N l p) ⊆ row N l := by
    intro q hq
    obtain ⟨i,m,rfl⟩ := mem_image.mp hq
    obtain ⟨h,k⟩ := cap i m
    exact back hp i (h.trans u) (k.trans v)
  have inj : Set.InjOn (backStep N l p) (↑(range r) : Set ℕ) := by
    intro i hi j hj e
    have b := (cap i hi).1.trans u
    have c := (cap j hj).1.trans u
    have eq : p.1-l.1.1*i = p.1-l.1.1*j := congrArg Prod.fst e
    exact Nat.eq_of_mul_eq_mul_left a (by omega)
  exact (by rw [card_image_of_injOn inj,card_range] : r ≤
    ((range r).image (backStep N l p)).card).trans (card_le_card sub)

def line (N : ℕ) (d : Site) (s : Bool) (p : Site) : Tag := (d,s,mark N d s p)

theorem rich {d : Site} (hp : p ∈ sites N) (a : 0 < d.1) (x : d.1 ≤ H) (y : d.2 ≤ H)
    (room : 2*H*(r-1) < N) : ∃ s, r ≤ (row N (line N d s p)).card := by
  obtain ⟨i,j⟩ := coords.mp hp
  rw [mul_assoc] at room
  have put (s : Bool) : p ∈ row N (line N d s p) := in_row.mpr ⟨hp,rfl⟩
  by_cases first : p.1 + H*(r-1) < N
  · by_cases other : p.2 + H*(r-1) < N
    · exact ⟨false,ray (put false) a x y (.inl ⟨first,other⟩)⟩
    exact ⟨true,ray (put true) a x y (.inl ⟨first,by simp [line,flip]; omega⟩)⟩
  by_cases other : H*(r-1) ≤ p.2
  · exact ⟨false,ray (put false) a x y (.inr ⟨by omega,other⟩)⟩
  exact ⟨true,ray (put true) a x y (.inr ⟨by omega,by simp [line,flip]; omega⟩)⟩

end PathDiscrepancy.Square
