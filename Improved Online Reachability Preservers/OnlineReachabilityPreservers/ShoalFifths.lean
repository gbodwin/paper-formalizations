import OnlineReachabilityPreservers.SeatExact

/-! A functional digraph without loops, opposite pairs or directed
triangles admits an independent set on two fifths of its vertices.
The cost of a ring is largest, proportionally, at length five. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shoal
open Finset
variable {I : Type*} {r : I → I → Prop} {s : Finset I} {k : ℕ}

structure Long (r : I → I → Prop) : Prop where
  one : ∀ i, ¬r i i
  two : ∀ {i j}, r i j → ¬r j i
  three : ∀ {i j k}, r i j → r j k → ¬r k i

theorem four (h : Long r) (c : Seat.Closed r s) : 4 ≤ s.card := by
  classical
  obtain ⟨x,hx⟩ := c.1
  obtain ⟨y,hy,yx⟩ := c.2 x hx
  obtain ⟨z,hz,zy⟩ := c.2 y hy
  obtain ⟨w,hw,wz⟩ := c.2 z hz
  have a : w ≠ z := by rintro rfl; exact h.one _ wz
  have b : w ≠ y := by rintro rfl; exact h.two wz zy
  have d : w ≠ x := by rintro rfl; exact h.three wz zy yx
  have e : z ≠ y := by rintro rfl; exact h.one _ zy
  have f : z ≠ x := by rintro rfl; exact h.two zy yx
  have g : y ≠ x := by rintro rfl; exact h.one _ yx
  have sub : ({w,z,y,x} : Finset I) ⊆ s := by simp [insert_subset_iff,hw,hz,hy,hx]
  have size : ({w,z,y,x} : Finset I).card = 4 := by simp [a,b,d,e,f,g]
  exact size.symm.trans_le (card_le_card sub)

theorem saving [DecidableEq I] (h : Long r) (pack : Seat.Pack r s k) :
    5*k ≤ 3*s.card := by
  induction pack with
  | stop => simp
  | @step s c k sub tile _ ih =>
    have count : c.card = 2 ∨ 4 ≤ c.card := by
      rcases tile with ⟨i,j,ne,_,rfl⟩|ring
      · left; simp [ne]
      exact Or.inr (four h ring.1)
    rw [card_sdiff_of_subset sub] at ih
    have := card_le_card sub
    omega

theorem fifths (s : Finset I) (f : Seat.Single r s) (h : Long r) :
    ∃ u ⊆ s, Seat.Free r u ∧ 2*s.card ≤ 5*u.card := by
  classical
  obtain ⟨u,sub,ok,k,pack,e⟩ := Seat.exact_cost s f (fun i _ => h.one i)
  have := saving h pack
  exact ⟨u,sub,ok,by omega⟩

end OnlineReachabilityPreservers.Shoal
