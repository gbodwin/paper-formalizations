import Rigidity
set_option autoImplicit false
namespace Bridge.Clean.Hop.Cone
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m L H i j c : Nat} {r q a : P} {x y z : V}
variable {U : P × V → Int} {B : P × V → Nat} {G : Graph V} {l d : Nat}

theorem onArc (D : Data E s ps vs) (w : Wins E ps U) (e : NextEdge E q x y) :
    (price (shift U vs) q x y : Int) = rise U q x y := by
  have p := (w e).1
  obtain ⟨a,b⟩ := D.sys.support e.1
  rw [shiftRise U (show x ∈ vs from D.col _ a) (show y ∈ vs from D.col _ b)] at p ⊢
  unfold price; omega

theorem recode (D : Data E s ps vs) (w : Wins E ps U)
    (t : Trip (priced E (shift U vs)) x y c m) : Trip (network E U) x y c m := by
  induction t with
  | stay => exact .stay _
  | go h _ ih =>
    obtain ⟨q,g,rfl⟩ := h
    exact .go ⟨q,g,onArc D w g⟩ ih

theorem realizes (D : Data E s ps vs) (w : Wins E ps U) : Realizes E (shift U vs) := by
  have up := (sufficient D w 0).1
  refine ⟨up,?_⟩
  intro r q x z y d m e h path le
  by_cases eq : q=r
  · exact eq
  have mr : r ∈ ps := D.row _ (D.sys.support e).1
  have first := (w h).2 r mr (Ne.symm eq)
  have last := (accumulate (S := []) D (fun _ _ _ => control D w mr) (recode D w path)).1
  rw [← onArc D w h] at first
  obtain ⟨a,b⟩ := D.sys.support e
  have gain := shiftRise (r := r) U (show x ∈ vs from D.col _ a) (show y ∈ vs from D.col _ b)
  have inc' := orderedCost D up e (k := ix E s r y) (by omega)
  unfold rise at first last gain
  unfold price at first le
  omega

theorem characterization (D : Data E s ps vs) :
    (∃ B, Realizes E B) ↔ ¬ Blocked E ps vs := by
  constructor
  · rintro ⟨B,b⟩
    exact (exactTest D).mp ⟨B,necessary D b _⟩
  intro h
  obtain ⟨_,w⟩ := (alternative D).mpr h
  exact ⟨_,realizes D w⟩

theorem eitherWay (D : Data E s ps vs) (eh : EH vs.length p H) :
    Blocked E ps vs ∨ ((∃ B, Realizes E B) ∧ s.length ≤ (H+1)*(p+ps.length)) := by
  by_cases b : Blocked E ps vs
  · exact .inl b
  exact .inr ⟨(characterization D).mpr b,linearHop D b eh⟩

end Bridge.Clean.Hop.Cone
