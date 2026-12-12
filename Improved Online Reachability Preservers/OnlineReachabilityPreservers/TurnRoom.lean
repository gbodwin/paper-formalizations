import OnlineReachabilityPreservers.TurnSix

/-! Row lengths forced by extensions on both sides. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {rows : I → List V} {t : ℕ}

theorem BothTurns.room {i : I} {x y : V}
    (turn : BothTurns rows t i x y) :
    t < (rows i).idxOf x ∧ (rows i).idxOf y + t + 1 < (rows i).length := by
  classical
  constructor
  · by_contra! low
    let G := ((rows i).take ((rows i).idxOf x)).toFinset
    have small : G.card ≤ t :=
      (List.toFinset_card_le _).trans (by rw [List.length_take]; omega)
    obtain ⟨_,_,_,w,_,_,_,_,_,_,off,_,_,last⟩ := turn.1 ∅ G (by simp) small
    have step : Before rows i w x := last
    exact off (List.mem_toFinset.mpr ((List.mem_take_iff_idxOf_lt step.1).mpr step.2.2))
  · by_contra! low
    let start := (rows i).idxOf y + 1
    let G := ((rows i).drop start).toFinset
    have small : G.card ≤ t :=
      (List.toFinset_card_le _).trans (by rw [List.length_drop]; unfold start; omega)
    obtain ⟨_,_,_,w,_,_,_,_,_,_,off,_,_,last⟩ := turn.2 ∅ G (by simp) small
    have step : Before rows i y w := last
    have hi := List.idxOf_lt_length_iff.mpr step.2.1
    have lo : start ≤ (rows i).idxOf w := step.2.2
    apply off
    apply List.mem_toFinset.mpr
    refine List.mem_iff_getElem.mpr ⟨(rows i).idxOf w - start,by rw [List.length_drop]; omega,?_⟩
    rw [List.getElem_drop]
    simp only [Nat.add_sub_of_le lo,List.getElem_idxOf hi]

theorem BothTurns.length {i : I} {x y : V} (edge : Before rows i x y)
    (turn : BothTurns rows t i x y) : 2*t+4 ≤ (rows i).length := by
  obtain ⟨left,right⟩ := turn.room
  have := edge.2.2
  omega

theorem fewTurns_of_short_row [DecidableEq I] (e : ℕ)
    (short : ∀ ⦃i j k x y z⦄, i ≠ j → i ≠ k → j ≠ k →
      Before rows i x y → Before rows j y z → Before rows k z x →
      (rows i).length < 2*t+4 ∨ (rows j).length < 2*t+4 ∨ (rows k).length < 2*t+4) :
    FewTurns rows t e := by
  rintro ⟨C,good,_⟩
  obtain ⟨i,j,k,x,y,z,ij,ik,jk,xy,yz,zx,a,b,c,_⟩ := good 0
  rcases short ij ik jk xy yz zx with h|h|h
  · exact h.not_ge (a.length xy)
  · exact h.not_ge (b.length yz)
  exact h.not_ge (c.length zx)

end OnlineReachabilityPreservers.Detour
