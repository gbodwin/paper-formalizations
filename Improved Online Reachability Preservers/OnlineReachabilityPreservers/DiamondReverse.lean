import OnlineReachabilityPreservers.TurnRoom

/-! A robust directed comparison has a three-step route in reverse
whose final step is on the original row. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq I] [DecidableEq V] {rows : I → List V}
  {i j a b : I} {x y z w : V}

private theorem small {α : Type*} [DecidableEq α] (p q r s : α) :
    ({p,q,r,s} : Finset α).card ≤ 4 :=
  (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
    (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))))

theorem diamond_reverse (step : ExtendTurn rows 4 false i y x) (j a b : I) (z w : V) :
    ∃ c d u v, c ≠ d ∧ c ∉ ({i,j,a,b} : Finset I) ∧ d ∉ ({i,j,a,b} : Finset I) ∧
      u ∉ ({x,y,z,w} : Finset V) ∧ v ∉ ({x,y,z,w} : Finset V) ∧
      Before rows c y u ∧ Before rows d u v ∧ Before rows i v x := by
  obtain ⟨c,d,u,v,cd,_,_,hc,hd,hu,hv,cu,dv,ix⟩ :=
    step {i,j,a,b} {x,y,z,w} (small ..) (small ..)
  exact ⟨c,d,u,v,cd,hc,hd,hu,hv,cu,dv,ix⟩

end OnlineReachabilityPreservers.Detour
