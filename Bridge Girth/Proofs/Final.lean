import Ranking
set_option autoImplicit false
namespace Bridge.Clean

/-- Example of the constant-loss reduction in both modes. -/
theorem quarterDrop (o : Bool) (n p k T : Nat) (opt : Maximum o n p k T) (pos : 0 < T)
    (drop : ∀ q U, q*4 < p → Feasible o n q k U → 4*U + T ≤ 4*T) :
    Result o n p k T 160 :=
  ofGrowth o n p k 4 4 5 T opt pos (by decide) (by decide) (by decide) drop

/-- Every extremal triple has a regular witness or a smaller path budget
carrying more than three quarters of the original mass. -/
theorem alternative (o : Bool) (n p k : Nat) (hn : 0 < n) (hp : 0 < p) :
    ∃ T, Maximum o n p k T ∧ (Result o n p k T 160 ∨
      ∃ q U, q*4 < p ∧ Maximum o n q k U ∧ 4*T < 4*U + T) := by
  obtain ⟨T,le,opt⟩ := maximumExists o n p k hn
  refine ⟨T,opt,?_⟩
  by_cases drop : Drop o n p k T 4 4
  · exact .inl (quarterDrop o n p k T opt (by omega) drop)
  right
  apply Classical.byContradiction
  intro neg
  apply drop
  intro q U size feas
  obtain ⟨W,_,best⟩ := maximumExists o n q k hn
  have bound := best.2 U feas
  exact Nat.le_of_not_lt (fun bad => neg ⟨q,W,size,best,by omega⟩)

end Bridge.Clean
