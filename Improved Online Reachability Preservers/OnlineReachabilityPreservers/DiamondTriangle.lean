import OnlineReachabilityPreservers.DiamondReverse

/-! Forbidden competitors obtained by reversing one comparison. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [DecidableEq V] {rows : I → List V}
  {i j a b : I} {x y z w : V}

theorem no_forward_triangle (free : HalfBridgeFree (Before rows) 6)
    (ij : i ≠ j) (ai : a ≠ i) (aj : a ≠ j)
    (xy : Before rows i x y) (yz : Before rows j y z) (xz : Before rows a x z)
    (turn : ExtendTurn rows 4 false i y w) (start : w = x ∨ Before rows i w x) : False := by
  have lt : a < j := lt_of_le_of_ne (le_of_not_gt fun l =>
    free (by decide) (threeListBridge ij ai aj xy yz xz) l) aj
  obtain ⟨c,d,u,v,cd,hc,hd,hu,hv,yu,uv,vw⟩ := diamond_reverse turn j a a x z
  have vx : Before rows i v x := by
    rcases start with rfl|wx
    · exact vw
    exact ⟨vw.1,wx.2.1,lt_trans vw.2.2 wx.2.2⟩
  have yx := listBefore_ne xy
  have zy := listBefore_ne yz
  have xz' := listBefore_ne xz
  simp only [mem_insert,mem_singleton,not_or] at hc hd hu hv
  have uvne := listBefore_ne uv
  have vertices : Function.Injective (![y,u,v,x,z] : Fin 5 → V) := by
    apply List.nodup_ofFn.mp
    change [y,u,v,x,z].Nodup
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or]
    grind
  have arcs : Function.Injective (![c,d,i,a] : Fin 4 → I) := by
    apply List.nodup_ofFn.mp
    change [c,d,i,a].Nodup
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or]
    grind
  let B : Bridge (Before rows) 3 :=
    ⟨![y,u,v,x,z],![c,d,i,a],j,vertices,arcs,by
      intro l
      fin_cases l <;> simp <;> grind,yz,by
      intro l
      fin_cases l
      · exact yu
      · exact uv
      · exact vx
      · exact xz
      ⟩
  exact free (by decide) B lt

end OnlineReachabilityPreservers.Detour
