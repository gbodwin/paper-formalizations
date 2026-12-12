import OnlineReachabilityPreservers.DiamondReverse

/-! Forbidden competitors obtained by reversing one comparison. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [DecidableEq V] {rows : I → List V}
  {i j a b : I} {x y z w : V}

theorem diamond_last (free : HalfBridgeFree (Before rows) 6)
    (ij : i ≠ j) (ia : i ≠ a) (ib : i ≠ b) (ja : j ≠ a) (ab : a ≠ b)
    (xy : Before rows i x y) (yz : Before rows j y z)
    (xw : Before rows a x w) (wz : Before rows b w z) (xz : x ≠ z) (yw : y ≠ w)
    (turn : ExtendTurn rows 4 false i y x) (lt : b < j) : False := by
  obtain ⟨c,d,u,v,cd,hc,hd,hu,hv,yu,uv,vx⟩ := diamond_reverse turn j a b z w
  have xyne := listBefore_ne xy
  have yzne := listBefore_ne yz
  have xwne := listBefore_ne xw
  have wzne := listBefore_ne wz
  simp only [mem_insert,mem_singleton,not_or] at hc hd hu hv
  have uvne := listBefore_ne uv
  have vertices : Function.Injective (![y,u,v,x,w,z] : Fin 6 → V) := by
    apply List.nodup_ofFn.mp
    change [y,u,v,x,w,z].Nodup
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or]
    grind
  have arcs : Function.Injective (![c,d,i,a,b] : Fin 5 → I) := by
    apply List.nodup_ofFn.mp
    change [c,d,i,a,b].Nodup
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or]
    grind
  let B : Bridge (Before rows) 4 :=
    ⟨![y,u,v,x,w,z],![c,d,i,a,b],j,vertices,arcs,by
      intro l
      fin_cases l <;> simp <;> grind,yz,by
      intro l
      fin_cases l
      · exact yu
      · exact uv
      · exact vx
      · exact xw
      · exact wz
      ⟩
  exact free (by decide) B lt

end OnlineReachabilityPreservers.Detour
