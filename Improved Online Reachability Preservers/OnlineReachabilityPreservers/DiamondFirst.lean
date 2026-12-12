import OnlineReachabilityPreservers.DiamondReverse

/-! Forbidden competitors obtained by reversing one comparison. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [DecidableEq V] {rows : I → List V}
  {i j a b : I} {x y z w : V}

theorem diamond_first (free : HalfBridgeFree (Before rows) 6)
    (ia : i ≠ a) (ib : i ≠ b) (ja : j ≠ a) (jb : j ≠ b) (ab : a ≠ b)
    (xy : Before rows i x y) (yz : Before rows j y z)
    (xw : Before rows a x w) (wz : Before rows b w z) (xz : x ≠ z) (yw : y ≠ w)
    (turn : ExtendTurn rows 4 false j z y) (lt : j < i) : False := by
  obtain ⟨c,d,u,v,cd,hc,hd,hu,hv,zu,uv,vy⟩ := diamond_reverse turn i a b x w
  have xyne := listBefore_ne xy
  have yzne := listBefore_ne yz
  have xwne := listBefore_ne xw
  have wzne := listBefore_ne wz
  simp only [mem_insert,mem_singleton,not_or] at hc hd hu hv
  have uvne := listBefore_ne uv
  have vertices : Function.Injective (![x,w,z,u,v,y] : Fin 6 → V) := by
    apply List.nodup_ofFn.mp
    change [x,w,z,u,v,y].Nodup
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or]
    grind
  have arcs : Function.Injective (![a,b,c,d,j] : Fin 5 → I) := by
    apply List.nodup_ofFn.mp
    change [a,b,c,d,j].Nodup
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or]
    grind
  let B : Bridge (Before rows) 4 :=
    ⟨![x,w,z,u,v,y],![a,b,c,d,j],i,vertices,arcs,by
      intro l
      fin_cases l <;> simp <;> grind,xy,by
      intro l
      fin_cases l
      · exact xw
      · exact wz
      · exact zu
      · exact uv
      · exact vy
      ⟩
  exact free (by decide) B lt

end OnlineReachabilityPreservers.Detour
