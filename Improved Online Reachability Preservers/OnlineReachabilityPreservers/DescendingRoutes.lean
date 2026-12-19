import OnlineReachabilityPreservers.ShoreTailRoom
import OnlineReachabilityPreservers.DiamondFirst

/-! For a two-step route ending on an earlier path, a robust second
comparison suffices. The first step need not stay in a block. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset Detour HalfCrossing Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {src : Family n p} {i j a b : Fin p} {x y z w : Fin n}

/-- Reverse the second step and append it to the shortcut. Its last
label j precedes the proposed river i. -/
theorem descending_no_direct (free : HalfBridgeFree (Before src) 6) (one : Unique src)
    (ji : j < i) (xy : Before src i x y) (yz : StrongStep src j y z)
    (directStep : Before src a x z) : False := by
  obtain ⟨c,d,u,v,cd,hc,hd,hu,hv,zu,uv,vy⟩ := diamond_reverse yz.2 i a a x x
  have ai : a ≠ i := by
    rintro rfl
    exact listBefore_ne yz.1 (one ji.ne yz.1.1 xy.2.1 yz.1.2.1 directStep.2.1)
  have aj : a ≠ j := by
    rintro rfl
    exact listBefore_ne xy (one ji.ne directStep.1 xy.1 yz.1.1 xy.2.1)
  have ij := ji.ne'
  have xy' := listBefore_ne xy
  have yz' := listBefore_ne yz.1
  have xz' := listBefore_ne directStep
  have uv' := listBefore_ne uv
  simp only [mem_insert,mem_singleton,not_or] at hc hd hu hv
  have vertices : Function.Injective (![x,z,u,v,y] : Fin 5 → Fin n) := by
    apply List.nodup_ofFn.mp
    change [x,z,u,v,y].Nodup
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or]
    grind
  have arcs : Function.Injective (![a,c,d,j] : Fin 4 → Fin p) := by
    apply List.nodup_ofFn.mp
    change [a,c,d,j].Nodup
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or]
    grind
  let B : Bridge (Before src) 3 :=
    ⟨![x,z,u,v,y],![a,c,d,j],i,vertices,arcs,by
      intro l
      fin_cases l <;> simp <;> grind,xy,by
      intro l
      fin_cases l
      · exact directStep
      · exact zu
      · exact uv
      · exact vy⟩
  exact free (by decide) B ji

/-- The ordered endpoints determine the middle of every descending route
whose second step has a robust return, even for repeated first or last labels. -/
theorem descending_middle (free : HalfBridgeFree (Before src) 6) (one : Unique src)
    (ji : j < i) (ba : b < a) (xy : Before src i x y) (yz : StrongStep src j y z)
    (xw : Before src a x w) (wz : StrongStep src b w z) : y = w := by
  by_contra ne
  have xz : x ≠ z := by
    rintro rfl
    exact listBefore_ne xy (one ji.ne yz.1.2.1 xy.1 yz.1.1 xy.2.1)
  have ib : i ≠ b := by
    rintro rfl
    exact listBefore_ne xw (one ba.ne xy.1 xw.1 wz.1.1 xw.2.1)
  have ja : j ≠ a := by
    rintro rfl
    exact listBefore_ne xy (one ji.ne xw.1 xy.1 yz.1.1 xy.2.1)
  by_cases ia : i = a
  · subst a
    rcases listBefore_total (paths:=src) (i:=i) xy.2.1 xw.2.1 ne with h|h
    · exact descending_no_direct free one ba h wz yz.1
    · exact descending_no_direct free one ji h yz wz.1
  by_cases jb : j = b
  · subst b
    rcases listBefore_total (paths:=src) (i:=j) yz.1.1 wz.1.1 ne with h|h
    · exact free (by decide) (threeListBridge ji.ne' (Ne.symm ia) ba.ne' xy h xw) ba
    · exact free (by decide) (threeListBridge ba.ne' ia ji.ne' xw h xy) ji
  exact diamond_first free ia ib ja jb ba.ne' xy yz.1 xw wz.1 xz ne yz.2 ji

end OnlineReachabilityPreservers.Shore
