import OnlineReachabilityPreservers.TwinDifferent
import OnlineReachabilityPreservers.TwinSelect

/-! The earlier path determines the common marker. Each record tests its
own return arrivals against the successors on its second path. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Twin
open Finset Ledger
local notation "Before" => SourceAudit.BeforeIn
variable {p h : ℕ} {V : Type*} [DecidableEq V] {rows kept : Fin p → List V}
  {i j c : Fin p} {x y z : V} {B : Finset (Fin p)} {S : Finset V}

def flag (S : Finset V) (v : V) : Fin 2 := if v ∈ S then 0 else 1
def gate (rows : Fin p → List V) (c : Fin p) (v : V) : Fin 2 := if v ∈ rows c then 0 else 1

theorem record (xy : Before kept i x y) (yz : Before kept j y z)
    (ij : i < j) (clear : Arc.Clear kept i j y)
    (cj : c < j) (ci : c ≠ i) (on : z ∈ rows c) (ext : Arc.Clear rows c j z)
    (absent : y ∉ rows c) (mid : y ∉ S) (last : z ∉ S)
    {l} (rev : Guarded kept (fun _ u => u ∈ S) y x l) (nd : l.Nodup)
    (len : l.length ≤ h) (sub : ∀ r ∈ l, r ∈ B)
    {f} (see : See f {i,j,c} B) :
    Harbor.Record rows kept f (flag S) (gate rows c) h i j c x y z := by
  have path : Guarded kept (fun _ u => flag S u = 0) y x l :=
    rev.mono (fun _ _ _ s => s) (fun _ _ m => by simp [flag,m])
  have off (r) (m : r ∈ l) : f r = 0 := see.2 _ (sub r m)
  exact ⟨⟨xy,yz,ij,clear,see.1 _ (by simp),see.1 _ (by simp),by simp [flag,mid],
    by simp [flag,last],x,l,.inl rfl,path,nd,len,off⟩,
    ⟨l,path,nd,len,off⟩,cj,ci,on,ext,see.1 _ (by simp),by simp [gate,absent],by simp [gate,on]⟩

end OnlineReachabilityPreservers.Detour.Twin
