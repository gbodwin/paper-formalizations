import OnlineReachabilityPreservers.ArcFrozen
import OnlineReachabilityPreservers.DetourTerminal

/-! The auxiliary steps of a reverse route land at inactive vertices.
A final step on the first row is allowed. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Beacon
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {rows : I → List V}
  {i j : I} {x y z w : V} {f : I → Fin 2} {g : V → Fin 2} {h : ℕ}

def Return (rows : I → List V) (f : I → Fin 2) (g : V → Fin 2) (h : ℕ)
    (i : I) (x y : V) :=
  ∃ t a, (t = x ∨ Before rows i t x) ∧ Guarded rows (fun _ v => g v = 0) y t a ∧
    a.Nodup ∧ a.length ≤ h ∧ (∀ b ∈ a, f b = 0)

theorem Return.inward (r : Return rows f g h i x y) (xw : Before rows i x w) :
    Return rows f g h i w y := by
  obtain ⟨t,a,step,rest⟩ := r
  refine ⟨t,a,.inr ?_,rest⟩
  rcases step with rfl|tx
  · exact xw
  exact ⟨tx.1,xw.2.1,lt_trans tx.2.2 xw.2.2⟩

theorem back [LinearOrder I] (rev : Return rows f g h i x y)
    (live : f i = 1) (ij : i < j) (on : g z = 1) :
    ∃ l, Guarded rows (fun b v => v = z → b < j) y x l ∧ l.Nodup ∧
      l.length ≤ h+1 ∧ ∀ b ∈ l, b = i ∨ f b = 0 := by
  obtain ⟨t,a,step,ret,nd,short,dead⟩ := rev
  have path : Guarded rows (fun b v => v = z → b < j) y t a :=
    ret.mono (fun {_ _ _} s => s) (by intro b v off eq; subst v; omega)
  rcases step with rfl|tx
  · exact ⟨a,path,nd,by omega,fun b hit => .inr (dead b hit)⟩
  have out : i ∉ a := fun hit => by have := dead i hit; omega
  refine ⟨a++[i],path.append (.cons ⟨tx,fun _ => ij⟩ (.nil _)),
    List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨out,nd⟩),by
      rw [List.length_append,List.length_singleton]; omega,?_⟩
  intro b hit
  simp only [List.mem_append,List.mem_singleton] at hit
  exact hit.symm.imp_right (dead b)

end OnlineReachabilityPreservers.Detour.Beacon
