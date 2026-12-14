import OnlineReachabilityPreservers.TangleErase
import OnlineReachabilityPreservers.VertexTrace

/-! A return through distinct paths induces a forest on the path labels.
At each internal vertex, two consecutive labels must agree on its copy. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Hinge
open Tangle
variable {I V Ω : Type*} {d : ℕ}

def turns (x : Fin d → V) (a : Fin (d+1) → I) : List (Step V I) :=
  List.ofFn fun j => (x j,a j.castSucc,a j.succ)

theorem forest (x : Fin d → V) (a : Fin (d+1) → I) (inj : Function.Injective a) :
    Forest (turns x a) := by
  induction d with
  | zero => simp [turns,Forest]
  | succ d ih =>
    unfold turns
    rw [List.ofFn_succ,Forest]
    refine ⟨fun eq => ?_,?_,ih (fun j => x j.succ) (fun j => a j.succ)
      (inj.comp (Fin.succ_injective _))⟩
    · have bad := congrArg Fin.val (inj eq)
      simp at bad
    · intro e mem
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
      constructor <;> intro eq <;> have bad := congrArg Fin.val (inj eq) <;> simp at bad

theorem aligned {q : V → ℕ} (c : ∀ v, Ω → Fin (q v)) (f : I → Ω)
    (x : Fin d → V) (a : Fin (d+1) → I)
    (ok : ∀ j : Fin d, c (x j) (f (a j.castSucc)) = c (x j) (f (a j.succ))) :
    event c (turns x a) f = 1 := by
  induction d with
  | zero => simp [turns,event]
  | succ d ih =>
    unfold turns
    rw [List.ofFn_succ,event,ite_eq_left (ok 0)]
    exact ih (fun j => x j.succ) (fun j => a j.succ) (fun j => ok j.succ)

end OnlineReachabilityPreservers.Hinge
