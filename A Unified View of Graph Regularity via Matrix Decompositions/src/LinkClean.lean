import LinkRoute
import LinkFields
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
def clean : Box Debris Answer :=
  drainN.route id (fun _ y => y) ▷▷
    (wipe Symbol).route id (fun _ y => y) ▷▷
    (wipe (Option Bool)).route id (fun _ y => y)
def cleanCost (n r B : ℕ) := Box.join (r*2)
  (Box.join (Weak.memSize n (Key.width n B)) (r*(n+1+(n+1))))
theorem cleanT (v : DistQ n) (C : Fin r → Cut (Fin n)) (B D : ℕ) (x : Answer) :
    clean.Runs (cleanCost n r B) (r*2,Key.mem B v D,Key.fields C,x) x := by
  let a := Key.mem B v D
  let d := Key.fields C
  have l : d.length=r*(n+1+(n+1)) := by
    unfold d
    rw [←fieldsEq,fields]
    suffices s : ∀ t : List (Fin r), (t.flatMap fun i => reply (C i)).length=t.length*(n+1+(n+1)) by
      rw [s,List.length_finRange]
    intro t
    induction t with
    | nil => simp
    | cons i t ih => rw [List.flatMap_cons,List.length_append,glen,ih,List.length_cons,Nat.succ_mul,add_comm]
  have e : a.length=Weak.memSize n (Key.width n B) := Weak.memLen _ _
  rw [cleanCost,←l,←e,clean]
  refine Box.Runs.seqT (y:=(a,d,x)) ?_ (Box.Runs.seqT (y:=(d,x)) ?_ ?_)
  · apply Box.wiring _ _ _ (a,d,x) (drainNT (r*2)) <;> rfl
  · apply Box.wiring _ _ _ (d,x) (wipeT a) <;> rfl
  · apply Box.wiring _ _ _ x (wipeT d) <;> rfl
end GraphRegularity.Gate.Trial.Handoff
