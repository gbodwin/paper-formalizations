import WTGuard
import PartTally
namespace GraphRegularity.Gate.Trial.Partition.Looped
open Machine Addr Cost Handoff
variable {n k U κ : ℕ} {ε : ℚ} {g : Fin n → Fin n → Bool}
variable {V : Type} [DecidableEq V]
namespace Guard
def vote (g : Fin n → Fin n → Bool) :=
  let z := packet g (Key.vs n)
  decide (0<z.s) && decide (z.d+z.d ≤ z.s)
theorem criterion (bin : Loops.Binary (pack (graphQ g))) :
    vote g = (TableRun.guardDP (graphQ g)).1 := by
  have t (i j : Fin n) : WT.flag (graphQ g (i,j)) = (g i j).toNat := by
    cases u : g i j <;> simp [WT.flag,graphQ,u]
  have e : vote g = (WT.route (Equiv.refl _) (graphQ g)).1 := by
    simp only [vote,packet,mass,tally,Key.vs,WT.route,WT.tally,Equiv.refl_apply,t]
    rfl
  rw [e]
  exact Bool.eq_iff_iff.mpr ((WT.route_ok (Equiv.refl _) (fun _ => rfl) bin).trans
    (TableRun.guard_ok (A:=pack (graphQ g)) (fun _ => rfl)).symm)
theorem size (g : Fin n → Fin n → Bool) (l : List (Fin n)) :
    (rows g l).length = l.length*(n+1) := by
  induction l with
  | nil => simp [rows]
  | cons i l ih =>
    rw [show rows g (i::l)=none::(entry g i (Key.vs n)++rows g l) from rfl,
      List.length_cons,List.length_append,ih,List.length_cons,Nat.succ_mul]
    simp only [entry,List.length_map,Key.vs,List.length_finRange]
    omega
theorem tallyLe (v : Fin n → Bool) (l : List (Fin n)) : tally v l ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [show tally v (i::l)=(v i).toNat+tally v l from rfl,List.length_cons]
    cases v i <;> simp <;> omega
theorem massLe (g : Fin n → Fin n → Bool) (l : List (Fin n)) : mass g l ≤ l.length*n := by
  induction l with
  | nil => simp [mass]
  | cons i l ih =>
    have h := tallyLe (g i) (Key.vs n)
    rw [show (Key.vs n).length=n by simp [Key.vs]] at h
    rw [show mass g (i::l)=tally (g i) (Key.vs n)+mass g l from rfl,List.length_cons,Nat.succ_mul]
    omega
end Guard
end GraphRegularity.Gate.Trial.Partition.Looped
