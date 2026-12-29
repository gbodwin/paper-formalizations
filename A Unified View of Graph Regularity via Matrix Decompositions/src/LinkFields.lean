import LinkMask
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
def fields (C : Fin r → Cut (Fin n)) := (List.finRange r).flatMap fun i => reply (C i)
theorem fieldsEq (C : Fin r → Cut (Fin n)) : fields C=Key.fields C := by
  have e : Key.indices r = (List.finRange r).flatMap (fun i => [(i,true),(i,false)]) := rfl
  simp [fields,Key.fields,e,Key.encode,Key.tag,Key.vs,List.flatMap_assoc,
    Function.comp_def,reply,Occ.Stack.Tr.packed,Occ.Stack.weakFields,
    Occ.Stack.tape,Occ.Stack.row,Gate.row]
theorem orderT (C : Fin r → Cut (Fin n)) (y : Grid) :
    Within unpack.step (r*packetTime n) (Packet.read false (hist reply C) [] y)
      (.read false [] [] (fields C++y)) := by
  induction r generalizing y with
  | zero => simp [hist,fields];exact .exactT (.refl _)
  | succ r ih =>
    rw [hist,Nat.succ_mul,add_comm]
    apply (packet _ _ _).trans
    simpa [fields,List.finRange_succ_last,List.flatMap_map,Function.comp_def,List.append_assoc] using
      ih (fun i => C i.castSucc) (reply (C (Fin.last r))++y)
def orderCost (n r : ℕ) := r*packetTime n+1
theorem unpackT (C : Fin r → Cut (Fin n)) :
    unpack.Runs (orderCost n r) (hist reply C) (Key.fields C) := by
  have u := orderT C []
  rw [List.append_nil,fieldsEq] at u
  exact ⟨Packet.done _,u.trans (.one rfl),rfl,rfl⟩
end GraphRegularity.Gate.Trial.Handoff
