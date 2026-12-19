import OnlineReachabilityPreservers.PeakExclusion
import OnlineReachabilityPreservers.PeakSelect

/-! The retained sublists inherit half exclusion through six. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.PeakCount
open Finset HalfCrossing
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

open scoped Sigma.Lex
variable {W : ℕ} {r : Fin W}

abbrev Slot (rows : Fin p → List (Fin n)) (r : Fin W) :=
  ShiftedHalfSixBlockIndex rows W (fun _ => r.val)

def pieces (rows : Fin p → List (Fin n)) (r : Fin W) (j : Slot rows r) :=
  (rows j.fst).filter fun x => decide (¬ crosses rows r j.fst x ∧
    ((rows j.fst).idxOf x+r.val)/W = j.snd.val)

theorem mem_piece {j : Slot rows r} {x} : x ∈ pieces rows r j ↔
    x ∈ rows j.fst ∧ ¬ crosses rows r j.fst x ∧
    ((rows j.fst).idxOf x+r.val)/W = j.snd.val := by
  simp only [pieces,List.mem_filter,decide_eq_true_eq]

theorem slot_eq {i j : Slot rows r} (parent : i.fst = j.fst)
    (eq : i.snd.val = j.snd.val) : i = j := by
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  change i = j at parent
  subst j
  obtain rfl := Fin.ext (show a.val = b.val from eq)
  rfl

theorem legal (nd : ∀ i, (rows i).Nodup) (one : Unique rows)
    (free : HalfBridgeFree (Before rows) 6) (r : Fin W) :
    HalfBridgeFree (Before (pieces rows r)) 6 := by
  have mono : Monotone (fun j : Slot rows r => j.fst) := by
    intro i j h
    rcases Sigma.Lex.le_def.mp h with lt | ⟨eq,_⟩
    · exact lt.le
    exact eq.le
  refine exclude (fun j : Slot rows r => j.fst) mono ?_ ?_ free one ?_
  · intro j x y h
    exact listBefore_of_sublist (paths := fun k : Slot rows r => rows k.fst)
      (cut := pieces rows r) (nd _) List.filter_sublist h
  · intro i j x ne eq a b
    have g := (mem_piece.mp b).2.2
    have g := (congrArg (fun t => ((rows t).idxOf x+r.val)/W) eq).trans g
    exact ne (slot_eq eq ((mem_piece.mp a).2.2.symm.trans g))
  intro i j z m d e v ne eq a b mz id' ie de zv vm
  have g := (mem_piece.mp b).2.2
  have g := (congrArg (fun t => ((rows t).idxOf m+r.val)/W) eq).trans g
  obtain ⟨_,safe,rank⟩ := mem_piece.mp a
  exact ne (slot_eq eq (rank.symm.trans ((same (nd _) mz id' ie de zv vm safe).symm.trans g)))

end OnlineReachabilityPreservers.PeakCount
