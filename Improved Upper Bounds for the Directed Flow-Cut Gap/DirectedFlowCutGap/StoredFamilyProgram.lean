import DirectedFlowCutGap.ActualBinaryPredecessor
import DirectedFlowCutGap.BinaryFamilyDraw

/-! A fixed instruction table for list access. The caller supplies a
binary word in register 0 and a list reference in register 1. The result
is a payload reference in register 3. No payload is read by this program. -/
namespace DirectedFlowCutGap.StoredFamilyProgram
open ImmutableReferenceSimulation BooleanTableRead PackedBooleanConstructor
open BinaryArithmetic
open BinaryPredecessorProgram (state)

inductive Spine (h : NaturalHeap) : ℕ → List ℕ → Prop
  | nil {p : ℕ} : h[p]? = some .nil → Spine h p []
  | cons {p a b : ℕ} {xs : List ℕ} : h[p]? = some (.pair a b) →
    Spine h b xs → Spine h p (a::xs)

theorem extend {h : NaturalHeap} {p : ℕ} {xs : List ℕ}
    (spine : Spine h p xs) (extra : NaturalHeap) : Spine (h++extra) p xs := by
  induction spine with
  | nil empty => exact .nil (lookup_extend empty extra)
  | cons edge _ ih => exact .cons (lookup_extend edge extra) ih

theorem index {h : NaturalHeap} {p : ℕ} {xs : List ℕ}
    (spine : Spine h p xs) : IndexSpine h p xs.length := by
  induction spine with
  | nil empty => exact .nil empty
  | cons edge _ ih => exact .cons edge ih

def program : Program 64 := fun pc => match pc.val with
  | 48 => .call 7 49 .r3
  | 49 => .branch .r3 63 50 53 63
  | 50 => .call 40 51 .r3
  | 51 => .move .r0 .r3 52
  | 52 => .field .r1 .r1 true 48
  | 53 => .field .r3 .r1 false 63
  | _ => BinaryPredecessorProgram.program pc

theorem agree (pc : Fin 64) (live : BinaryPredecessorProgram.program pc ≠ .halt) :
    program pc = BinaryPredecessorProgram.program pc := by
  unfold program
  split
  all_goals first | rfl | (exfalso; apply live; unfold BinaryPredecessorProgram.program; simp_all)

theorem child {s t : NaturalState 64} {k : ℕ} {events : List Event}
    (run : NaturalRun BinaryPredecessorProgram.program k s events t) :
    NaturalRun program k s events t := by
  induction run with
  | done s => exact .done s
  | @step s u r t events step _ ih =>
    have live : BinaryPredecessorProgram.program s.pc ≠ .halt := by
      intro dead
      simp [tickNatural,dead] at step
    have eq : tickNatural program s = tickNatural BinaryPredecessorProgram.program s := by
      unfold tickNatural
      rw [agree _ live]
    exact .step (eq.trans step) ih

theorem join {s u v : NaturalState 64} {t k : ℕ}
    (h : NaturalRun program t s [] u) (g : NaturalRun program k u [] v) :
    NaturalRun program (t+k) s [] v := by
  have append {s u v : NaturalState 64} {t k : ℕ} {ev ev' : List Event}
      (left : NaturalRun program t s ev u) (right : NaturalRun program k u ev' v) :
      NaturalRun program (t+k) s (ev++ev') v := by
    induction left with
    | done s => simpa using right
    | step step _ ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.append_assoc]
        using NaturalRun.step step (ih right)
  exact append h g

end DirectedFlowCutGap.StoredFamilyProgram
