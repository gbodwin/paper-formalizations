import Spanning.WordChain

namespace Spanning.Memory.Bounds
open Sampling Random CPU
variable {n L b : ℕ} {A : Type} {a : Live (Vertex n)}

def Retained (a : Live (Vertex n)) (b : ℕ) : Option (Edge n) → Prop
| none => True
| some e => hit (view a) b e = true

theorem kept {x : Option (Edge n)} (h : Retained a b x) (e : Edge n) :
    Retained a b (observe (view a) b x e) := by
  cases x with
  | some y => exact h
  | none =>
    unfold observe
    split
    · exact (by assumption : hit (view a) b e = true)
    · trivial

theorem source_small {e : Edge n} (h : Retained a b (some e)) :
    let i := a.names (if isHere a b e.1 then e.1 else e.2)
    a.table.count i < 2^(b+1) := by
  simp only [Retained,hit,useful,view] at h
  have good := of_decide_eq_true h
  dsimp only
  by_cases l : isHere a b e.1 = true
  · rw [ite_eq_left l]
    exact (of_decide_eq_true l).2
  · rw [ite_eq_right l]
    have t := good.2.2
    have q := (le_min_iff.mp good.2.1).1
    have z : ¬a.table.count (a.names e.1) < 2^(b+1) :=
      fun u => l (decide_eq_true ⟨q,u⟩)
    exact (min_lt_iff.mp t).resolve_left z

theorem update_cells (h : LiveOK a) (hn : 2 ≤ n) (I : Input n) (o : Machine.Order n)
    (bl : b < L) {e : Option (Edge n)} (s : Retained a b e) :
    let z := (commit a I.degree o b e).1
    LiveOK z ∧ z.table.mem.last ≤ a.table.mem.last + 2^L := by
  cases e with
  | none => exact ⟨refill_cells h hn I _ o,Nat.le_add_right ..⟩
  | some e =>
    obtain ⟨ok,size⟩ := merge_cells h I.degree b e
    have p := source_small s
    exact ⟨ok,size.le.trans (Nat.add_le_add_left
      (p.le.trans (Nat.pow_le_pow_right (by decide) bl)) _)⟩

theorem batch_congr (d : Vertex n → ℕ) {f g : Option (Edge n) → ℕ → Meter n A}
    (s : ∀ x q, Retained a b x → f x q = g x q) (k : ℕ) (x : Option (Edge n))
    (u : Retained a b x) (t : ℕ) :
    scanBatch a d b L f k x t = scanBatch a d b L g k x t := by
  induction k generalizing x t with
  | zero => rw [scanBatch,scanBatch,s x t u]
  | succ k ih =>
    rw [scanBatch,scanBatch]
    apply congrArg (Meter.visit 3)
    apply congrArg (chooseRow a L)
    apply congrArg (fun next => untilDraw a d b L next t)
    funext e q
    simp only [(eligible_spec a b e).1]
    exact congrArg (Meter.visit _) (ih _ (kept u e) _)

end Spanning.Memory.Bounds
