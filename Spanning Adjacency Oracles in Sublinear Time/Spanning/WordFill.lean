import Spanning.WordAssign
import Spanning.WordDice

namespace Spanning.Stage.Word
open Scan Multi Finset GeneralRead Memory.CPU
variable {n l : ℕ}

def projectTag (a : Names n) (v : Vertex n) : Memory.CPU.Task (Bool × Vertex n) := do
  let x ← Memory.CPU.load a v
  jump
  (⟨(x.isSome,x.getD v),2⟩ : Memory.CPU.Task (Bool × Vertex n))

def prunePairs (f : Vertex n → Bool × Vertex n) :
    List (Edge n) → Memory.CPU.Task (List (Edge n))
  | [] => pure []
  | e::es => do
    let rest ← prunePairs f es
    let x ← Memory.CPU.load f e.1
    let y ← Memory.CPU.load f e.2
    iterate
    jump
    (⟨if x.1 && y.1 then e::rest else rest,2⟩ : Memory.CPU.Task (List (Edge n)))

theorem prune_spec (f : Vertex n → Bool × Vertex n) (es : List (Edge n)) :
    (prunePairs f es).val = es.filter (fun e => (f e.1).1 && (f e.2).1) ∧
    (prunePairs f es).steps = 8*es.length := by
  induction es with
  | nil => simp [prunePairs]
  | cons e es ih =>
    simp only [prunePairs,seq_val,seq_steps,iterate,Memory.CPU.load,jump,ih.1,ih.2,List.length_cons,
      List.filter_cons]
    exact ⟨trivial,by omega⟩

def tables (m : Mode) (l : ℕ) (a : Names n) (es : List (Edge n)) :
    Memory.CPU.Task (Layer n) := do
  let labels ← build (fun v => (false,v)) (projectTag a) (List.finRange n)
  let live ← prunePairs labels es
  let q ← Prepare.assemble m (fun v => (labels v).2) live
  let t ← times 2 l
  (⟨⟨q,fun v => (labels v).1,t⟩,3⟩ : Memory.CPU.Task (Layer n))

theorem tables_spec (m : Mode) (l : ℕ) (a : Names n) (es : List (Edge n)) :
    (tables m l a es).val = (fill m l a es).val ∧
    (tables m l a es).steps ≤ (fill m l a es).steps := by
  simp only [tables,fill,seq_val,seq_steps,(all_rows ..).1,(all_rows ..).2,
    (prune_spec ..).1,(prune_spec ..).2,projectTag,Memory.CPU.load,jump,times,
    sum_const,card_univ,Vertex,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  exact ⟨trivial,by omega⟩

noncomputable def layer (I : Input n) (m : Mode) (l r j : ℕ) (p : Data n) :
    Memory.CPU.Task (Layer n) := do
  let a ← assignRows I l j p.1 p.2.1
  let k ← times 2 r
  let width ← times k j
  let b ← Price.collect I width p.2.2 (List.finRange n)
  tables m l a b

theorem layer_spec (I : Input n) (m : Mode) (l r j : ℕ) (p : Data n) :
    (layer I m l r j p).val = (createLayer I m l r j p).val ∧
    (layer I m l r j p).steps ≤ (createLayer I m l r j p).steps := by
  have q := assignment I l j p.1 p.2.1
  have t := tables_spec m l (allocate I l j p.1 p.2.1).val
    (Price.collect I (2*r*j) p.2.2 (List.finRange n)).val
  simp only [layer,seq_val,seq_steps,q.1,createLayer,times,t.1]
  exact ⟨trivial,by omega⟩

noncomputable def call (I : Input n) (m : Mode) (lp : 0 < l) (r j : ℕ) (x : SeedAt I l r j) :
    Memory.CPU.Task (Option (Layer n)) := do
  let a ← (Trace.prepare I lp (2*r*j)).play x
  jump
  match a with
  | none => pure none
  | some p =>
    let b ← layer I m l r j p
    pure (some b)

theorem call_spec (I : Input n) (m : Mode) (lp : 0 < l) (r j : ℕ) (x : SeedAt I l r j) :
    (call I m lp r j x).val = (Stage.run I m lp r j x).val ∧
    (call I m lp r j x).steps ≤ (Stage.run I m lp r j x).steps := by
  obtain ⟨val,time⟩ := Trace.rank_trace I lp r j x
  simp only [call,val,seq_val,seq_steps,Stage.run,jump]
  cases h : (readRanks I lp r j x).val with
  | none => exact ⟨rfl,by simp only [ret_steps]; omega⟩
  | some p =>
    have t := layer_spec I m l r j p
    simp only [seq_val,seq_steps,ret_val,ret_steps,t.1]
    exact ⟨trivial,by omega⟩

end Spanning.Stage.Word
