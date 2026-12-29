import PublicGoods.Queries
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace PublicGoods.Economy

variable {ι : Type} {S : Finset ι}

/-- S represents the on bits. The stored counter is its cardinality. -/
inductive Code (ι : Type) : Finset ι → Type 1 where
  | halt {S : Finset ι} (answer : Bool) : Code ι S
  | ask {S : Finset ι} {X : Type} (q : Query X) (k : X → Code ι S) : Code ι S
  | test {S : Finset ι} (x y : ℝ) (yes : x < y → Code ι S)
      (no : ¬ x < y → Code ι S) : Code ι S
  | check {S : Finset ι} (more : S.Nonempty → Code ι S)
      (stop : ¬ S.Nonempty → Code ι S) : Code ι S
  | clear {S : Finset ι} (i : S) (k : Code ι (S.erase i.val)) : Code ι S

theorem clear_simulation (i : S) :
    (∀ j, j ∈ S.erase i.val ↔ j ≠ i.val ∧ j ∈ S) ∧ (S.erase i.val).card + 1 = S.card :=
  ⟨fun _ => Finset.mem_erase,Finset.card_erase_add_one i.prop⟩

structure Report where
  answer : Bool
  calls : ℕ
  steps : ℕ

def Report.inc (r : Report) (q t : ℕ) : Report := ⟨r.answer,r.calls+q,r.steps+t⟩

/-- One fixed-width oracle instruction, one scalar conditional branch, one
counter branch, three instructions for clear/decrement/jump, one halt. -/
def Code.run (o : Solver) : {S : Finset ι} → Code ι S → Report
  | _, .halt b => ⟨b,0,1⟩
  | _, .ask q k => (run o (k (o q))).inc 1 1
  | _, .test x y yes no => (if h : x < y then run o (yes h) else run o (no h)).inc 0 1
  | S, .check more stop => (if h : S.Nonempty then run o (more h) else run o (stop h)).inc 0 1
  | _, .clear _ k => (run o k).inc 0 3

def Good (P : Prop) (q t : ℕ) (r : Report) :=
  (r.answer = true ↔ P) ∧ r.calls ≤ q ∧ r.steps ≤ t

theorem Good.inc {P : Prop} {q t : ℕ} {r : Report} (h : Good P q t r) (u v : ℕ) :
    Good P (q+u) (t+v) (r.inc u v) :=
  ⟨h.1,Nat.add_le_add_right h.2.1 _,Nat.add_le_add_right h.2.2 _⟩

structure Plan (P : Prop) (S : Finset ι) (q t : ℕ) where
  code : Code ι S
  spec : ∀ o : Solver, Good P q t (code.run o)

namespace Plan
variable {P : Prop} {q t q' t' : ℕ}

def relax (c : Plan P S q t) (hq : q ≤ q') (ht : t ≤ t') : Plan P S q' t' :=
  ⟨c.code, fun o => ⟨(c.spec o).1,(c.spec o).2.1.trans hq,(c.spec o).2.2.trans ht⟩⟩

def accept (h : P) : Plan P S 0 1 :=
  ⟨.halt true,fun _ => ⟨iff_of_true rfl h,le_rfl,le_rfl⟩⟩

def reject (h : ¬ P) : Plan P S 0 1 :=
  ⟨.halt false,fun _ => ⟨iff_of_false (show ¬ false = true by decide) h,le_rfl,le_rfl⟩⟩

def ask {X : Type} (request : Query X) (k : X → Plan P S q t) : Plan P S (q+1) (t+1) :=
  ⟨.ask request (fun x => (k x).code), fun o => ((k (o request)).spec o).inc 1 1⟩

def test (x y : ℝ) (yes : x < y → Plan P S q t) (no : ¬ x < y → Plan P S q t) :
    Plan P S q (t+1) := by
  refine ⟨.test x y (fun h => (yes h).code) (fun h => (no h).code),fun o => ?_⟩
  rw [Code.run]
  split
  · exact ((yes ‹_›).spec o).inc 0 1
  exact ((no ‹_›).spec o).inc 0 1

def check (yes : S.Nonempty → Plan P S q t) (no : ¬ S.Nonempty → Plan P S q t) :
    Plan P S q (t+1) := by
  refine ⟨.check (fun h => (yes h).code) (fun h => (no h).code),fun o => ?_⟩
  rw [Code.run]
  split
  · exact ((yes ‹_›).spec o).inc 0 1
  exact ((no ‹_›).spec o).inc 0 1

def clear (i : S) (k : Plan P (S.erase i.val) q t) : Plan P S q (t+3) :=
  ⟨.clear i k.code,fun o => (k.spec o).inc 0 3⟩
end Plan
end PublicGoods.Economy

