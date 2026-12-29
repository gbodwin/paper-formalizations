import ReachabilityPreservers.FlowDual

namespace ReachabilityPreservers.MDGC
open Finset
variable {V : Type*} [LinearOrder V] {t u : Tree V} {Q : Graph V}

deriving instance DecidableEq for Tree

def bounds (p : ℚ) : Tree V → Bool
  | .nil | .leaf _ => true
  | .gate _ q a => decide (0 ≤ q ∧ q ≤ p) && bounds q a
  | .fork a b => bounds p a && bounds p b

omit [LinearOrder V] in
theorem bounds_iff {p : ℚ} : bounds p t = true ↔ nested p t := by
  induction t generalizing p <;> simp [bounds,nested, *,and_assoc]

def templateOK (t u : Tree V) : Bool := decide (shape t = u) && bounds 1 t

theorem template_iff : templateOK t u = true ↔ shape t = u ∧ nested 1 t := by
  simp [templateOK,bounds_iff]

def treePrimal (u t : Tree V) (Q : Graph V) : Bool :=
  templateOK t u && decide (1 ≤ funds t Q)

theorem treePrimal_iff : treePrimal u t Q = true ↔ Feasible u t Q := by
  simp [treePrimal,template_iff,Feasible,and_assoc]

omit [LinearOrder V] in
theorem full (t : Tree V) : shape (shape t) = shape t ∧ nested 1 (shape t) := by
  induction t with
  | nil | leaf => exact ⟨rfl,trivial⟩
  | gate E q a i => exact ⟨by rw [shape,shape,i.1],zero_le_one,le_rfl,i.2⟩
  | fork a b i j => exact ⟨by rw [shape,shape,i.1,j.1],i.2,j.2⟩

theorem top_load (g : Label V) {p : ℚ} (hp : p ≤ 1) (ok : nested p t) :
    load g p t ≤ load g 1 (shape t) := by
  induction t generalizing p with
  | nil => exact le_rfl
  | leaf u => simp only [shape,load]; split <;> first | assumption | exact le_rfl
  | gate E q a i => exact i (ok.2.1.trans hp) ok.2.2
  | fork a b i j => exact min_le_min hp (add_le_add (i hp ok.1) (j hp ok.2))

theorem full_funds (ok : nested 1 t) (Q : Graph V) : funds t Q ≤ funds (shape t) Q :=
  sum_le_sum fun _ _ => min_le_min (top_load _ le_rfl ok) (top_load _ le_rfl ok)

theorem can_tree (template : shape t = u) :
    (∃ y, Feasible u y Q) ↔ 1 ≤ funds u Q := by
  constructor
  · rintro ⟨y,e,n,v⟩
    rw [← e]
    exact v.trans (full_funds n Q)
  intro b
  rw [← template] at b
  exact ⟨shape t,(full t).1.trans template,(full t).2,b⟩

end ReachabilityPreservers.MDGC
