import ReachabilityPreservers.Certified

namespace ReachabilityPreservers.Cert.Example
open Rounding MDGC
abbrev V := Fin 2
def G : Graph V := {(0,1),(1,0)}

/-- Send one half on each requested arc immediately, then wait. -/
def flows (Q : Graph V) : LP V :=
  ⟨2,fun e => if e ∈ Q then 1 else 0,fun _ => 1,
    fun p i => point (if i = 0 then p.1 else p.2) 1,
    fun p i => point (if i = 0 then p else (p.2,p.2)) 1⟩

def prices : Dual V :=
  ⟨1/2,fun _ => 0,fun p e => if e = p then 1 else 0,
    fun p _ v => if v = p.2 then 1 else 0⟩

def picked (Q : Graph V) : V × V := if (0,1) ∈ Q then (0,1) else (1,0)

/-- Pay for the selected edge only at the first layer. Wait for free. -/
def mark (p : V × V) (first live : Bool) : MDGC.Tree V → MDGC.Tree V
  | .nil => .nil
  | .leaf g => .leaf g
  | .fork l r => .fork (mark p first live l) (mark p first live r)
  | .gate E _ t =>
    let keep := live && (decide (E = ∅) || (first && decide (p ∈ E)))
    .gate E (if keep then 1 else 0) (mark p false keep t)

def submission : Submission V :=
  ⟨flows,fun _ => prices,fun Q r => mark (picked Q) true true (pattern G r 3),
    fun _ r => ⟨1,fun p => if r = p.2 then 1 else 0,fun _ _ => 1⟩⟩

def binary (b : Bool) : ℕ → V → MDGC.Tree V
  | 0, v => .leaf (b,v)
  | i+1, v => branches (fun w => MDGC.join G b v w (binary b i w)) [0,1]

def planAt (r : V) := MDGC.Tree.fork (binary false 3 r) (binary true 3 r)

theorem binary_eq (b : Bool) (i : ℕ) (v : V) : MDGC.half G b i v = binary b i v := by
  induction i generalizing v with
  | zero => rfl
  | succ i ih =>
    rw [MDGC.half,binary,Fin.sort_univ]
    simp only [ih]
    rfl

theorem passAll {α : Type} [Fintype α] (p : α → Bool) (h : ∀ v, p v = true) :
    decide (∀ v, p v = true) = true := decide_eq_true h

set_option maxHeartbeats 1800000 in
theorem passes : audit G G 3 submission = true := by
  have h : ∀ Q ∈ residuals G G, flowAccept G Q (Density.depth (Fintype.card V)) (flows Q) prices = true ∧
      ∀ r : V, treeAccept (planAt r) (mark (picked Q) true true (planAt r)) Q (submission.splits Q r) = true := by
    decide +kernel
  rw [audit,decide_eq_true_eq]
  intro Q m
  rw [checkAt,Bool.and_eq_true]
  apply And.intro (h Q m).1
  refine passAll (fun r => treeAccept (pattern G r 3) (submission.trees Q r) Q (submission.splits Q r)) ?_
  intro r
  have e : pattern G r 3 = planAt r := by rw [pattern,binary_eq,binary_eq];rfl
  change treeAccept _ (mark _ true true (pattern G r 3)) _ _ = true
  rw [e]
  exact (h Q m).2 r

theorem both : Optimizer G G submission.flows ∧ Solver G G 3 submission.trees :=
  services (audit_iff.mp passes)

end ReachabilityPreservers.Cert.Example
