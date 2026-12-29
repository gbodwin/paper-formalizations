import Directed.FairLaw
noncomputable section
namespace Directed.Fair
open Adaptive Finset
variable {X Y : Type} {p : Law X} {d e : ℕ}

theorem Implements.weaken (h : Implements p d) (le : d ≤ e) : Implements p e := by
  obtain ⟨c,hc,hd,e⟩ := h
  exact ⟨c,hc,hd.trans le,e⟩

theorem atom (x : X) : Implements (Law.pure x) 0 := by
  refine ⟨.emit (),trivial,le_rfl,?_⟩
  intro f
  change Unit → ℝ at f
  change f () = ∑ i : Unit, (1:ℝ)*f i
  simp

theorem Implements.chain (h : Implements p d) {q : ∀ _ : p.I, Law Y}
    (g : ∀ i, Implements (q i) e) : Implements (p.bind q) (d+e) := by
  obtain ⟨c,hc,dc,ec⟩ := h
  unfold Implements at g
  choose t ht dt et using g
  let r (i : p.I) : Code (Σ i, (q i).I) := (t i).bind (fun j => .emit ⟨i,j⟩)
  refine ⟨c.bind r,c.bind_ok _ hc (fun i => (t i).bind_ok _ (ht i) (fun _ => trivial)),?_,?_⟩
  · apply (c.bind_depth r (d:=e) ?_).trans (by omega)
    intro i
    exact ((t i).bind_depth _ (d:=0) (fun _ => le_rfl)).trans (by simpa using dt i)
  · intro f
    change (Σ i, (q i).I) → ℝ at f
    change (c.bind r).val f = ∑ x : Σ i, (q i).I, (p.wt x.1*(q x.1).wt x.2)*f x
    rw [Code.bind_val,ec,Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => by simp only [r,Code.bind_val,et,Code.val,mul_sum,mul_assoc]

theorem Implements.repeat (h : Implements p d) (k : ℕ) :
    Implements (p.runs k) (k*d) := by
  induction k with
  | zero => rw [Law.runs,zero_mul]; exact atom _
  | succ k ih =>
    rw [Law.runs]
    refine (h.chain (fun i => ih.chain (fun j => atom (p.out i::(p.runs k).out j)))).weaken ?_
    rw [Nat.succ_mul]; omega

theorem Implements.output (h : Implements p d) :
    ∃ c : Code X, c.ok ∧ c.depth ≤ d ∧ ∀ f, c.val f = p.mean f := by
  obtain ⟨c,hc,hd,he⟩ := h
  refine ⟨c.bind (fun i => .emit (p.out i)),c.bind_ok _ hc (fun _ => trivial),?_,?_⟩
  · exact (c.bind_depth _ (d:=0) (fun _ => le_rfl)).trans (by simpa using hd)
  · intro f
    rw [Code.bind_val,he]
    rfl

/-- Conditional averaging before a decision, with arbitrary dependent
continuations. No conditioning on the time of a later switch. -/
theorem branch (h : Implements p d) {q : ∀ _ : p.I, Law Y}
    (g : ∀ i, Implements (q i) e) :
    ∃ c : Code Y, c.ok ∧ c.depth ≤ d+e ∧
      ∀ f, c.val f = ∑ i, p.wt i * (q i).mean f := by
  obtain ⟨c,hc,hd,he⟩ := (h.chain g).output
  exact ⟨c,hc,hd,fun f => (he _).trans (Law.chain _ _ _)⟩
end Directed.Fair
