import Directed.Printed
noncomputable section
namespace Directed.Fair
open Adaptive Finset
variable {X Y : Type} {p : Law X} {d : ℕ}

def valid (P : X → Prop) : Code X → Prop
  | .emit x => P x
  | .fork _ l r => valid P l ∧ valid P r

theorem valid_step {c : Code X} {P : X → Prop} (h : valid P c) (b : Bool) :
    valid P (c.step b) := by
  cases c with
  | emit => exact h
  | fork q l r =>
    obtain ⟨hl,hr⟩ := h
    cases b <;> simp only [Code.step,Bool.false_eq_true,↓reduceIte] <;> split
    · exact ⟨hl,hr⟩
    · exact hl
    · exact hr
    · exact ⟨hl,hr⟩

theorem valid_read {P : X → Prop} {c : Code X} (h : valid P c) (t : List Bool) :
    valid P (Code.read t c) := by
  induction t generalizing c with
  | nil => exact h
  | cons _ _ ih => exact ih (valid_step h _)

theorem valid_map (P : Y → Prop) (f : X → Y) (h : ∀ x, P (f x)) (c : Code X) :
    valid P (c.bind (fun x => .emit (f x))) := by
  induction c with
  | emit x => exact h _
  | fork _ _ _ il ir => exact ⟨il,ir⟩

theorem output (h : Implements p d) (P : X → Prop) (hp : ∀ i, P (p.out i)) :
    ∃ c : Code X, c.ok ∧ c.depth ≤ d ∧ (∀ f, c.val f = p.mean f) ∧
      ∀ t x, Code.read t c = .emit x → P x := by
  obtain ⟨c,hc,hd,he⟩ := h
  refine ⟨c.bind (fun i => .emit (p.out i)),c.bind_ok _ hc (fun _ => trivial),?_,?_,?_⟩
  · exact (c.bind_depth _ (d:=0) (fun _ => le_rfl)).trans (by simpa using hd)
  · intro f
    rw [Code.bind_val,he]
    rfl
  · intro t x e
    have hx := valid_read (valid_map P _ hp c) t
    rw [e] at hx
    exact hx

theorem runs_valid (P : X → Prop) (h : ∀ i, P (p.out i)) (k : ℕ) (i : (p.runs k).I) :
    ((p.runs k).out i).length = k ∧ ∀ x ∈ (p.runs k).out i, P x := by
  induction k with
  | zero => exact ⟨rfl,by simp [Law.runs,Law.pure]⟩
  | succ k ih =>
    revert i; rw [Law.runs]; intro i
    change (p.out i.1 :: (p.runs k).out i.2.1).length = _ ∧
      ∀ x ∈ p.out i.1 :: (p.runs k).out i.2.1, P x
    simp only [List.length_cons,(ih i.2.1).1,List.forall_mem_cons]
    exact ⟨trivial,h _,(ih i.2.1).2⟩
end Directed.Fair
