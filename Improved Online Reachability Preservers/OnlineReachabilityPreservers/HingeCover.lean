import OnlineReachabilityPreservers.HingeChain
import OnlineReachabilityPreservers.TangleCover

/-! For each return to a terminal, either its intermediate vertices
refine the terminal's coloring or we intercept a set of its turns. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Hinge
open Tangle
local notation "Before" => SourceAudit.BeforeIn
variable {I V Ω T : Type*} [DecidableEq V] {q : V → ℕ} {rows : I → List V}
  {c : ∀ v, Ω → Fin (q v)} {f : I → Ω} {Z : V → Finset I}
  {F : T → List (Step V I)} {j : T → V} {x : T → I} {k : ℕ} {R : V → V → Prop}

def Cover (rows : I → List V) (k : ℕ) (R : V → V → Prop)
    (F : T → List (Step V I)) (j : T → V) (x : T → I) :=
  ∀ ⦃d : ℕ⦄ (v : Fin (d+2) → V) (a : Fin (d+1) → I), Function.Injective a →
    d+1 ≤ k-3 → (∀ l, Before rows (a l) (v l.castSucc) (v l.succ)) →
    v 0 = v (Fin.last (d+1)) →
    (∀ l : Fin d, R (v 0) (v l.succ.castSucc)) ∨
      ∃ t, (∀ e ∈ F t, e ∈ turns (fun l : Fin d => v l.succ.castSucc) a) ∧
        ∃ l, a l = x t ∧ (v l.castSucc = j t ∨ v l.succ = j t)

theorem intercept (plan : Cover rows k R F j x) (ok : Refines R c)
    (away : ∀ t, x t ∈ Z (j t) → event c (F t) f ≠ 1)
    {d : ℕ} (v : Fin (d+2) → V) (a : Fin (d+1) → I) (inj : Function.Injective a)
    (len : d+1 ≤ k-3) (steps : ∀ l, Before rows (a l) (v l.castSucc) (v l.succ))
    (same : v 0 = v (Fin.last (d+1)))
    (kept : ∀ l, a l ∈ Z (v l.castSucc) ∧ a l ∈ Z (v l.succ))
    (hit : ∀ l : Fin d, c (v l.succ.castSucc) (f (a l.castSucc)) =
      c (v l.succ.castSucc) (f (a l.succ))) :
    c (v 0) (f (a 0)) = c (v 0) (f (a (Fin.last d))) := by
  rcases plan v a inj len steps same with good|⟨t,sub,l,hl,side⟩
  · have eq (b : Fin (d+1)) : c (v 0) (f (a 0)) = c (v 0) (f (a b)) := by
      induction b using Fin.induction with
      | zero => rfl
      | succ b ih => exact ih.trans (ok (good b) _ _ (hit b))
    exact eq _
  have keep : x t ∈ Z (j t) := by
    rw [← hl]
    rcases side with h|h
    · rw [← h]; exact (kept l).1
    · rw [← h]; exact (kept l).2
  apply (away t keep _).elim
  apply realize
  intro e m
  obtain ⟨b,rfl⟩ := List.mem_ofFn.mp (sub e m)
  exact hit b

end OnlineReachabilityPreservers.Hinge
