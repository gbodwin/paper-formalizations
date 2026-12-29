import Spanning.DenseFull
import Mathlib.Data.List.FinRange

namespace Spanning.Explicit
open Finset
abbrev Tile (r : ℕ) := Fin r × Fin r
abbrev Label (r : ℕ) := Bool × Bool × Fin r
variable {r : ℕ}

noncomputable def lab (r : ℕ) : Vertex (4*r) ≃ Label r :=
  Fintype.equivOfCardEq (by simp [Label];ring)

def slot (x : Label r) (i : Fin r) : Tile r :=
  if x.2.1 then (i,x.2.2) else (x.2.2,i)

def next (t : Option (Tile r)) (x : Label r) (i : Fin r) : Label r :=
  (if t = some (slot x i) then !x.1 else x.1,!x.2.1,i)

theorem back (t : Option (Tile r)) (x : Label r) (i : Fin r) :
    next t (next t x i) x.2.2 = x := by
  rcases x with ⟨a,b,j⟩
  cases b <;> simp [next,slot] <;> split <;> simp

noncomputable def row (t : Option (Tile r)) (v : Vertex (4*r)) :=
  List.ofFn (fun i => (lab r).symm (next t (lab r v) i))

theorem member (t : Option (Tile r)) (v u : Vertex (4*r)) :
    u ∈ row t v ↔ lab r u = next t (lab r v) (lab r u).2.2 := by
  rw [row,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    rw [Equiv.apply_symm_apply]
    rfl
  · intro e
    exact ⟨_,(lab r).symm_apply_eq.mpr e.symm⟩

theorem flip (t : Option (Tile r)) (v u : Vertex (4*r)) :
    u ∈ row t v ↔ v ∈ row t u := by
  rw [member,member]
  constructor
  · intro e
    exact (congrArg (fun z => next t z (lab r v).2.2) e).trans (back ..) |>.symm
  · intro e
    exact (congrArg (fun z => next t z (lab r u).2.2) e).trans (back ..) |>.symm

noncomputable def board (t : Option (Tile r)) : Input (4*r) where
  graph := univ.filter fun e => e.1 < e.2 ∧ e.2 ∈ row t e.1
  simple := fun _ h => (mem_filter.mp h).2.1
  neighbors := row t
  unique := by
    intro v
    apply List.nodup_ofFn_ofInjective
    intro i j h
    exact congrArg (fun z : Label r => z.2.2) ((lab r).symm.injective h)
  exactList := by
    intro v u
    rcases lt_trichotomy v u with h|h|h
    · simp [key,min_eq_left h.le,max_eq_right h.le,h]
    · subst u
      have a : v ∉ row t v := by
        intro e
        have b := congrArg (fun z : Label r => z.2.1) ((member ..).mp e)
        cases k : (lab r v).2.1 <;> simp [next,k] at b
      simp [a,key]
    · simpa [key,min_eq_right h.le,max_eq_left h.le,h] using flip t v u

theorem degree (t : Option (Tile r)) (v : Vertex (4*r)) :
    (board t).degree v = r := by simp [Input.degree,board,row]

end Spanning.Explicit
