import PathDiscrepancy.ChoosePath

/-! Every live candidate is a walk to its indexed destination. -/
namespace PathDiscrepancy.Search
open Ordered
variable {V R : Type*} [CommRing R] [LinearOrder R] [DecidableEq V]
variable {a : V → V → Prop} [DecidableRel a] {s t : V} {p : List V}
variable {T : List (List V)} {h : ℕ}

def Valid (a : V → V → Prop) (t : V) (h : ℕ) (T : List (List V)) :=
  ∀ p ∈ T, p ≠ [] → p.length ≤ h ∧ ∃ x, route a x t p

theorem choices_valid (ht : Valid a t h T) (hp : p ∈ choices a s t T) (ne : p ≠ []) :
    p.length ≤ h+1 ∧ route a s t p := by
  rcases List.mem_cons.mp hp with eq|m
  · by_cases z : s = t
    · subst t
      simp only [ite_true] at eq
      subst p
      exact ⟨by simp, rfl,rfl,.singleton _⟩
    simp [z,ne] at eq
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
  cases q with
  | nil => exact (ne rfl).elim
  | cons y ys =>
    obtain ⟨bound,_,_,last,chain⟩ := ht _ hq (List.cons_ne_nil _ _)
    rw [offer] at ne ⊢
    split
    · rename_i edge
      exact ⟨Nat.succ_le_succ bound,rfl,by simpa using last,
        List.isChain_cons_cons.mpr ⟨edge,chain⟩⟩
    split at ne <;> contradiction

theorem advance_valid (w : V → V → R) (ht : Valid a t h T)
    (ne : advance a w t T s ≠ []) :
    (advance a w t T s).length ≤ h+1 ∧ route a s t (advance a w t T s) :=
  choices_valid ht (picked ne) ne

theorem layer_valid (a : V → V → Prop) [DecidableRel a] (w : V → V → R)
    (L : List V) (t : V) (h : ℕ) : Valid a t h (layer a w L t h) := by
  induction h with
  | zero => simp [layer,Valid]
  | succ h ih =>
    intro p hp ne
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
    have ok := advance_valid w ih ne
    exact ⟨ok.1,x,ok.2⟩

end PathDiscrepancy.Search
