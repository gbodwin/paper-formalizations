import Spanning.Directed

namespace Spanning.Prepare
open Finset
variable {V : Type} [DecidableEq V] {G : Graph V} {c : V → V} {m : Mode}
  {xs ys : List (V × V)} {x y : V} {e : V × V}

theorem origin {d : Records V} (h : e ∈ (xs.foldl (record G m c) d).dict) :
    e ∈ d.dict ∨ ∃ p ∈ xs, c p.1 ≠ c p.2 ∧ m.key c p.1 p.2 = e := by
  induction xs generalizing d with
  | nil => exact .inl h
  | cons a xs ih =>
    rcases ih (d := record G m c d a) h with prev|⟨p,hp,ne,eq⟩
    · unfold record at prev
      dsimp only at prev
      split at prev
      · exact .inl prev
      · rename_i n
        rcases mem_insert.mp prev with eq|old
        · exact .inr ⟨a,List.mem_cons_self,fun t => n (Or.inl t),eq.symm⟩
        · exact .inl old
    · exact .inr ⟨p,List.mem_cons_of_mem _ hp,ne,eq⟩

theorem transports (sub : xs ⊆ ys) (h : e ∈ (build G m c xs).dict) :
    m.seen (build G m c ys).dict e = true := by
  obtain ⟨p,hp,ne,rfl⟩ := (origin (xs := xs) (d := ⟨spokes G c,∅⟩) (m := m) (G := G)
    (c := c) h).resolve_left (notMem_empty _)
  cases m with
  | three => exact decide_eq_true (scanned_three G c ⟨spokes G c,∅⟩ (sub hp) ne)
  | five => exact decide_eq_true (scanned_five G c ⟨spokes G c,∅⟩ (sub hp) ne)

theorem missing (sub : xs ⊆ ys)
    (a : m.key c x y ∉ (build G m c ys).dict)
    (b : m.key c y x ∉ (build G m c ys).dict) :
    m.key c x y ∉ (build G m c xs).dict := by
  intro h
  have k := transports sub h
  cases m with
  | three => exact a (of_decide_eq_true k)
  | five => exact (of_decide_eq_true k).elim a b

end Spanning.Prepare
