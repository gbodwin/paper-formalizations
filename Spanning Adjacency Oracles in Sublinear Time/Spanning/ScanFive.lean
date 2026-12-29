import Spanning.Stream

namespace Spanning
open Finset
variable {V : Type} [DecidableEq V] {x y : V}

def recorded (D : Graph V) (x y : V) := (x,y) ∈ D ∨ (y,x) ∈ D

omit [DecidableEq V] in
theorem recorded_mono {D E : Graph V} (h : D ⊆ E) (a : recorded D x y) :
    recorded E x y := a.imp (fun t => h t) (fun t => h t)

theorem scanned_five (G : Graph V) (c : V → V) (r : Records V)
    {es : List (V × V)} (mem : (x,y) ∈ es) (ne : c x ≠ c y) :
    recorded (es.foldl (record G .five c) r).dict (c x) (c y) := by
  induction es generalizing r with
  | nil => contradiction
  | cons a es ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · apply recorded_mono (build_extends G .five c (record G .five c r (x,y)) es)
      simp only [record,Mode.key,Mode.seen,ne,false_or]
      split
      · rename_i h
        unfold recorded
        exact of_decide_eq_true h
      · exact .inl (mem_insert_self ..)
    · exact ih _ later

variable [Fintype V]

def between (G : Graph V) (c : V → V) (p : V × V) (v : V) :=
  (nb G v).filter fun x => c v = p.1 ∧ c x = p.2

theorem between_sub (G : Graph V) (c : V → V) (p : V × V) (v : V) :
    between G c p v ⊆ nb G v := filter_subset _ _

theorem between_self {G : Graph V} (c : V → V) (h : (x,y) ∈ G) :
    y ∈ between G c (c x,c y) x :=
  mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Or.inl h⟩,rfl,rfl⟩

theorem found_pair {G : Graph V} {c : V → V} {p : V × V} {w : V → Finset V}
    (hit : ∃ v, ¬ Disjoint (w v) (between G c p v)) (ne : p.1 ≠ p.2) :
    recorded (build G .five c (stream w)).dict p.1 p.2 := by
  obtain ⟨v,miss⟩ := hit
  obtain ⟨u,hu,h⟩ := not_disjoint_iff.mp miss
  obtain ⟨a,b⟩ := (mem_filter.mp h).2
  rw [← a,← b]
  apply scanned_five _ _ _ (in_stream.mpr hu)
  rwa [a,b]

end Spanning
