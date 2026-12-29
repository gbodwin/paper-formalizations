import PathDiscrepancy.TiedPaths
import PathDiscrepancy.Shatter

/-! Consistent all-pairs choices for Definition 3.1, with original
weights, zero-cost cycles and asymmetric directed arcs allowed. -/
namespace PathDiscrepancy.Ordered
open Finset
variable {V R : Type*} [DecidableEq V] [Fintype V] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {a : V → V → Prop} {w : V → V → R}

def pathSet (T : V → V → List V) := (univ : Finset (V × V)).image (fun e => T e.1 e.2)

theorem pathSet_iff (T : V → V → List V) (p : List V) :
    p ∈ pathSet T ↔ ∃ x y, T x y = p := by simp [pathSet]

theorem selector {T : V → V → List V}
    (geo : ∀ x y, Geodesic a w (T x y))
    (ends : ∀ x y, Ends (T x y) x y) : consistent (pathSet T) T := by
  constructor
  · intro p hp
    obtain ⟨x,y,rfl⟩ := (pathSet_iff _ _).mp hp
    exact (geo x y).simple
  constructor
  · intro x
    have nd := (geo x x).simple
    have last := (ends x x).2
    obtain ⟨b,eq⟩ := List.head?_eq_some_iff.mp (ends x x).1
    rw [eq] at nd last ⊢
    cases b with
    | nil => rfl
    | cons y ys =>
      rw [List.getLast?_cons_cons] at last
      obtain ⟨z,h⟩ := List.getLast?_eq_some_iff.mp last
      exact ((List.nodup_cons.mp nd).1 (by rw [h]; simp)).elim
  intro l r b u v hp
  obtain ⟨x,y,eq⟩ := (pathSet_iff _ _).mp hp
  have inf : u::(b++[v]) <:+: T x y := ⟨l,r,by simp [eq]⟩
  exact (geo u v).eq ((geo x y).infix inf) (ends u v).1 (ends u v).2 rfl
    (List.getLast?_eq_some_iff.mpr ⟨u::b,rfl⟩)

theorem consistent_choices (nn : NoNegative a w) (reach : ∀ x y, ∃ q, route a x y q) :
    ∃ T : V → V → List V,
      (∀ x y, Shortest a w x y (T x y)) ∧ consistent (pathSet T) T ∧
      (∀ x y p, uniqueSimple a w x y p → T x y = p) ∧
      ((∀ u v, a u v → a v u) → (∀ u v, w u v = w v u) → Undirected (pathSet T)) := by
  obtain ⟨d,hd⟩ := resolve nn
  choose T ht using fun x y => hd.exists_path (reach x y)
  have g := fun x y => hd.geodesic (ht x y)
  have h := fun x y => hd.shortest nn (ht x y)
  refine ⟨T,h,selector g (fun x y => ⟨(ht x y).1.1,(ht x y).1.2.1⟩),
    fun x y _ hp => (h x y).eq_of_unique hp,?_⟩
  intro sym ws
  have all : ∀ p ∈ pathSet T, Geodesic a d p := by
    intro p hp
    obtain ⟨x,y,rfl⟩ := (pathSet_iff _ _).mp hp
    exact g x y
  exact common all fun _ hp _ hq => symmetric_match (all _ hp) (all _ hq) sym (hd.sym ws)

end PathDiscrepancy.Ordered
