import PathDiscrepancy.Clean
import PathDiscrepancy.Consistency

/-! Input is a vertex enumeration, adjacency decision procedure and edge
weights. No enumeration of walks or input path table is needed. -/
namespace PathDiscrepancy.Search
open Ordered Finset
variable {V R : Type*} [DecidableEq V] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {a : V → V → Prop} [DecidableRel a] {w : V → V → R} {s t : V} {p L : List V}

def path (a : V → V → Prop) [DecidableRel a] (w : V → V → R)
    (L : List V) (s t : V) := clean (solve a w L L.length s t)

def rows (a : V → V → Prop) [DecidableRel a] (w : V → V → R)
    (L : List V) := L.flatMap fun x => L.map fun y => path a w L x y

omit [IsStrictOrderedRing R] in
theorem row_count (a : V → V → Prop) [DecidableRel a] (w : V → V → R) (L : List V) :
    (rows a w L).length = L.length^2 := by
  have count (K : List V) :
      (K.flatMap fun x => L.map fun y => path a w L x y).length = K.length * L.length := by
    induction K with
    | nil => simp
    | cons x xs ih => simp only [List.flatMap_cons,List.length_append,List.length_map,
        List.length_cons,ih,Nat.succ_mul]; omega
  rw [rows,count,pow_two]

omit [IsStrictOrderedRing R] in
theorem row_set [Fintype V] (all : ∀ v, v ∈ L) :
    (rows a w L).toFinset = pathSet (path a w L) := by
  ext p
  simp only [List.mem_toFinset,rows,List.mem_flatMap,List.mem_map,pathSet_iff,all,true_and]

theorem shortest (all : ∀ v, v ∈ L) (nn : NoNegative a w)
    (reach : ∃ q, route a s t q) : Shortest a w s t (path a w L s t) := by
  have len : ∀ q : List V, q.Nodup → q.length ≤ L.length+1 := by
    intro q nq
    have sub : q.toFinset ⊆ L.toFinset := fun x _ => List.mem_toFinset.mpr (all x)
    rw [← List.toFinset_card_of_nodup nq]
    exact Nat.le_succ_of_le ((card_le_card sub).trans (List.toFinset_card_le _))
  obtain ⟨p,hp⟩ := reach
  obtain ⟨q,hq,nq,_⟩ := simplify_walk nn hp
  have ne := (compete all w hq L.length (len q nq)).1
  have live := (advance_valid w (layer_valid a w L t L.length) (s := s) ne).2
  obtain ⟨ok,nd,le⟩ := clean_spec nn live
  refine ⟨ok,nd,?_⟩
  intro r hr
  obtain ⟨u,hu,nu,low,_⟩ := simplify_walk nn hr
  exact le.trans (((compete all w hu L.length (len u nu)).2).trans low)

theorem unique (all : ∀ v, v ∈ L) (nn : NoNegative a w) (hp : uniqueSimple a w s t p) :
    path a w L s t = p :=
  (shortest all nn ⟨_,hp.1⟩).eq_of_unique hp

theorem correct [Fintype V] (all : ∀ v, v ∈ L) (nn : NoNegative a w)
    (exists_unique : ∀ x y, ∃ q, uniqueSimple a w x y q)
    (sym : ∀ x y, a x y → a y x) (ws : ∀ x y, w x y = w y x) :
    (∀ x y, uniqueSimple a w x y (path a w L x y)) ∧
    consistent (rows a w L).toFinset (path a w L) ∧ Undirected (rows a w L).toFinset := by
  have ge : ∀ x y, uniqueSimple a w x y (path a w L x y) := by
    intro x y
    obtain ⟨p,hp⟩ := exists_unique x y
    rw [unique all nn hp]
    exact hp
  have reach : ∀ x y, ∃ q, route a x y q := fun x y => ⟨_,(ge x y).1⟩
  obtain ⟨T,_,dir,keep,und⟩ := consistent_choices nn reach
  have eq : T = path a w L := funext fun x => funext fun y => keep x y _ (ge x y)
  subst T
  rw [row_set all]
  exact ⟨ge,dir,und sym ws⟩

end PathDiscrepancy.Search
