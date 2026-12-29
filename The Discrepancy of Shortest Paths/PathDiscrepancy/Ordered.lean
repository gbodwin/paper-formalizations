import PathDiscrepancy.Lower
import PathDiscrepancy.Retained
import Mathlib.Data.Finset.Prod

/-! Approved ordered split for §§3, 7 and 9. Vertices with flag false are in,
those with flag true are out. An undirected edge is indexed by (in vertex, out vertex).
Only one connector per increasing base edge is present. -/
namespace PathDiscrepancy.Ordered
open Finset
variable {V I : Type*}

def adj (E : Finset (V × V)) (a b : V × Bool) : Prop :=
  if a.2 then b.2 = false ∧ (b.1,a.1) ∈ E
  else b.2 = true ∧ (a.1,b.1) ∈ E

theorem symm (E : Finset (V × V)) (a b : V × Bool) : adj E a b ↔ adj E b a := by
  cases a with | mk x s =>
    cases b with | mk y t => cases s <;> cases t <;> simp [adj]

theorem bipartite (E : Finset (V × V)) (a b : V × Bool) (h : adj E a b) : a.2 ≠ b.2 := by
  cases a with | mk x s =>
    cases b with | mk y t => cases s <;> cases t <;> simp_all [adj]

variable [DecidableEq V]

def internal (S : Finset V) := S.image (fun x => (x,x))

def splitEdges (S : Finset V) (base : Finset (V × V)) (level : V → ℕ) :=
  internal S ∪ (base.filter (fun e => level e.1 < level e.2)).image Prod.swap

def lift (p : List V) := p.flatMap fun x => [(x,false),(x,true)]

def along (E : Finset (V × V)) (level : V → ℕ) (p : List V) :=
  p.IsChain (fun x y => (x,y) ∈ E ∧ level x < level y)

def row (p : List V) := internal p.toFinset ∪ (pairs p).toFinset.image Prod.swap

@[simp] theorem internal_iff (S : Finset V) (x y : V) :
    (x,y) ∈ internal S ↔ x = y ∧ x ∈ S := by
  simp only [internal, mem_image, Prod.mk.injEq]
  grind

theorem lifted_walk (S : Finset V) (E : Finset (V × V)) (level : V → ℕ)
    (p : List V) (inside : p.toFinset ⊆ S) (chain : along E level p) :
    (lift p).IsChain (adj (splitEdges S E level)) := by
  induction p with
  | nil => exact .nil
  | cons x t ih =>
    have hx : x ∈ S := inside (by simp)
    have first : adj (splitEdges S E level) (x,false) (x,true) := by
      simp [adj, splitEdges, hx]
    cases t with
    | nil => exact List.isChain_cons_cons.mpr ⟨first,.singleton _⟩
    | cons y t =>
      obtain ⟨xy,more⟩ := List.isChain_cons_cons.mp chain
      have second : adj (splitEdges S E level) (x,true) (y,false) := by
        change false = false ∧ (y,x) ∈ splitEdges S E level
        exact ⟨rfl, mem_union.mpr (.inr (mem_image.mpr ⟨(x,y),mem_filter.mpr xy,rfl⟩))⟩
      have sub : (y::t).toFinset ⊆ S := by
        intro v hv
        exact inside (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hv)))
      exact List.isChain_cons_cons.mpr ⟨first,List.isChain_cons_cons.mpr ⟨second,ih sub more⟩⟩

/-- Edges read from the actual lifted sequence, in bipartite endpoint order. -/
def readEdge (e : (V × Bool) × (V × Bool)) :=
  if e.1.2 then (e.2.1,e.1.1) else (e.1.1,e.2.1)

theorem lift_incidence (p : List V) : (pairs (lift p)).toFinset.image readEdge = row p := by
  induction p with
  | nil => simp [lift, pairs, row, internal]
  | cons x t ih =>
    cases t with
    | nil => simp [lift, pairs, row, internal,readEdge]
    | cons y t =>
      have e : pairs (lift (x::y::t)) =
          ((x,false),(x,true)) :: ((x,true),(y,false)) :: pairs (lift (y::t)) := rfl
      rw [e, List.toFinset_cons, List.toFinset_cons, image_insert, image_insert, ih]
      change insert (x,x) (insert (y,x) (row (y::t))) = _
      unfold row internal
      rw [show pairs (x::y::t) = (x,y)::pairs (y::t) from rfl]
      simp only [List.toFinset_cons, image_insert]
      ext z
      simp only [mem_insert,mem_union,Prod.swap_prod_mk]
      tauto

theorem internal_row (p : List V) (x : V) : (x,x) ∈ row p ↔ x ∈ p := by
  rw [row, mem_union,internal_iff]
  constructor
  · rintro (h|h)
    · exact List.mem_toFinset.mp h.2
    · obtain ⟨⟨a,b⟩, hab, e⟩ := mem_image.mp h
      have : a = x := congrArg Prod.snd e
      subst a
      exact ((pair_mem _ _).mp (List.mem_toFinset.mp hab)).subset (by simp)
  · exact fun hx => Or.inl ⟨rfl,List.mem_toFinset.mpr hx⟩

theorem lift_answer (Y : Finset V) (p : List V) (c : V × V → Bool) :
    linearAnswer (internal Y) (row p) c =
      linearAnswer Y p.toFinset (fun x => c (x,x)) := by
  unfold linearAnswer internal
  rw [sum_image (by intro x _ y _ e; exact congrArg Prod.fst e)]
  exact sum_congr rfl fun x _ => by simp [incidence,internal_row]

/-- The vertex restriction witnessing the lower bound transfers to internal
edges on the actual lifted paths, with doubled vertex count. -/
theorem edge_witness {P : Finset I} {S : Finset V} (paths : I → List V)
    (base : Finset (V × V)) (level : V → ℕ) {n B : ℕ}
    (hard : lowerWitness P S (fun i => (paths i).toFinset) n B) :
    lowerWitness P (splitEdges S base level)
      (fun i => (pairs (lift (paths i))).toFinset.image readEdge) n B := by
  obtain ⟨Y,hY,h⟩ := hard
  refine ⟨internal Y, ?_, ?_⟩
  · exact (image_mono (fun x => (x,x)) hY).trans subset_union_left
  · intro c
    obtain ⟨i,hi,lb⟩ := h (fun x => c (x,x))
    refine ⟨i,hi,?_⟩
    simpa only [lift_incidence, lift_answer] using lb

end PathDiscrepancy.Ordered
