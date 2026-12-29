import PathDiscrepancy.Budget
import Mathlib.Data.Sym.Sym2
import PathDiscrepancy.Vertex

/-! One column per undirected edge. The list of retained unordered pairs
inherits the interval result without choosing an orientation per row. -/
namespace PathDiscrepancy.Edges
open Finset
universe u
variable {V : Type u} [DecidableEq V]

def key (e : V × V) : Sym2 V := s(e.1,e.2)
def edges (q : List V) : List (Sym2 V) := (pairs q).map key
def row (q : List V) := (edges q).toFinset

theorem mem_row (q : List V) (e : V × V) : key e ∈ row q ↔ uses q e := by
  simp only [row,List.mem_toFinset,edges,List.mem_map,key,Sym2.mk_eq_mk_iff,uses,decide_eq_true_eq]
  constructor
  · rintro ⟨z,h,rfl|rfl⟩
    · exact .inl h
    · exact .inr h
  rintro (h|h)
  · exact ⟨e,h,.inl rfl⟩
  · exact ⟨e.swap,h,.inr rfl⟩

omit [DecidableEq V] in
theorem simple {q : List V} (nd : q.Nodup) : (edges q).Nodup := by
  classical
  induction q with
  | nil => simp [edges,pairs]
  | cons x t ih =>
    cases t with
    | nil => simp [edges,pairs]
    | cons y t =>
      refine List.nodup_cons.mpr ⟨?_,ih nd.tail⟩
      intro h
      have used := (mem_row (y::t) (x,y)).mp (List.mem_toFinset.mpr h)
      exact (List.nodup_cons.mp nd).1 (uses_ends used).1

variable {P C : Finset (List V)} {Y : Finset V} {k : ℕ}

def ground (P : Finset (List V)) := P.biUnion row

theorem bundle_interval (hc : Undirected P) (R : Finset (Sym2 V)) (real : R ⊆ ground P)
    (b q : List V) (nd : b.Nodup) (hq : q ∈ P) (seg : retain q.toFinset b <:+: b) :
    retain (row q) (retain R (edges b)) <:+: retain R (edges b) := by
  let F := (pairs b).toFinset.filter (fun e => key e ∈ R)
  have support : ∀ e ∈ F, ∃ p ∈ P, uses p e := by
    intro e he
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp (real (mem_filter.mp he).2)
    exact ⟨p,hp,(mem_row _ _).mp h⟩
  have eq : retain R (edges b) = (retain F (pairs b)).map key := by
    unfold edges retain
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro e he
    simp [F,he]
  have test : (fun e => decide (key e ∈ row q)) = uses q := by
    funext e
    simp [mem_row]
  rw [eq,retain,List.filter_map]
  change List.map key (List.filter (fun e => decide (key e ∈ row q)) _) <:+: _
  rw [test]
  exact (retained_interval hc.edge F support b q nd hq seg).map key

theorem separated (cover : Cover P Y k C) :
    (C : Set (List V)).PairwiseDisjoint row := by
  intro b hb a ha ne
  apply disjoint_left.mpr
  intro z hz hza
  obtain ⟨e,_,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
  change key e = z at eq
  subst z
  exact disjoint_left.mp (cover.disjoint hb ha ne)
    (List.mem_toFinset.mpr (uses_ends ((mem_row _ _).mp hz)).1)
    (List.mem_toFinset.mpr (uses_ends ((mem_row _ _).mp hza)).1)

theorem internal_pair (cover : Cover P Y k C) (hc : Undirected P) {b q : List V}
    (hb : b ∈ C) (hq : q ∈ P) {e : V × V} (he : e ∈ pairs q)
    (hu : e.1 ∈ b) (hv : e.2 ∈ b) : key e ∈ row b := by
  obtain ⟨p,hp,Z,_,_,_,rfl⟩ := cover.blocks _ hb
  obtain ⟨up,uz⟩ := List.mem_filter.mp hu
  obtain ⟨vp,vz⟩ := List.mem_filter.mp hv
  have used := hc.edge q hq p hp e (by simp [uses,he]) up vp
  apply (mem_row _ _).mpr
  apply decide_eq_true
  rcases of_decide_eq_true used with h|h
  · exact .inl (retained_pair h (of_decide_eq_true uz) (of_decide_eq_true vz))
  · exact .inr (retained_pair h (of_decide_eq_true vz) (of_decide_eq_true uz))

theorem outside (cover : Cover P Y k C) (hc : Undirected P)
    {q : List V} (hq : q ∈ P) (sub : q.toFinset ⊆ Y) :
    (row q \ ground C).card ≤ (leftover q Y C).card := by
  apply le_trans _ (card_image_le (f := key))
  apply card_le_card
  intro z hz
  obtain ⟨h,zout⟩ := mem_sdiff.mp hz
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  have ends := ((pair_mem _ _).mp he).subset
  refine mem_image.mpr ⟨e,mem_filter.mpr ⟨List.mem_toFinset.mpr he,
    sub (List.mem_toFinset.mpr (ends (by simp))),sub (List.mem_toFinset.mpr (ends (by simp))),?_⟩,rfl⟩
  exact fun b hb both => zout (mem_biUnion.mpr ⟨b,hb,internal_pair cover hc hb hq he both.1 both.2⟩)

end PathDiscrepancy.Edges
