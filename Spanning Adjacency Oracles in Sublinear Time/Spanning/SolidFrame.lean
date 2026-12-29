import Spanning.BoardRow
import Spanning.SolidSwap

namespace Spanning.Lower.Exposure.Layout
open Finset
variable {n b s h : ℕ} {V : Type} (L : Layout n b V s) (r : Vertex n) (i : Fin s)

/-- Join each group of labels to one representative. The gate in every
block is the second coordinate assigned to the extra root by the layout. -/
def hub (z : Fin b × V) := L.label (z.1,z.2,false,i)

def gate (j : Fin b) := L.hub i (j,(L.owner r).2)

def spokes : Graph (Vertex n) :=
  ((univ.filter fun x => x ≠ L.hub i (L.owner x)).image fun x =>
    key x (L.hub i (L.owner x))) ∪
  ((univ.filter fun j => r ≠ L.gate r i j).image fun j => key r (L.gate r i j))

theorem spokes_size : (L.spokes r i).card ≤ n+b := by
  apply (card_union_le ..).trans
  exact Nat.add_le_add (card_image_le.trans ((card_le_univ _).trans (Fintype.card_fin n).le))
    (card_image_le.trans ((card_le_univ _).trans (Fintype.card_fin b).le))

theorem spokes_simple : Simple (L.spokes r i) := by
  intro e m
  rcases mem_union.mp m with t|t <;> obtain ⟨z,hz,rfl⟩ := mem_image.mp t <;>
    exact Packed.key_lt (mem_filter.mp hz).2

variable [Fintype V]

def joined (X : Board b V s) := L.graph X ∪ L.spokes r i

noncomputable def full (X : Board b V s) : Input n where
  graph := L.joined r i X
  simple := by
    intro e m
    rcases mem_union.mp m with t|t
    · exact L.simple X e t
    · exact L.spokes_simple r i e t
  neighbors := raw (L.joined r i X)
  unique _ := nodup_toList _
  exactList := raw_mem _

theorem same_row (X Y : Board b V s) {u : Vertex n}
    (same : (X (L.owner u).1).M.row (L.owner u).2 =
      (Y (L.owner u).1).M.row (L.owner u).2) (v : Vertex n) :
    key u v ∈ (L.full r i X).graph ↔ key u v ∈ (L.full r i Y).graph := by
  change key u v ∈ L.graph X ∪ _ ↔ key u v ∈ L.graph Y ∪ _
  rw [mem_union,mem_union]
  exact or_congr (L.agrees X Y same v) Iff.rfl

theorem full_list (X Y : Board b V s) {u : Vertex n}
    (same : (X (L.owner u).1).M.row (L.owner u).2 =
      (Y (L.owner u).1).M.row (L.owner u).2) :
    (L.full r i X).neighbors u = (L.full r i Y).neighbors u := by
  change raw (L.full r i X).graph u = raw (L.full r i Y).graph u
  unfold raw
  congr 1
  ext v
  simp only [mem_filter,L.same_row r i X Y same v]

theorem full_read (X Y : Board b V s) (p : Probe n)
    (same : (X (L.row p).1).M.row (L.row p).2 = (Y (L.row p).1).M.row (L.row p).2) :
    (L.full r i X).reply p = (L.full r i Y).reply p := by
  cases p with
  | degree u =>
    simp only [Input.reply,Input.degree,L.full_list r i X Y (u := u) same]
  | entry u j =>
    simp only [Input.reply,Input.entry,L.full_list r i X Y (u := u) same]
  | matrix u v =>
    simp only [Input.reply,Input.adj,L.same_row r i X Y (u := u) same v]

omit [Fintype V] in
theorem equal_spokes (j : Fin b) (c : V → Bool) (base : c (L.owner r).2 = false)
    (z : Vertex n × Vertex n) (m : z ∈ L.spokes r i) :
    L.color j c z.1 = L.color j c z.2 := by
  rcases mem_union.mp m with t|t <;> obtain ⟨x,_,rfl⟩ := mem_image.mp t <;>
    by_contra d <;> have f := (Packed.key_cut _ _ _).mp d <;>
    simp [gate,hub,color,L.on_label,base] at f

theorem full_bridge (X : Board b V s) (j : Fin b) (a u : PortPair V s)
    (m : X j ∈ law a u h true) :
    ∃ c : Vertex n → Bool, cross (L.full r i X).graph c =
      {key (L.edge j a u).1 (L.edge j a u).2} := by
  have pair := law_mate m
  obtain ⟨⟨diff,mono,_⟩,_⟩ := (in_cloud _ _ _).mp m
  let f := (X j).color
  let c := fun x => decide (f x ≠ f (L.owner r).2)
  have base : c (L.owner r).2 = false := by simp [c]
  have inject (v w : V) (d : f v ≠ f w) : c v ≠ c w := by
    have aux : ∀ x y z : Bool, x ≠ y → decide (x ≠ z) ≠ decide (y ≠ z) := by decide
    exact aux _ _ _ d
  refine ⟨L.color j c,?_⟩
  ext z
  rw [cross,mem_filter,mem_singleton]
  constructor
  · rintro ⟨mem,sep⟩
    rcases mem_union.mp mem with g|g
    · obtain ⟨⟨k,x⟩,_,rfl⟩ := mem_image.mp g
      simp only [image,Packed.key_cut,L.edge_cut] at sep
      obtain ⟨rfl,t⟩ := sep
      by_cases e : x = a
      · simp [image,e,reply,pair]
      by_cases v : x = u
      · have back : (X k).M.mate u = a := by rw [← pair,Matching.inv]
        have ar : a ≠ u := pair ▸ (X k).M.ne a
        simp [image,v,reply,back,L.swap_edge k a u ar]
      have eq : f x.1 = f (reply x (X k)).1 := mono x e v
      exact (t (by unfold c;rw [eq])).elim
    · exact (sep (L.equal_spokes r i j c base z g)).elim
  · rintro rfl
    constructor
    · apply mem_union_left
      refine mem_image.mpr ⟨(j,a),mem_univ _,?_⟩
      simp [image,reply,pair]
    · rw [Packed.key_cut,L.edge_cut]
      exact ⟨rfl,inject _ _ diff⟩

noncomputable def joinedBlocks (h : ℕ) : Blocks n b V s h where
  input := L.full r i
  row := L.row
  local_read := L.full_read r i
  edge := L.edge
  sparse := L.sparse
  bridge := L.full_bridge r i

end Spanning.Lower.Exposure.Layout
