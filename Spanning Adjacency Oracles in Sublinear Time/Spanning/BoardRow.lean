import Spanning.BoardLayout

namespace Spanning.Lower.Exposure.Layout
open Finset
variable {n b s h : ℕ} {V : Type} (L : Layout n b V s)

theorem incidence (j : Fin b) (a r : PortPair V s) {u v : Vertex n}
    (eq : key (L.edge j a r).1 (L.edge j a r).2 = key u v) :
    L.owner u = (j,a.1) ∨ L.owner u = (j,r.1) := by
  rcases Frame.key_cases eq with x|x
  · rw [← x.1]
    unfold edge
    split <;> simp [wire,L.on_label]
  · rw [← x.2]
    unfold edge
    split <;> simp [wire,L.on_label]

theorem mate_equal (X Y : Board b V s) (j : Fin b) (a : PortPair V s) {u v : Vertex n}
    (eq : L.image X (j,a) = key u v)
    (same : (X (L.owner u).1).M.row (L.owner u).2 =
      (Y (L.owner u).1).M.row (L.owner u).2) :
    reply a (X j) = reply a (Y j) := by
  rcases L.incidence j a (reply a (X j)) eq with m|m
  · rw [m] at same
    exact congrFun same a.2
  · rw [m] at same
    have k : (X j).M.mate ((X j).M.mate a) = (Y j).M.mate ((X j).M.mate a) :=
      congrFun same ((X j).M.mate a).2
    rw [Matching.inv] at k
    have w := congrArg (Y j).M.mate k
    rw [Matching.inv] at w
    exact w.symm

variable [Fintype V]

theorem subset_row (X Y : Board b V s) {u v : Vertex n}
    (same : (X (L.owner u).1).M.row (L.owner u).2 =
      (Y (L.owner u).1).M.row (L.owner u).2)
    (m : key u v ∈ L.graph X) : key u v ∈ L.graph Y := by
  obtain ⟨⟨j,a⟩,_,eq⟩ := mem_image.mp m
  have w := L.mate_equal X Y j a eq same
  refine mem_image.mpr ⟨(j,a),mem_univ _,?_⟩
  simp only [image,w] at eq ⊢
  exact eq

noncomputable def input (X : Board b V s) : Input n where
  graph := L.graph X
  simple := L.simple X
  neighbors := raw (L.graph X)
  unique _ := nodup_toList _
  exactList := raw_mem _

theorem agrees (X Y : Board b V s) {u : Vertex n}
    (same : (X (L.owner u).1).M.row (L.owner u).2 =
      (Y (L.owner u).1).M.row (L.owner u).2) (v : Vertex n) :
    key u v ∈ (L.input X).graph ↔ key u v ∈ (L.input Y).graph :=
  ⟨L.subset_row X Y same,L.subset_row Y X same.symm⟩

theorem list_equal (X Y : Board b V s) {u : Vertex n}
    (same : (X (L.owner u).1).M.row (L.owner u).2 =
      (Y (L.owner u).1).M.row (L.owner u).2) :
    (L.input X).neighbors u = (L.input Y).neighbors u := by
  change raw (L.input X).graph u = raw (L.input Y).graph u
  unfold raw
  congr 1
  ext v
  simp only [mem_filter,L.agrees X Y same v]

def row (p : Probe n) := L.owner (Matching.atVertex p)

theorem local_read (X Y : Board b V s) (p : Probe n)
    (same : (X (L.row p).1).M.row (L.row p).2 = (Y (L.row p).1).M.row (L.row p).2) :
    (L.input X).reply p = (L.input Y).reply p := by
  cases p with
  | degree u =>
    simp only [Input.reply,Input.degree,L.list_equal X Y (u := u) same]
  | entry u i =>
    simp only [Input.reply,Input.entry,L.list_equal X Y (u := u) same]
  | matrix u v =>
    simp only [Input.reply,Input.adj,L.agrees X Y (u := u) same v]

end Spanning.Lower.Exposure.Layout

namespace Spanning.Lower.Exposure.Layout
open Finset
variable {n b s h : ℕ} {V : Type} (L : Layout n b V s)

def color (j : Fin b) (c : V → Bool) (x : Vertex n) :=
  if (L.owner x).1 = j then c (L.owner x).2 else false

theorem label_color (j k : Fin b) (c : V → Bool) (v : V) (t : Bool) (i : Fin s) :
    L.color j c (L.label (k,v,t,i)) = if k = j then c v else false := by
  simp only [color,L.on_label]

theorem edge_cut (j k : Fin b) (c : V → Bool) (a r : PortPair V s) :
    L.color j c (L.edge k a r).1 ≠ L.color j c (L.edge k a r).2 ↔
      k = j ∧ c a.1 ≠ c r.1 := by
  unfold edge
  split <;> by_cases e : k = j <;> simp [wire,label_color,e,ne_comm]

theorem swap_edge (j : Fin b) (a r : PortPair V s) (ar : a ≠ r) :
    L.edge j r a = L.edge j a r := by
  have ne : L.rank a ≠ L.rank r := fun e => ar (L.rank.injective e)
  rcases lt_or_gt_of_ne ne with u|u <;> simp [edge,u,not_lt_of_ge u.le]

variable [Fintype V]

theorem bridge (X : Board b V s) (j : Fin b) (a r : PortPair V s)
    (m : X j ∈ law a r h true) :
    ∃ c : Vertex n → Bool, cross (L.input X).graph c =
      {key (L.edge j a r).1 (L.edge j a r).2} := by
  have u := law_mate m
  obtain ⟨⟨diff,mono,_⟩,_⟩ := (in_cloud _ _ _).mp m
  let c := (X j).color
  change c a.1 ≠ c r.1 at diff
  refine ⟨L.color j c,?_⟩
  ext z
  rw [cross,mem_filter,mem_singleton]
  constructor
  · rintro ⟨mem,sep⟩
    obtain ⟨⟨k,x⟩,_,rfl⟩ := mem_image.mp mem
    simp only [image,Packed.key_cut,L.edge_cut] at sep
    obtain ⟨rfl,t⟩ := sep
    by_cases e : x = a
    · simp [image,e,reply,u]
    by_cases v : x = r
    · have back : (X k).M.mate r = a := by rw [← u,Matching.inv]
      have ar : a ≠ r := u ▸ (X k).M.ne a
      simp [image,v,reply,back,L.swap_edge k a r ar]
    exact (t (mono x e v)).elim
  · rintro rfl
    constructor
    · refine mem_image.mpr ⟨(j,a),mem_univ _,?_⟩
      simp [image,reply,u]
    · rw [Packed.key_cut,L.edge_cut]
      exact ⟨rfl,diff⟩

noncomputable def blocks (h : ℕ) : Blocks n b V s h where
  input := L.input
  row := L.row
  local_read := L.local_read
  edge := L.edge
  sparse := L.sparse
  bridge := L.bridge

end Spanning.Lower.Exposure.Layout
