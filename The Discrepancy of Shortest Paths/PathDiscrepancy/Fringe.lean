import PathDiscrepancy.Graphs

/-! New argument for Table 1. Many endpoints witness the same row
to within a prescribed number of active edges. -/
namespace PathDiscrepancy.Packing
open Finset Ordered Edges
variable {V : Type*} [DecidableEq V] {p q : List V}

def active (A : Finset (Sym2 V)) (p : List V) := A ∩ Edges.row p

theorem reverse_row (p : List V) : Edges.row p.reverse = Edges.row p := by
  have flip : ∀ q : List V, Edges.row q ⊆ Edges.row q.reverse := by
    intro q e he
    obtain ⟨⟨x,y⟩,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    have seg : [x,y] <:+: q := (pair_mem _ _).mp m
    have rev : [y,x] <:+: q.reverse := by
      obtain ⟨a,b,rfl⟩ := seg
      exact ⟨b.reverse,a.reverse,by simp⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨(y,x),(pair_mem _ _).mpr rev,by simp [key]⟩)
  exact Subset.antisymm (by simpa using flip p.reverse) (flip p)

theorem inside (A : Finset (Sym2 V)) (h : q <:+: p) : active A q ⊆ active A p := by
  intro e he
  obtain ⟨m,g⟩ := mem_inter.mp he
  obtain ⟨u,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp g)
  exact mem_inter.mpr ⟨m,List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨u,(pairs_infix h).subset hq,rfl⟩)⟩

theorem one_more (A : Finset (Sym2 V)) (x : V) (p : List V) :
    (active A (x::p)).card ≤ (active A p).card + 1 := by
  cases p with
  | nil => simp [active,Edges.row,edges,pairs]
  | cons y ys =>
    apply le_trans _ (card_insert_le (key (x,y)) (active A (y::ys)))
    apply card_le_card
    intro e h
    obtain ⟨a,b⟩ := mem_inter.mp h
    change e ∈ (key (x,y)::edges (y::ys)).toFinset at b
    rw [List.toFinset_cons] at b
    exact mem_insert.mpr ((mem_insert.mp b).imp_right fun m => mem_inter.mpr ⟨a,m⟩)

theorem fringe (A : Finset (Sym2 V)) (t : ℕ) (nd : p.Nodup) (sz : t ≤ (active A p).card) :
    ∃ F : Finset V, F ⊆ p.toFinset ∧ F.card = t ∧ ∀ x ∈ F,
      ∃ q : List V, q <:+ p ∧ q.head? = some x ∧ (active A p).card ≤ (active A q).card + t := by
  induction t generalizing p with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ t ih =>
    cases p with
    | nil => simp [active,Edges.row,edges,pairs] at sz
    | cons x p =>
      have plus := one_more A x p
      obtain ⟨F,sub,card,test⟩ := ih (p := p) nd.tail (by omega)
      have miss : x ∉ F := fun h => (List.nodup_cons.mp nd).1 (List.mem_toFinset.mp (sub h))
      refine ⟨insert x F,by rw [List.toFinset_cons]; exact insert_subset_insert x sub,
        by rw [card_insert_of_notMem miss,card],?_⟩
      intro y hy
      rcases mem_insert.mp hy with rfl|m
      · exact ⟨y::p,⟨[],rfl⟩,rfl,Nat.le_add_right _ _⟩
      obtain ⟨q,hq,head,b⟩ := test _ m
      exact ⟨q,hq.trans ⟨[x],rfl⟩,head,by omega⟩

end PathDiscrepancy.Packing
