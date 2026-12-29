import Unlayered.InCopyWalk
namespace Unlayered.Product.Config
open Grid SimpleGraph Finset Moves
open scoped Classical
noncomputable section
variable (C : Config) {a : C.Demand} {i : ℕ} {u v w : C.Node}

abbrev Record := List (Sym2 C.Node)

/-- A list of edges confined to one inner copy. -/
def Internal (u v : C.Node) (L : C.Record) :=
  ∃ o, C.Located o u ∧ C.Located o v ∧ (∀ e ∈ L, ∀ x ∈ e, C.Located o x) ∧ C.InCopyWalk u v L

theorem inner_record {L : C.Record} (h : C.Internal u v L) : C.InCopyWalk u v L :=
  h.choose_spec.2.2.2

/-- A traversal of a full subdivided edge in the forward direction.
The list records undirected edges and the two arguments give orientation. -/
def Across (u v : C.Node) (L : C.Record) :=
  ∃ a : C.Demand, ∃ i < len C.ho a, u = C.stop a i ∧ v = C.port a (i+1) ∧
    L.toFinset = C.chain a i ∧ L.length = C.m+1

theorem across_end {L : C.Record} (h : C.Across u v L) : C.Mark v := by
  obtain ⟨a,i,_,_,rfl,_⟩ := h
  exact C.port_mark a _

theorem within_nil (h : C.Core u) : C.Internal u u [] := by
  obtain ⟨o,ho⟩ := h; exact ⟨o,ho,ho,by simp,C.inCopy_nil ⟨o,ho⟩⟩

theorem join {A B : C.Record} (h : C.Internal u v A) (h' : C.Internal v w B) :
    C.Internal u w (A++B) := by
  obtain ⟨o,hu,hv,ha,pa⟩ := h
  obtain ⟨o',hv',hw,hb,pb⟩ := h'
  have := C.copy_unique hv hv'
  subst o'
  exact ⟨o,hu,hw,(fun e he => (List.mem_append.mp he).elim (ha e) (hb e)),C.inCopy_append pa pb⟩

theorem chain_full (hi : i < len C.ho a) (p : C.product.Walk u v) (hp : p.IsPath)
    (hu : u = C.stop a i ∨ u = C.port a (i+1)) (hv : v = C.stop a i ∨ v = C.port a (i+1))
    (hl : 0 < p.length) (hc : ∀ e ∈ p.edges, e ∈ C.chain a i) :
    C.Across u v p.edges ∨ C.Across v u p.edges := by
  have hn : u ≠ v := by
    rintro rfl
    exact hl.ne' (Walk.length_eq_zero_iff.mpr (Walk.isPath_iff_nil.mp hp))
  have hs : p.edges.toFinset ⊆ C.chain a i := fun _ he => hc _ (List.mem_toFinset.mp he)
  have ht : p.edges.toFinset.card = p.length := by
    rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges]
  have hb := C.bound hi p hc
  obtain ⟨ho,he⟩ := C.end_pos hi
  have hcase : (u = C.stop a i ∧ v = C.port a (i+1)) ∨
      (v = C.stop a i ∧ u = C.port a (i+1)) := by grind
  have hlen : C.m+1 ≤ p.length := by
    rcases hcase with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [congrArg (C.position a i) h₁,congrArg (C.position a i) h₂,ho,he] at hb <;> omega
  have hf := eq_of_subset_of_card_le hs (by rw [C.chain_card hi,ht];exact hlen)
  have hd : p.edges.length = C.m+1 := by rw [Walk.length_edges,← ht,hf,C.chain_card hi]
  exact hcase.imp (fun h => ⟨a,i,hi,h.1,h.2,hf,hd⟩) (fun h => ⟨a,i,hi,h.1,h.2,hf,hd⟩)

theorem block_ends {e : Sym2 C.Node} (h : e ∈ C.block a i) :
    ∀ x ∈ e, C.Located (C.loc a i) x := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  intro x hx
  rcases Sym2.mem_iff.mp hx with rfl|rfl <;> exact ⟨_,rfl⟩

theorem segment (p : C.product.Walk u v) (hp : p.IsPath) (h : IsMove C.Core p) :
    C.Internal u v p.edges ∨ C.Across u v p.edges ∨ C.Across v u p.edges := by
  obtain ⟨hu,hv,hl,hh⟩ := h
  cases p with
  | nil => simp at hl
  | @cons u w v e p =>
    rw [Walk.support_cons,List.dropLast_cons_of_ne_nil p.support_ne_nil,List.tail_cons] at hh
    have hm : s(u,w) ∈ edges C.product := by rw [edges,mem_edgeFinset,mem_edgeSet];exact e
    rw [C.partition] at hm
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hm
    obtain ⟨i,hi,ha⟩ := mem_biUnion.mp ha
    have hi' := mem_range.mp hi
    rcases mem_union.mp ha with hb|hb
    · have ht := C.block_ends hb
      have hw := ht w (Sym2.mem_mk_right ..)
      cases p with
      | nil =>
        left
        refine ⟨_,ht u (Sym2.mem_mk_left ..),hw,?_,C.inCopy_one hb⟩
        intro f hf
        simp at hf
        subst f;exact ht
      | cons e' q =>
        exact (hh _ (by rw [Walk.support_cons,List.dropLast_cons_of_ne_nil q.support_ne_nil]
                        exact List.mem_cons_self) ⟨_,hw⟩).elim
    right
    have hc : ∀ f ∈ (Walk.cons e p).edges, f ∈ C.chain a i := by
      intro f hf
      rw [Walk.edges_cons,List.mem_cons] at hf
      exact hf.elim (fun he => he.symm ▸ hb) (C.follow hi' p hb hh f)
    apply C.chain_full hi' _ hp (C.end_of_link hb hu) _ hl hc
    cases he : (Walk.cons e p).reverse with
    | nil =>
      have hz := congrArg Walk.length he
      simp at hz
    | @cons v x u h' q =>
      have hm' : s(v,x) ∈ (Walk.cons e p).edges := by
        have : s(v,x) ∈ (Walk.cons e p).reverse.edges := by
          rw [he,Walk.edges_cons];exact List.mem_cons_self
        simpa only [Walk.edges_reverse,List.mem_reverse] using this
      exact C.end_of_link (hc _ hm') hv

end
end Unlayered.Product.Config
