import Unlayered.Preservers
namespace Unlayered.Stretch
open SimpleGraph Finset
open scoped Classical
variable {V : Type} {G H : SimpleGraph V} {x y u v : V} {k : ℕ}

/-- No nonempty closed trail has at most k+1 edges. -/
def Long (G : SimpleGraph V) (k : ℕ) :=
  ∀ x (p : G.Walk x x), p.IsTrail → p.length ≤ k+1 → p.length = 0

theorem split_edge (p : G.Walk x y) (h : s(u,v) ∈ p.edges) :
    ∃ a b, s(a,b) = s(u,v) ∧ ∃ (q : G.Walk x a) (e : G.Adj a b) (r : G.Walk b y),
      p = q.append (.cons e r) := by
  induction p with
  | nil => simp at h
  | @cons x z y e p ih =>
    rw [Walk.edges_cons,List.mem_cons] at h
    rcases h with h|h
    · exact ⟨x,z,h.symm,.nil,e,p,rfl⟩
    obtain ⟨a,b,he,q,f,r,rfl⟩ := ih h
    exact ⟨a,b,he,.cons e q,f,r,by rw [Walk.cons_append]⟩

theorem remove_edge {p : H.Walk x x} (ht : p.IsTrail) (hl : p.length ≤ k+1)
    (hm : s(u,v) ∈ p.edges) (hg : ∀ e ∈ p.edges, e ≠ s(u,v) → e ∈ G.edgeSet) :
    ∃ q : G.Walk u v, q.length ≤ k := by
  obtain ⟨a,b,he,q,e,r,rfl⟩ := split_edge p hm
  rw [Walk.length_append,Walk.length_cons] at hl
  rw [Walk.isTrail_def,Walk.edges_append,Walk.edges_cons,List.nodup_append,List.nodup_cons] at ht
  have hr : ∀ f ∈ r.edges, f ∈ G.edgeSet := by
    intro f hf
    refine hg f (by simp [hf]) ?_
    rw [← he]
    exact fun h => ht.2.1.1 (h ▸ hf)
  have hq : ∀ f ∈ q.edges, f ∈ G.edgeSet := by
    intro f hf
    exact hg f (by simp [hf]) (he ▸ ht.2.2 f hf _ List.mem_cons_self)
  let w := (r.transfer G hr).append (q.transfer G hq)
  have hw : w.length ≤ k := by
    unfold w;rw [Walk.length_append,Walk.length_transfer,Walk.length_transfer];omega
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨w.reverse,by simpa using hw⟩
  · exact ⟨w,hw⟩

theorem long_insert (h : Long G k) (hd : ∀ p : G.Walk u v, k < p.length) :
    Long (G ⊔ edge u v) k := by
  intro x p ht hl
  have hg : ∀ e ∈ p.edges, e ≠ s(u,v) → e ∈ G.edgeSet := by
    intro e hm hn
    have he := p.edges_subset_edgeSet hm
    rw [edgeSet_sup,edgeSet_edge] at he
    exact he.elim id fun h => (hn h.1).elim
  by_cases hm : s(u,v) ∈ p.edges
  · obtain ⟨q,hq⟩ := remove_edge ht hl hm hg
    exact ((hd q).not_ge hq).elim
  have hv : ∀ e ∈ p.edges, e ∈ G.edgeSet :=
    fun e he => hg e he (by rintro rfl;exact hm he)
  have hh := h x (p.transfer G hv) ((Walk.isTrail_transfer ..).mpr ht)
    (by rw [Walk.length_transfer];exact hl)
  rwa [Walk.length_transfer] at hh

theorem empty_long (V : Type) (k : ℕ) : Long (⊥ : SimpleGraph V) k := by
  intro x p _ _
  rw [← Walk.length_edges,List.length_eq_zero_iff]
  exact List.eq_nil_iff_forall_not_mem.mpr fun e he => by
    have := p.edges_subset_edgeSet he
    simp at this

theorem forced (h : Long G k) (hs : Multiplicative G H k) : G ≤ H := by
  intro u v huv
  by_contra hn
  have he := hs.2 u v huv.reachable
  rw [edist_eq_one_iff_adj.mpr huv,mul_one] at he
  obtain ⟨q,hq⟩ := exists_walk_of_edist_ne_top (lt_of_le_of_lt he (ENat.natCast_lt_top _)).ne
  obtain ⟨p,hp⟩ := q.reachable.exists_walk_length_eq_dist
  have hl : p.length ≤ k := by
    rw [← hq,ENat.natCast_le_natCast] at he
    exact hp.le.trans ((dist_le q).trans he)
  have hv : ∀ e ∈ p.edges, e ∈ G.edgeSet :=
    fun _ hm => edgeSet_mono hs.1 (p.edges_subset_edgeSet hm)
  have ht : (Walk.cons huv.symm (p.transfer G hv)).IsTrail := by
    rw [Walk.isTrail_def,Walk.edges_cons,Walk.edges_transfer,List.nodup_cons,Sym2.eq_swap]
    exact ⟨fun hm => hn (p.edges_subset_edgeSet hm),
      (p.isPath_of_length_eq_dist hp).isTrail.edges_nodup⟩
  have hb := h v _ ht (by rw [Walk.length_cons,Walk.length_transfer];omega)
  simp at hb
end Unlayered.Stretch
