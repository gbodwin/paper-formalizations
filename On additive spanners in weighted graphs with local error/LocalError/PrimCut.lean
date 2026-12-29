import LocalError.OrderedTrace
import LocalError.LightTheorems

namespace LocalError.Prim
open SimpleGraph Finset Network Finish
variable {V : Type} [DecidableEq V] {N : Network V} {S : Finset V} {H : Edges V} {x y b : V}

/-- The remaining edges link every vertex to the current Prim set. -/
def Links (N : Network V) (S : Finset V) (H : Edges V) : Prop :=
  ∀ x, ∃ a ∈ S, ∃ p : N.G.Walk x a, Uses H p

theorem cut (p : N.G.Walk b x) (hb : b ∉ S) (hx : x ∈ S) (hp : Uses H p)
    (hd : p.edges.Nodup) :
    ∃ a ∈ S, ∃ v ∉ S, N.G.Adj a v ∧ s(a,v) ∈ p.edges ∧
      ∃ q : N.G.Walk v b, Uses (H.erase s(a,v)) q := by
  induction p with
  | nil => exact (hb hx).elim
  | @cons b z x adj p ih =>
    simp only [Walk.edges_cons,List.nodup_cons] at hd
    by_cases hz : z ∈ S
    · exact ⟨z,hz,b,hb,adj.symm,by rw [Sym2.eq_swap];simp,.nil,by simp [Uses]⟩
    obtain ⟨a,ha,v,hv,hav,hm,q,hq⟩ := ih hz hx
      (fun e he => hp e (List.mem_cons_of_mem _ he)) hd.2
    have hne : s(b,z) ≠ s(a,v) := fun e => hd.1 (e.symm ▸ hm)
    have h : s(z,b) ∈ H.erase s(a,v) := by
      rw [Sym2.eq_swap (a := z) (b := b)]
      exact mem_erase.mpr ⟨hne,hp _ (by simp)⟩
    exact ⟨a,ha,v,hv,hav,List.mem_cons_of_mem _ hm,q.append (.cons adj.symm .nil),
      (uses_append ..).mpr ⟨hq,by simpa [Uses] using h⟩⟩

theorem residual (hl : Links N S H) (hb : b ∉ S) :
    ∃ a ∈ S, ∃ v ∉ S, N.G.Adj a v ∧ s(a,v) ∈ H ∧ Links N (insert b S) (H.erase s(a,v)) := by
  obtain ⟨x,hx,p,hp⟩ := hl b
  have hu : Uses H p.bypass := fun e he => hp e (p.edges_bypass_sublist_edges.subset he)
  obtain ⟨a,ha,v,hv,adj,hm,q,hq⟩ := cut p.bypass hb hx hu p.bypass_isPath.isTrail.edges_nodup
  refine ⟨a,ha,v,hv,adj,hu _ hm,?_⟩
  intro y
  obtain ⟨u,hs,r,hr⟩ := hl y
  clear hl
  induction r with
  | nil => exact ⟨_,mem_insert_of_mem hs,.nil,by simp [Uses]⟩
  | @cons y z u h r ih =>
    by_cases e : s(y,z) = s(a,v)
    · rcases Sym2.eq_iff.mp e with ⟨rfl,_⟩ | ⟨rfl,_⟩
      · exact ⟨_,mem_insert_of_mem ha,.nil,by simp [Uses]⟩
      · exact ⟨b,mem_insert_self _ _,q,hq⟩
    obtain ⟨t,ht,w,hw⟩ := ih hs (fun k hk => hr k (List.mem_cons_of_mem _ hk))
    refine ⟨t,ht,.cons h w,?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · exact mem_erase.mpr ⟨e,hr _ (by simp)⟩
    exact hw k hk
end LocalError.Prim
