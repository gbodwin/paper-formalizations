import BodwinFlics.Projection
/-! §2.3. Given the ordered heavy edges and the endpoints, a short
simple path is unique. In particular the projection cannot undercount
the number of lifted cycles through a fixed oriented edge. -/
namespace BodwinFlics
open SimpleGraph LightSpanners VFTSpanners
variable {N : ℕ} {S : Finset (Sym2 (Fin N))} {a b : Fin N}

theorem first_chord (p : (assembly S).Walk a b)
    {d : Sym2 (Fin N)} {ds : List (Sym2 (Fin N))}
    (hf : p.edges.filter (· ∈ S) = d :: ds) :
    ∃ (x y : Fin N) (e : (assembly S).Adj x y)
      (l : (assembly S).Walk a x) (r : (assembly S).Walk y b),
      p = l.append (.cons e r) ∧ d = s(x,y) ∧ s(x,y) ∈ S ∧
      (∀ f ∈ l.edges, f ∈ (cycleGraph N).edgeSet) ∧ r.edges.filter (· ∈ S) = ds := by
  induction p with
  | nil => simp at hf
  | @cons a z b haz q ih =>
    rw [Walk.edges_cons,List.filter_cons] at hf
    by_cases hh : s(a,z) ∈ S
    · simp only [hh,decide_true,ite_true,List.cons.injEq] at hf
      exact ⟨a,z,haz,.nil,q,rfl,hf.1.symm,hh,by simp,hf.2⟩
    · simp only [hh,decide_false] at hf
      obtain ⟨x,y,e,l,r,rfl,he,hm,hl,hr⟩ := ih hf
      refine ⟨x,y,e,.cons haz l,r,rfl,he,hm,?_,hr⟩
      intro f h
      rcases List.mem_cons.mp h with rfl|hf
      · exact (sc_or_chord ((mem_edgeSet _).mpr haz)).resolve_right hh
      · exact hl f hf

theorem sc_unique (hN : 3 ≤ N) {p q : (assembly S).Walk a b}
    (hp : p.IsPath) (hq : q.IsPath)
    (hl : p.length + q.length < N)
    (h₁ : ∀ f ∈ p.edges, f ∈ (cycleGraph N).edgeSet)
    (h₂ : ∀ f ∈ q.edges, f ∈ (cycleGraph N).edgeSet) : p = q := by
  have he : p.transfer _ h₁ = q.transfer _ h₂ := by
    by_contra hn
    obtain ⟨x,_,_,c,hc,hc'⟩ :=
      (hp.transfer h₁).exists_isCycle_length_le_add_of_ne (hq.transfer h₂) hn
    rw [Walk.length_transfer,Walk.length_transfer] at hc'
    exact hl.not_ge ((spanning_length hN c hc).trans hc')
  apply Walk.edges_injective
  simpa only [Walk.edges_transfer] using congrArg Walk.edges he

theorem sc_when_empty (p : (assembly S).Walk a b) (hf : p.edges.filter (· ∈ S) = []) :
    ∀ f ∈ p.edges, f ∈ (cycleGraph N).edgeSet := by
  intro f he
  refine (sc_or_chord (p.edges_subset_edgeSet he)).resolve_right ?_
  intro hm
  have hin : f ∈ p.edges.filter (· ∈ S) := List.mem_filter.mpr ⟨he,decide_eq_true hm⟩
  rw [hf] at hin
  exact List.not_mem_nil hin

variable {n B : ℕ} (h : 4*B*n ≤ N) (ω : Fin n × Fin n → Fin B)
    (F : SimpleGraph (Fin n))

theorem same_entry {u v : Fin n} {x y : Fin N}
    (p : (assembly (chordsOf h ω F)).Walk (port h ω u v) x)
    (hp : ∀ f ∈ p.edges, f ∈ (cycleGraph N).edgeSet) (hl : p.length ≤ 3*B)
    (he : s(x,y) ∈ chordsOf h ω F) :
    ∃ j, F.Adj u j ∧ x = port h ω u j ∧ y = port h ω j u := by
  obtain ⟨i,j,hij,rfl,rfl⟩ := (chord_iff h ω F).mp he
  let h' := (p.transfer _ hp)
  have hii := (port_short h ω h' (by unfold h'; rwa [Walk.length_transfer])).1
  subst i
  exact ⟨j,hij,rfl,rfl⟩

set_option maxHeartbeats 700000 in
theorem chords_determine (hN : 3 ≤ N) (hsize : 6*B < N) {u v : Fin n} {b : Fin N}
    (p q : (assembly (chordsOf h ω F)).Walk (port h ω u v) b)
    (hp : p.IsPath) (hq : q.IsPath) (hlp : p.length ≤ 3*B) (hlq : q.length ≤ 3*B)
    (he : p.edges.filter (· ∈ chordsOf h ω F) = q.edges.filter (· ∈ chordsOf h ω F)) :
    p = q := by
  generalize hf : q.edges.filter (· ∈ chordsOf h ω F) = ds at he
  induction ds generalizing u v with
  | nil => exact sc_unique hN hp hq (by omega) (sc_when_empty _ he) (sc_when_empty _ hf)
  | cons d ds ih =>
    obtain ⟨x,y,e,l,r,rfl,hd,hm,sl,hr⟩ := first_chord p he
    obtain ⟨x',y',e',l',r',rfl,hd',hm',sl',hr'⟩ := first_chord q hf
    simp only [Walk.length_append,Walk.length_cons] at hlp hlq
    obtain ⟨j,_,rfl,rfl⟩ := same_entry h ω F l sl (by omega) hm
    obtain ⟨i,_,rfl,rfl⟩ := same_entry h ω F l' sl' (by omega) hm'
    have ht : s(u,j) = s(u,i) := liftEdge_inj h ω (hd.symm.trans hd')
    have hji : j = i := by
      rcases Sym2.eq_iff.mp ht with hh|hh
      · exact hh.2
      · exact hh.2.trans hh.1
    subst i
    have hll := sc_unique hN hp.of_append_left hq.of_append_left (by omega) sl sl'
    have hrr : r = r' := ih r r' hp.of_append_right.of_cons hq.of_append_right.of_cons
      (by omega) (by omega) hr' hr
    rw [hll,hrr]

end BodwinFlics
