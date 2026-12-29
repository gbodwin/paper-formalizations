import Ledger.Edges

noncomputable section
namespace PolynomialVFT.Ledger
open SimpleGraph Finset VFTSpanners
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V] {J : SimpleGraph V} {t f n m C : ℕ}

/-- Every short walk between the ends uses the edge. -/
def rigid (J : SimpleGraph V) (t : ℕ) :=
  ∀ x y, J.Adj x y → ∀ p : J.Walk x y, p.length ≤ t → s(x,y) ∈ p.edges

theorem rigid_of_girth (hg : HighGirth J (t+1)) : rigid J t := by
  intro x y ha p hl
  by_contra h
  have hc := p.toPath.cons_isCycle ha.symm (fun he =>
    h (p.edges_toPath_subset_edges (by rwa [Sym2.eq_swap] at he)))
  have hh := hg _ _ hc
  rw [Walk.length_cons] at hh
  have hp : (p.toPath : J.Walk x y).length ≤ p.length := p.length_bypass_le_length
  omega

def forced (J : SimpleGraph V) (t f : ℕ) :=
  ∀ x y, J.Adj x y → ∃ F : Finset V, F.card ≤ f ∧ x ∉ F ∧ y ∉ F ∧
    ∀ p : J.Walk x y, Avoids F p → p.length ≤ t → s(x,y) ∈ p.edges

theorem lift_forced {W : Type} [DecidableEq W] (i : V ↪ W)
    (h : forced J t f) : forced (J.map i) t f := by
  intro a b hab
  obtain ⟨x,y,hxy,rfl,rfl⟩ := (map_adj i J _ _).mp hab
  obtain ⟨F,hF,hx,hy,hp⟩ := h x y hxy
  refine ⟨F.map i,by simpa,by simpa,by simpa,?_⟩
  intro p havoid hl
  let : Nonempty V := ⟨x⟩
  let j := Function.invFun i
  have ji : ∀ z, j (i z) = z := Function.leftInverse_invFun i.injective
  let g : J.map i →g J := ⟨j,by
    intro a b hab
    obtain ⟨u,v,huv,rfl,rfl⟩ := (map_adj i J _ _).mp hab
    simpa only [ji]⟩
  have hq : ∀ u v, u = x → v = y → ∀ q : J.Walk u v,
      Avoids F q → q.length ≤ t → s(x,y) ∈ q.edges := by
    rintro _ _ rfl rfl
    exact hp
  have hav : Avoids F (p.map g) := by
    intro z hz hzF
    rw [Walk.support_map] at hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    have hr : ∃ v, i v = u := by
      rcases Walk.mem_support_iff_exists_mem_edges.mp hu with rfl|⟨e,he,hue⟩
      · exact ⟨y,rfl⟩
      obtain ⟨b,rfl⟩ := Sym2.mem_iff_exists.mp hue
      obtain ⟨a,b,_,ha,_⟩ := (map_adj i J _ _).mp ((mem_edgeSet _).mp (p.edges_subset_edgeSet he))
      exact ⟨a,ha⟩
    obtain ⟨v,rfl⟩ := hr
    exact havoid _ hu (mem_map.mpr ⟨v,by simpa only [show g (i v) = v from ji v] using hzF,rfl⟩)
  have he := hq _ _ (ji x) (ji y) (p.map g) hav (by simpa)
  rw [Walk.edges_map] at he
  obtain ⟨e,he',hee⟩ := List.mem_map.mp he
  have hm : e ∈ (J.map i).edgeSet := p.edges_subset_edgeSet he'
  have hsame : Sym2.map i (Sym2.map g e) = e := by
    clear he'
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨a,b,_,rfl,rfl⟩ := (map_adj i J _ _).mp ((mem_edgeSet _).mp hm)
      simp only [Sym2.map_mk,show g (i a) = a from ji a,show g (i b) = b from ji b]
  rw [hee,Sym2.map_mk] at hsame
  exact hsame.symm ▸ he'

variable [Fintype V]

theorem necessary (h : forced J t f) (H : SimpleGraph V)
    (hs : Stretch J H (fun _ => 1) t f) : J ≤ H := by
  intro x y hxy
  obtain ⟨F,hF,hx,hy,hp⟩ := h x y hxy
  obtain ⟨p,ha,hc⟩ := cover hs (by simp) hxy x y rfl F hF hx hy
  have ht : p.length ≤ t := by simpa [walkWeight] using hc
  have he := hp (p.mapLe hs.1) (by simpa [Avoids]) (by simpa)
  exact (mem_edgeSet _).mp (p.edges_subset_edgeSet (by simpa using he))

/-- An exact n-vertex unit-weight witness against every spanner, for a
comparison with a particular output of size m. -/
def competitive (n t f m C : ℕ) :=
  ∃ J : SimpleGraph (Fin n), m ≤ C*J.edgeFinset.card ∧
    ∀ H : SimpleGraph (Fin n), Stretch J H (fun _ => 1) t f → J ≤ H

theorem witness (h : forced J t f) (hn : Fintype.card V ≤ n)
    (hm : m ≤ C*J.edgeFinset.card) : competitive n t f m C := by
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card V ≤ Fintype.card (Fin n) by simpa)
  exact ⟨J.map i,hm.trans (Nat.mul_le_mul_left _ (by convert (card_edgeFinset_map i J).ge using 1;congr 2;exact Subsingleton.elim _ _)),necessary (lift_forced i h)⟩

end PolynomialVFT.Ledger
