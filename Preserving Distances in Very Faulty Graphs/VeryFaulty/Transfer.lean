import VeryFaulty.Glue
namespace VeryFaulty.Unit
open Finset

def overhead (d h g : ℕ) := (g+3)*(h+1)*(d+1)^(h+1) + d^h*(g+1)
variable {V I J : Type} [Fintype V] [Fintype I] [Fintype J] [DecidableEq V]
variable {X : I → V} {Y : J → V} {K : Edges V} {l g k β : ℕ}

omit [DecidableEq V] in
theorem scaffold (X : I → V) (Y : J → V) (r s d e g : ℕ)
    (hd : 0 < d) (he : 0 < e) (hi : Fintype.card I ≤ d^r) (hj : Fintype.card J ≤ e^s) :
    ∃ A : Frame V I J, A.X = X ∧ A.Y = Y ∧ Adapt A.S r g ∧ Adapt A.T s g ∧
      Fintype.card A.N ≤ Fintype.card V + overhead d r g + overhead e s g := by
  obtain ⟨S,hs,hl,hv⟩ := adapters d hd r g
  obtain ⟨T,ht,hm,hw⟩ := adapters e he s g
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le (hi.trans hl.ge)
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le (hj.trans hm.ge)
  refine ⟨⟨S,T,u,v,X,Y⟩,rfl,rfl,hs,ht,?_⟩
  change Fintype.card ((S.V ⊕ V) ⊕ T.V) ≤ _
  rw [Fintype.card_sum,Fintype.card_sum]
  unfold overhead; omega

/-- Finite content required of a spanner hard instance (B.6). -/
def Inner (K : Edges V) (X : I → V) (Y : J → V) (l g k : ℕ) : Prop :=
  Clean K ∧ Separated K X Y l ∧
    ∀ H ⊆ K, H.card < k → ∃ i j, Walk K one (X i) (Y j) l ∧ Far H (X i) (Y j) (l+g)

omit [Fintype V] [Fintype I] [Fintype J] [DecidableEq V] in
theorem Inner.restrictSep (h : Inner K X Y l g k) {H : Edges V} (sub : H ⊆ K) :
    Separated H X Y l := fun i j d p => h.2.1 i j d (p.mono sub)

/-- B.4 and the reduction of 3.5. A potential on the entire glued
graph rules out excursions through either outer selector. -/
theorem theorem35_transfer (h : Inner K X Y l g k) (hg : β < g)
    (d e : ℕ) (hd : 0 < d) (he : 0 < e) (hi : Fintype.card I ≤ d) (hj : Fintype.card J ≤ e) :
    ∃ A : Block, Fintype.card V ≤ Fintype.card A.V ∧ Fintype.card A.V ≤ Fintype.card V + overhead d 1 g + overhead e 1 g ∧
      Clean A.E ∧ A.s ≠ A.t ∧ ∀ H, FT A.E H one {(A.s,A.t)} 2 β → k ≤ H.card := by
  obtain ⟨A,rfl,rfl,hs,ht,hc⟩ := scaffold X Y 1 1 d e g hd he (by simpa) (by simpa)
  refine ⟨⟨A.N,A.graph K,A.s,A.t⟩,(show Fintype.card V ≤ Fintype.card A.N by simp [Frame.N]; omega),hc,A.clean hs.1 ht.1 h.1,(by intro he; cases he),?_⟩
  intro H ft
  change Edges A.N at H
  by_contra! small
  have sub : A.inside K H ⊆ K := filter_subset _ _
  obtain ⟨i,j,r,far⟩ := h.2.2 _ sub (A.inside_card.trans_lt small)
  obtain ⟨F,a,p⟩ := prepare hs (A.u i)
  obtain ⟨D,b,q⟩ := prepare ht (A.v j)
  obtain ⟨φ,hφ,hx,hy⟩ := A.shield p q (h.restrictSep sub) far
  obtain ⟨hf,hcard⟩ := A.legal (K := K) p q
  obtain ⟨c,z,hz⟩ := ft.2 hf hcard (mem_singleton_self _) ⟨_,A.short p q r,le_rfl⟩
  have hl := potential hφ (z.mono (sdiff_subset_sdiff (A.project ft.1) (Subset.refl _)))
  change φ A.t ≤ φ A.s + c at hl
  omega

/-- B.3 is the cited premise. Every core edge is forced at the common distance. -/
def Forced (K : Edges V) (X : I → V) (Y : J → V) (l : ℕ) : Prop :=
  Clean K ∧ Separated K X Y l ∧ ∀ e ∈ K, ∃ i j,
    Walk K one (X i) (Y j) l ∧ ¬ Walk (K.erase e) one (X i) (Y j) l

omit [Fintype V] [Fintype I] [Fintype J] in
theorem Forced.inner (h : Forced K X Y l) : Inner K X Y l 1 K.card := by
  refine ⟨h.1,h.2.1,?_⟩
  intro H sub hc
  obtain ⟨e,he,hn⟩ := not_subset.mp (show ¬ K ⊆ H from fun h => hc.not_ge (card_le_card h))
  obtain ⟨i,j,r,hr⟩ := h.2.2 e he
  refine ⟨i,j,r,?_⟩
  intro a p
  have := h.2.1 i j a (p.mono sub)
  by_contra! small
  have eq : a = l := by omega
  subst a
  exact hr (p.mono (subset_erase.mpr ⟨sub,hn⟩))

theorem theorem34_transfer (h : Forced K X Y l)
    (d e : ℕ) (hd : 0 < d) (he : 0 < e) (hi : Fintype.card I ≤ d) (hj : Fintype.card J ≤ e) :
    ∃ A : Block, Fintype.card V ≤ Fintype.card A.V ∧ Fintype.card A.V ≤ Fintype.card V + overhead d 1 1 + overhead e 1 1 ∧
      Clean A.E ∧ A.s ≠ A.t ∧ ∀ H, FT A.E H one {(A.s,A.t)} 2 0 → K.card ≤ H.card :=
  theorem35_transfer h.inner (by decide) d e hd he hi hj

end VeryFaulty.Unit
