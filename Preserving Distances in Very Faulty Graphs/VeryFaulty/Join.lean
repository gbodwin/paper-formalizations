import VeryFaulty.Comb
namespace VeryFaulty.Unit
open Finset Sum

variable {V W : Type} [DecidableEq V] [DecidableEq W]
abbrev left (W : Type) (x : V) : V ⊕ W := inl x
abbrev right (V : Type) (y : W) : V ⊕ W := inr y
def join (G : Edges V) (K : Edges W) (B : Finset (V × W)) : Edges (V ⊕ W) :=
  lift (left W) G ∪ lift (right V) K ∪ B.image (fun z => (inl z.1,inr z.2))

def fail (F : Edges V) (D : Edges W) : Edges (V ⊕ W) :=
  lift (left W) F ∪ lift (right V) D

variable {G F : Edges V} {K D : Edges W} {B : Finset (V × W)}
  {H : Edges (V ⊕ W)} {x u : V} {y v : W}

theorem jl : (inl x,inl u) ∈ join G K B ↔ (x,u) ∈ G := by
  simp [join,lift,left,right,mapEdge,Prod.exists]
theorem jr : (inr y,inr v) ∈ join G K B ↔ (y,v) ∈ K := by
  simp [join,lift,left,right,mapEdge,Prod.exists]
theorem jc : (inl x,inr y) ∈ join G K B ↔ (x,y) ∈ B := by
  simp [join,lift,left,right,mapEdge,Prod.exists]
theorem jn : (inr y,inl x) ∉ join G K B := by
  simp [join,lift,left,right,mapEdge]

theorem fl : (inl x,inl u) ∈ fail F D ↔ (x,u) ∈ F := by
  simp [fail,lift,left,right,mapEdge,Prod.exists]
theorem fr : (inr y,inr v) ∈ fail F D ↔ (y,v) ∈ D := by
  simp [fail,lift,left,right,mapEdge,Prod.exists]
theorem fc : (inl x,inr y) ∉ fail F D := by
  simp [fail,lift,left,right,mapEdge]

theorem clean_join (hg : Clean G) (hk : Clean K) : Clean (join G K B) := by
  rintro (x|y) (u|v) h he
  · exact hg (jl.mp h) (jl.mp he)
  · exact jn he
  · exact jn h
  · exact hk (jr.mp h) (jr.mp he)

theorem fail_sub (hf : F ⊆ G) (hd : D ⊆ K) : fail F D ⊆ join G K B :=
  (union_subset_union (image_mono _ hf) (image_mono _ hd)).trans subset_union_left

theorem fail_card : (fail F D).card ≤ F.card+D.card :=
  (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

theorem survive {a b : ℕ} (p : Walk (G \ F) one x u a)
    (q : Walk (K \ D) one v y b) (he : (u,v) ∈ B) :
    Walk (join G K B \ fail F D) one (inl x) (inr y) (a+1+b) := by
  have l : Walk (join G K B \ fail F D) one (inl x) (inl u) a := by
    apply walk_map p inl
    intro s t h
    simpa [jl,fl] using h
  refine (l.forward (mem_sdiff.mpr ⟨jc.mpr he,fc⟩)).append ?_
  apply walk_map q inr
  intro s t h
  simpa [jr,fr] using h

theorem joined_potential {φ : V → ℕ} {ψ : W → ℕ}
    (sub : H ⊆ join G K B)
    (hl : Feasible (restrict (left W) H G \ F) one φ)
    (hr : Feasible (restrict (right V) H K \ D) one ψ)
    (hc : ∀ ⦃x y⦄, (x,y) ∈ B → (inl x,inr y) ∈ H → ψ y ≤ φ x+1 ∧ φ x ≤ ψ y+1) :
    Feasible (H \ fail F D) one (Sum.elim φ ψ) := by
  rintro (x|y) (u|v) he
  all_goals obtain ⟨hh,hf⟩ := mem_sdiff.mp he
  · exact hl (mem_sdiff.mpr ⟨mem_filter.mpr ⟨jl.mp (sub hh),hh⟩,mt fl.mpr hf⟩)
  · exact hc (jc.mp (sub hh)) hh
  · exact (jn (sub hh)).elim
  · exact hr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨jr.mp (sub hh),hh⟩,mt fr.mpr hf⟩)

def Gap (G H : Edges V) (s t : V) (f g : ℕ) : Prop :=
  ∃ F ⊆ G, F.card ≤ f ∧ ∃ d, Walk (G \ F) one s t d ∧
    ∃ φ, Feasible (H \ F) one φ ∧ φ s = 0 ∧ φ t = d+g

theorem Gap.blocks {I : Edges V} {f g β : ℕ} {P : Edges V} (h : Gap G I x u f g)
    (hp : (x,u) ∈ P) (hβ : β < g) : ¬FT G I one P f β := by
  rintro ⟨_,hft⟩
  obtain ⟨F,hf,hc,d,p,φ,hφ,hx,hu⟩ := h
  obtain ⟨a,q,hq⟩ := hft hf hc hp ⟨d,p,le_rfl⟩
  have := potential hφ q
  omega

theorem chain_gap {f g a b : ℕ}
    (sub : H ⊆ join G K {(u,v)})
    (l : Gap G (restrict (left W) H G) x u f a)
    (r : Gap K (restrict (right V) H K) v y g b) :
    Gap (join G K {(u,v)}) H (inl x) (inr y) (f+g) (a+b) := by
  obtain ⟨F,hF,nF,d,p,φ,hφ,hx,hu⟩ := l
  obtain ⟨D,hD,nD,e,q,ψ,hψ,hv,hy⟩ := r
  refine ⟨fail F D,fail_sub hF hD,fail_card.trans (Nat.add_le_add nF nD),_,
    survive p q (mem_singleton_self _),Sum.elim φ (fun z => d+a+1+ψ z),?_,hx,?_⟩
  · apply joined_potential sub hφ
    · intro i j he
      have := hψ he
      simp only [one] at this ⊢
      omega
    · intro i j hij _
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (mem_singleton.mp hij)
      omega
  · change d+a+1+ψ y = _
    omega
end VeryFaulty.Unit
