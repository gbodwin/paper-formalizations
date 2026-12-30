import Select56
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.High Finset
open scoped Classical
noncomputable section
namespace Terminal
variable {V : Type} {G H : Graph V} {x y u v : V} {γ a b t : ℕ}

variable [Fintype V] (G : Graph V) (S T : Finset V) (γ : ℕ)

def keep : Graph V where
  adj x y := s(x,y) ∈ kept G S T γ
  symm := by intro x y e;rw [Sym2.eq_swap];exact e
  noLoop x e := G.noLoop _ (SimpleGraph.mem_edgeFinset.mp (mem_filter.mp e).1)

theorem keep_le : (keep G S T γ).simple ≤ G.simple :=
  fun _ _ e => SimpleGraph.mem_edgeFinset.mp (mem_filter.mp e).1

theorem kept_eq : (keep G S T γ).simple.edgeFinset=kept G S T γ := by
  ext e
  induction e using Sym2.ind with
  | _ x y => rw [SimpleGraph.mem_edgeFinset];rfl

def Good (z : ↥S × ↥T) := ∃ p : G.simple.Walk z.1.val z.2.val, p.IsPath ∧ p.length=γ

def pairs := univ.filter (Good G S T γ)

def route (z : ↥S × ↥T) : Finset (Sym2 V) :=
  if h : Good G S T γ z then (Classical.choose h).edges.toFinset else ∅

theorem along (z : ↥S × ↥T) (e : z ∈ pairs G S T γ) :
    ∃ p : G.simple.Walk z.1.val z.2.val, p.IsPath ∧ p.length=γ ∧
      route G S T γ z=p.edges.toFinset ∧ ∀ f ∈ p.edges, f ∈ kept G S T γ := by
  have g := (mem_filter.mp e).2
  obtain ⟨a,b⟩ := Classical.choose_spec g
  exact ⟨Classical.choose g,a,b,dite_eq_left g,fun i w => mem_filter.mpr
    ⟨SimpleGraph.mem_edgeFinset.mpr ((Classical.choose g).edges_subset_edgeSet w),
      z.1,z.1.property,z.2,z.2.property,_,a,b,w⟩⟩

theorem covered (g : Tall G γ) : ∀ e ∈ kept G S T γ,
    ∃ z ∈ pairs G S T γ, e ∈ route G S T γ z := by
  intro e h
  obtain ⟨_,x,u,y,v,p,t,w,r⟩ := mem_filter.mp h
  let z : ↥S × ↥T := (⟨x,u⟩,⟨y,v⟩)
  have b : z ∈ pairs G S T γ := mem_filter.mpr ⟨mem_univ _,p,t,w⟩
  obtain ⟨q,a,c,f,_⟩ := along G S T γ z b
  refine ⟨z,b,?_⟩
  rw [f,List.mem_toFinset]
  exact (g.required t w q (by omega)).2 r

theorem size (z : ↥S × ↥T) (h : z ∈ pairs G S T γ) : (route G S T γ z).card ≤ γ := by
  obtain ⟨p,_,w,u,_⟩ := along G S T γ z h
  rw [u]
  exact (List.toFinset_card_le _).trans (by rw [SimpleGraph.Walk.length_edges,w])

theorem select {c : ℕ} (g : Tall G γ) (hc : 0<c)
    (r : S.card*T.card*γ ≤ c*(kept G S T γ).card) :
    ∃ A : Finset (↥S × ↥T), A ⊆ pairs G S T γ ∧
      (kept G S T γ).card ≤ 2*(A.card*γ*(2*c)*γ) ∧
      ∀ z ∈ A, ∃ e ∈ route G S T γ z, ∀ w ∈ A, e ∈ route G S T γ w → w=z := by
  apply Private57.lemma57 _ _ _ (size G S T γ) hc _ (covered G S T γ g)
  have h : (pairs G S T γ).card ≤ S.card*T.card := by
    apply le_trans (card_le_univ _)
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe]
  exact (Nat.mul_le_mul_right _ h).trans r
end Terminal
end
