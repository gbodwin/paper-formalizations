import Sides56
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.High Finset
open scoped Classical
noncomputable section
namespace Terminal
variable {V : Type} {G H : Graph V} {x y u v : V} {γ a b t : ℕ}

variable [Fintype V] {X Y : Finset V} {C D : ℕ}

theorem density (G : Graph V) (deg : ∀ z, t ≤ (nbr G univ z).card) :
    Fintype.card V * t ≤ 2*G.simple.edgeFinset.card := by
  rw [← G.simple.sum_degrees_eq_twice_card_edges]
  have h (x : V) : t ≤ G.simple.degree x := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have s : nbr G univ x = G.simple.neighborFinset x := by
      ext y;rw [SimpleGraph.mem_neighborFinset];simp [nbr,Graph.simple]
    rw [← s];exact deg x
  simpa using sum_le_sum (s:=univ) (fun i _ => h i)

def kept (G : Graph V) (X Y : Finset V) (γ : ℕ) :=
  G.simple.edgeFinset.filter fun e => ∃ x ∈ X, ∃ y ∈ Y, Via G x y γ e

theorem sample (g : Tall G γ) (hn : 0<Fintype.card V)
    (deg : ∀ z, t+γ+1 ≤ (nbr G univ z).card)
    (depth : a+b+1=γ) (slot : Disjoint X Y)
    (hx : Fintype.card V ≤ C*(X.card*t^a)) (hy : Fintype.card V ≤ D*(Y.card*t^b)) :
    ∃ S T : Finset V, S.card=X.card ∧ T.card=Y.card ∧ Disjoint S T ∧
      G.simple.edgeFinset.card ≤ (C+1)*(D+1)*(kept G S T γ).card := by
  have rep (e : ↥G.simple.edgeFinset) : ∃ x y, e.val=s(x,y) := by
    exact Sym2.ind (f:=fun z => ∃ x y, z=s(x,y)) (fun i j => ⟨i,j,rfl⟩) _
  choose f r p using rep
  have adj (e : ↥G.simple.edgeFinset) : G.adj (f e) (r e) := by
    have z := SimpleGraph.mem_edgeFinset.mp e.property
    rw [p] at z;exact z
  let L := fun e => front (cut G (f e) (r e)) univ (f e) a
  let R := fun e => front (cut G (f e) (r e)) univ (r e) b
  have s (e) : Fintype.card V ≤ C*(X.card*(L e).card) :=
    hx.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (volume' g deg (by omega : a<γ) _ _ _)))
  have t' (e) : Fintype.card V ≤ D*(Y.card*(R e).card) :=
    hy.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (volume' g deg (by omega : b<γ) _ _ _)))
  obtain ⟨S,T,m,n,u,h⟩ := Terminals56.choose_sets L R C D hn slot
    (fun e => separate g (adj e) depth) s t'
  rw [Fintype.card_coe] at h
  refine ⟨S,T,m,n,u,h.trans (Nat.mul_le_mul_left _ ?_)⟩
  apply card_le_card_of_injOn Subtype.val
  · intro e w
    obtain ⟨_,⟨x,hx,i⟩,y,hy,j⟩ := mem_filter.mp w
    obtain ⟨w₁,u₁,v₁⟩ := (mem_filter.mp i).2
    obtain ⟨w₂,u₂,v₂⟩ := (mem_filter.mp j).2
    apply mem_filter.mpr
    refine ⟨e.property,x,hx,y,hy,?_⟩
    rw [p]
    exact connect g (adj e) (by omega) u₁ u₂
  exact Subtype.val_injective.injOn
end Terminal
end
