import Hierarchy.Line
import Hierarchy.Fidelity
set_option autoImplicit false
namespace Hierarchy.Upper
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : Graph V} {E D : Edges V}
variable {A B : Set V} {x y z : V} {n γ i : ℕ}

/-- Ordered strict balls around centers. -/
def pairs (G : Graph V) (A B : Set V) : Edges V :=
  Finset.univ.filter fun p => p.1 ∈ A ∧ p.2 ∈ A ∧
    ∃ n, Near G p.1 p.2 n ∧ ¬Access G B n p.1

abbrev Ticket (V : Type) := Bool × (V × V) × ℕ

def coupons (G : Graph V) (A B : Set V) (γ : ℕ) : Finset (Ticket V) :=
  Finset.univ ×ˢ ((pairs G A B).biUnion fun p =>
    (Finset.range (2*γ+1)).image fun j => (p,G.simple.dist p.1 p.2 + j))

def score (G : Graph V) (A B : Set V) (γ : ℕ) (E : Edges V) :=
  (coupons G A B γ).filter (fun t => Near (subgraph G E) t.2.1.1 t.2.1.2 t.2.2)

theorem score_le (G : Graph V) (A B : Set V) (γ : ℕ) (E : Edges V) :
    (score G A B γ E).card ≤ 2*((pairs G A B).card*(2*γ+1)) := by
  apply le_trans (Finset.card_filter_le _ _)
  unfold coupons
  rw [Finset.card_product,Finset.card_univ,Fintype.card_bool]
  apply Nat.mul_le_mul_left
  apply Finset.card_biUnion_le_card_mul
  intro p _
  exact Finset.card_image_le.trans (Finset.card_range _).le

theorem score_incl (G : Graph V) (A B : Set V) (γ : ℕ) (h : E ⊆ D) :
    score G A B γ E ⊆ score G A B γ D := by
  intro t ht
  obtain ⟨c,p⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨c,p.lift (mono h)⟩

theorem gain (b : Bool) (hx : x ∈ A) (hy : y ∈ A) (hn : ¬Access G B n x)
    (near : Near (subgraph G D) x y n) (far : ¬Near (subgraph G E) x y n)
    (dist : ∀ m, Shortest G x y m → n ≤ m+2*γ) :
    (b,(x,y),n) ∈ score G A B γ D \ score G A B γ E := by
  have p : Near G x y n := near.lift (fun _ _ e => e.1)
  obtain ⟨m,h,hm⟩ := p.min
  have he := (shortest_iff.mp hm).2
  have hk := dist m hm
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_filter.mpr ⟨?_,near⟩,fun e => far (Finset.mem_filter.mp e).2⟩
  apply Finset.mem_product.mpr
  refine ⟨Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨(x,y),?_,?_⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,hy,n,p,hn⟩
  · exact Finset.mem_image.mpr ⟨n-m,Finset.mem_range.mpr (by omega),
      Prod.ext rfl (show G.simple.dist x y + (n-m) = n by omega)⟩

/-- The tightened purchase criterion ensures both charged pairs belong
to the original strict balls even when the charged cluster is off-path. -/
theorem charge (hx : x ∈ A) (hy : y ∈ A) (w : Shortest G x y n)
    (far : ¬Access G B (n+2*γ) x) (bad : ¬Near (subgraph G E) x y (n+2*γ))
    (h : E ⊆ D) (hi : i ≤ n) (a : Access (subgraph G E) A γ z)
    (l : Near (subgraph G D) x z i) (r : Near (subgraph G D) z y (n-i)) :
    ∃ t ∈ score G A B γ D \ score G A B γ E,
      if t.1 then t.2.2 = i+γ else t.2.2 = n-i+γ := by
  obtain ⟨v,hv,p⟩ := a
  have pn := p.lift (mono (G := G) h)
  have left := l.trans pn
  have right := pn.flip.trans r
  have gl : Near G x v (i+γ) := left.lift (fun _ _ e => e.1)
  have gr : Near G v y (n-i+γ) :=
    (right.lift (fun _ _ e => e.1)).weaken (by omega)
  by_cases b : Near (subgraph G E) x v (i+γ)
  · have hn : ¬Access G B (n-i+γ) v := by
      rintro ⟨u,g,e⟩
      exact far ⟨_,g,(gl.trans e).weaken (by omega)⟩
    have no : ¬Near (subgraph G E) v y (n-i+γ) :=
      fun e => bad ((b.trans e).weaken (by omega))
    refine ⟨(false,(v,y),n-i+γ),gain false hv hy hn (right.weaken (by omega)) no ?_,rfl⟩
    intro m hm
    have := shortest_le w (gl.trans (show Near G v y m from ⟨_,hm.1,le_rfl⟩))
    omega
  · have hn : ¬Access G B (i+γ) x := fun e => far (e.more (by omega))
    refine ⟨(true,(x,v),i+γ),gain true hx hv hn left b ?_,rfl⟩
    intro m hm
    have := shortest_le w ((show Near G x v m from ⟨_,hm.1,le_rfl⟩).trans gr)
    omega
end
end Hierarchy.Upper
