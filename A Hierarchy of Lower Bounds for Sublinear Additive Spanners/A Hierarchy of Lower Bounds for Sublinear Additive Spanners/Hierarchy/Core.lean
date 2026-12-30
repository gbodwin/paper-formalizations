import Hierarchy.Prune
/-! Dense residual subgraphs for the high-girth base construction.
At each round we will forbid previously reserved first edges. -/
set_option autoImplicit false
namespace Hierarchy.High
open scoped Classical
open Fintype Finset Upper
noncomputable section
variable {V : Type} [Fintype V] {G : Graph V} {t γ : ℕ}
def arcs (G : Graph V) (W : Finset V) := (W ×ˢ W).filter (fun p => G.adj p.1 p.2)

omit [Fintype V] in
theorem arcs_eq (G : Graph V) (W : Finset V) :
    arcs G W = loose G ∅ 1 W := by
  ext ⟨a,b⟩
  simp [arcs,loose_mem,Access]

omit [Fintype V] in
theorem core (G : Graph V) (W : Finset V) (t : ℕ) (h : 2*t*W.card < (arcs G W).card) :
    ∃ U : Finset V, U.Nonempty ∧ ∀ x ∈ U, t ≤ (nbr G U x).card := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases d : ∀ x ∈ W, t ≤ (nbr G W x).card
    · refine ⟨W,?_,d⟩
      by_contra e
      rw [not_nonempty_iff_eq_empty.mp e] at h
      simp [arcs] at h
    push Not at d
    obtain ⟨x,hx,k⟩ := d
    have g := erase_loose (G := G) (A := ∅) (γ := 1) (W := W) x
    rw [← arcs_eq,← arcs_eq] at g
    apply ih _ (erase_ssubset hx)
    have := congrArg (2*t*·) (card_erase_add_one hx)
    linarith

theorem arcs_lower (G : Graph V) (deg : ∀ x, t ≤ (nbr G univ x).card) :
    Fintype.card V*t ≤ (arcs G univ).card := by
  have eq : (arcs G univ).card = ∑ x : V, (nbr G univ x).card := by
    calc
      _ = ∑ p : V × V, if G.adj p.1 p.2 then 1 else 0 := by simp [arcs]
      _ = _ := by rw [Fintype.sum_prod_type]; simp [nbr]
  rw [eq]
  simpa using (sum_le_sum (s := (univ : Finset V)) (fun x _ => deg x))

def remove (G : Graph V) (F : Edges V) : Graph V where
  adj x y := G.adj x y ∧ ¬arc F x y
  symm := fun ⟨e,n⟩ => ⟨G.symm e,fun h => n h.symm⟩
  noLoop := fun _ h => G.noLoop _ h.1

omit [Fintype V] in
theorem subGirth (h : Girth G γ) {H : Graph V} (sub : ∀ x y, H.adj x y → G.adj x y) :
    Girth H γ := le_trans h (SimpleGraph.egirth_anti (show H.simple ≤ G.simple from
      fun {_ _} e => sub _ _ e))

theorem room (G : Graph V) (hn : 0 < Fintype.card V)
    (deg : ∀ x, 4*t+2*γ+1 ≤ (nbr G univ x).card)
    (F : Edges V) (hf : F.card ≤ Fintype.card V*t) :
    ∃ U : Finset V, U.Nonempty ∧ ∀ x ∈ U, t+γ ≤ (nbr (remove G F) U x).card := by
  apply core _ univ
  have inc : arcs G univ ⊆ arcs (remove G F) univ ∪ (F ∪ F.image Prod.swap) := by
    rintro ⟨x,y⟩ m
    obtain ⟨u,e⟩ := mem_filter.mp m
    by_cases h : arc F x y
    · apply mem_union_right
      rcases h with h|h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_image.mpr ⟨_,h,rfl⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨u,e,h⟩)
  have b := ((card_le_card inc).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left ((card_union_le F _).trans (Nat.add_le_add_left card_image_le _)) _)
  rw [card_univ]
  linarith [arcs_lower G deg]
end
end Hierarchy.High
