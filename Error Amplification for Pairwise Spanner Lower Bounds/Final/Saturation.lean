import Extension.Scope
open SimpleGraph Finset Amplification
open scoped Classical
namespace Final
noncomputable section
variable {V : Type} {G H : SimpleGraph V} {x y : V}

structure Exposure (G : SimpleGraph V) (x y : V) (e : Sym2 V) where
  φ : V → ℤ
  M : ℤ
  pos : 0 < M
  cut : Set V
  source : x ∈ cut
  target : y ∉ cut
  witness : G.Walk x y
  exactHeight : φ y = φ x + M*witness.length
  step : ∀ a b, G.Adj a b → φ b ≤ φ a + M
  cross : ∀ a b, G.Adj a b → φ b = φ a + M → a ∈ cut → b ∉ cut → s(a,b) = e

namespace Exposure
variable {e : Sym2 V} (D : Exposure G x y e)
lemma height {a b : V} (p : G.Walk a b) :
    D.φ b ≤ D.φ a + D.M*p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [Walk.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    linarith [D.step _ _ h]

lemma saturated {a b : V} (p : G.Walk a b) (ha : a ∈ D.cut) (hb : b ∉ D.cut)
    (h : D.φ a + D.M*p.length ≤ D.φ b) : e ∈ p.edges := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons a b c edge p ih =>
    rw [Walk.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one] at h
    rw [Walk.edges_cons,List.mem_cons]
    have step := D.step a b edge
    by_cases hx : b ∈ D.cut
    · exact Or.inr (ih hx hb (by linarith))
    · exact Or.inl (D.cross _ _ edge (by linarith [D.height p]) ha hx).symm

include D in
theorem forced (sub : H ≤ G) (h : H.edist x y ≤ G.edist x y) :
    e ∈ H.edgeSet := by
  have hi := h.trans (edist_le D.witness)
  have r := edist_ne_top_iff_reachable.mp
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hi)
  obtain ⟨q,hq⟩ := r.exists_walk_length_eq_edist
  rw [← hq,ENat.natCast_le_natCast] at hi
  have lo : D.φ x + D.M*(q.mapLe sub).length ≤ D.φ y := by
    rw [D.exactHeight,Walk.length_mapLe]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) D.pos.le) _
  have mem := D.saturated _ D.source D.target lo
  rw [mapLe_edges] at mem
  exact q.edges_subset_edgeSet mem
end Exposure

theorem certified [Fintype V] {ι : Type} [Fintype ι]
    (G : SimpleGraph V) (S : Finset V) (f : ι ↪ Sym2 V)
    (cert : ∀ i, ∃ x ∈ S, ∃ y ∈ S, Nonempty (Exposure G x y (f i)))
    (H : SimpleGraph V) (h : Spans G H (S ×ˢ S) 0) :
    Fintype.card ι ≤ H.edgeFinset.card := by
  rw [← card_univ]
  apply card_le_card_of_injOn f _ f.injective.injOn
  intro i _
  obtain ⟨x,hx,y,hy,⟨D⟩⟩ := cert i
  exact mem_edgeFinset.mpr (D.forced h.1 (by simpa using h.2 (x,y) (mem_product.mpr ⟨hx,hy⟩)))

def region {I : Type} (row col : Set I) (j : ℤ) (z : I × ℤ) :=
  z.1 ∈ row ∧ (z.1 ∈ col → z.2 ≤ j)

lemma middle_cut {I : Type} (row col : Set I) {x : I}
    (unique : ∀ a ∈ row, a ∈ col → a = x) {j : ℤ} {a b : I × ℤ}
    (same : a.1 = b.1) (inc : b.2 = a.2+1)
    (ha : region row col j a) (hb : ¬region row col j b) :
    a = (x,j) ∧ b = (x,j+1) := by
  have hr : b.1 ∈ row := same ▸ ha.1
  have hv : b.1 ∈ col := by by_contra hn; exact hb ⟨hr,fun h => (hn h).elim⟩
  have gt : j < b.2 := lt_of_not_ge (fun h => hb ⟨hr,fun _ => h⟩)
  have le := ha.2 (same.symm ▸ hv)
  exact ⟨Prod.ext (same.trans (unique _ hr hv)) (by dsimp; omega),
    Prod.ext (unique _ hr hv) (by dsimp; omega)⟩
end
end Final
