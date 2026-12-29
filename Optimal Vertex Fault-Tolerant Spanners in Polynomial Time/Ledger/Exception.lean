import PolynomialVFT.Faster
noncomputable section
namespace PolynomialVFT.Ledger
open Finset
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V] [Fintype V] {b : ℕ}

/-- One full sample, and b copies of every ordered pair. -/
abbrev Slots (V : Type) (b : ℕ) := Unit ⊕ (V × V × Fin b)
def exampleSets (V : Type) [DecidableEq V] [Fintype V] (b : ℕ) : Slots V b → Finset V
  | .inl _ => univ
  | .inr (x,y,_) => {x,y}

theorem pairBounds (u v : V) (hne : u ≠ v) (F : Finset V)
    (hF : Disjoint F s(u,v).toFinset) :
    hits (exampleSets V b) s(u,v) ≤ 2*b+1 ∧ b ≤ clean (exampleSets V b) s(u,v) F := by
  let left : Fin b → Slots V b := fun i => .inr (u,v,i)
  let right : Fin b → Slots V b := fun i => .inr (v,u,i)
  constructor
  · rw [hits,count_def]
    apply le_trans (card_le_card (t:=insert (.inl ()) (univ.image left ∪ univ.image right)) ?_)
    · have := card_union_le (univ.image left) (univ.image right)
      have h1 : (univ.image left).card ≤ b := card_image_le.trans (by simp)
      have h2 : (univ.image right).card ≤ b := card_image_le.trans (by simp)
      exact (card_insert_le _ _).trans (by omega)
    rintro (⟨⟩ | ⟨x,y,i⟩) h
    · exact mem_insert_self _ _
    have hh := (mem_filter.mp h).2
    simp only [exampleSets,Sym2.toFinset_mk_eq,insert_subset_iff,singleton_subset_iff,
      mem_insert,mem_singleton] at hh
    apply mem_insert_of_mem
    by_cases he : u = x
    · have hv : v = y := by grind
      subst x y
      exact mem_union_left _ (mem_image_of_mem left (mem_univ i))
    · have hu : u = y := by grind
      have hv : v = x := by grind
      subst x y
      exact mem_union_right _ (mem_image_of_mem right (mem_univ i))
  · rw [clean,count_def]
    have he : b = (univ : Finset (Fin b)).card := by simp
    refine he.trans_le (card_le_card_of_injOn left ?_ ?_)
    · intro i _
      exact mem_filter.mpr ⟨mem_univ _,by simpa [left,exampleSets,Sym2.toFinset_mk_eq] using hF⟩
    · intro i _ j _ h
      simpa [left] using h

/-- Lemma 4.2's two conclusions alone do not bound the size of each set,
even at n=4f with the correct order of sample count and all edges tested. -/
theorem no_maximum (C b : ℕ) (hb : 1 ≤ b) :
    ∃ f : ℕ, let n := 4*f
    let S := exampleSets (Fin n) b
    Fintype.card (Slots (Fin n) b) = 16*f^2*b+1 ∧
    (∀ u v : Fin n, u ≠ v → ∀ F : Finset (Fin n), F.card ≤ f → Disjoint F s(u,v).toFinset →
      hits S s(u,v) ≤ 3*b ∧ b ≤ clean S s(u,v) F) ∧
    ∃ i, C*n < f*(S i).card := by
  refine ⟨C+1,?_,?_,?_⟩
  · simp [Slots,Fintype.card_sum,Fintype.card_prod];ring
  · intro u v hn F _ hF
    obtain ⟨hu,hl⟩ := pairBounds (b:=b) u v hn F hF
    exact ⟨hu.trans (by omega),hl⟩
  · refine ⟨.inl (),?_⟩
    simp only [exampleSets,card_univ,Fintype.card_fin]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
end PolynomialVFT.Ledger
