import SharpSpanners
namespace DynamicSpanners.Sharp
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

def fan (u : V) (X : Finset V) : Graph V := X.image (u, ·)
def state (u : V) (A B : Finset V) (i : ℕ) := fan u (A ∪ first i B)

@[simp] theorem fan_out (u : V) (A : Finset V) : out (fan u A) u = A := by
  ext; simp [out,fan]

theorem fan_nbr {u : V} {A : Finset V} (nu : u ∉ A) : nbr (fan u A) u = A := by
  ext; simp [Adj,fan,nu]

omit [Fintype V] in
theorem fan_simple {u : V} {A : Finset V} (nu : u ∉ A) : Simple (fan u A) := by
  intro a b p q
  obtain ⟨v,_,e⟩ := mem_image.mp p
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  obtain ⟨_,h,e⟩ := mem_image.mp q
  exact nu ((Prod.mk.inj e).2 ▸ h)

omit [Fintype V] in
theorem increase {B : Finset V} {i : ℕ} (lt : i < B.card) :
    ∃ x ∈ B, x ∉ first i B ∧ first (i+1) B = insert x (first i B) := by
  have sub : first i B ⊆ first (i+1) B := by
    intro a h
    exact List.mem_toFinset.mpr (List.take_subset_take_left _ (Nat.le_succ i) (List.mem_toFinset.mp h))
  have sz : (first (i+1) B).card = (first i B).card + 1 := by
    rw [first_size,first_size]; omega
  obtain ⟨x,h,n⟩ := exists_mem_notMem_of_card_lt_card (show (first i B).card < (first (i+1) B).card by omega)
  refine ⟨x,first_sub _ _ h,n,(eq_of_subset_of_card_le (insert_subset h sub) ?_).symm⟩
  rw [card_insert_of_notMem n,sz]

/-- The increasing leg inserts exactly one edge, the reversed leg deletes it.
Every surviving leaf is still an outgoing neighbor. -/
theorem adjacent {u : V} {A B : Finset V} (dis : Disjoint A B) (nu : u ∉ A ∪ B)
    {i : ℕ} (lt : i < B.card) :
    Simple (state u A B (i+1)) ∧
    (∃ x, (u,x) ∉ state u A B i ∧ state u A B (i+1) = insert (u,x) (state u A B i)) ∧
    (out (state u A B i) u).card = A.card+i ∧
    (out (state u A B (i+1)) u).card = A.card+i+1 := by
  have hb : Disjoint A (first i B) := dis.mono_right (first_sub ..)
  have hc : Disjoint A (first (i+1) B) := dis.mono_right (first_sub ..)
  refine ⟨fan_simple fun h => nu (union_subset_union (Subset.refl _) (first_sub _ _) h),?_,?_,?_⟩
  · obtain ⟨x,m,n,e⟩ := increase lt
    have a : x ∉ A := fun h => disjoint_left.mp dis h m
    refine ⟨x,by simp [state,fan,a,n],?_⟩
    unfold state fan
    rw [e,union_insert,image_insert]
  · rw [state,fan_out,card_union_of_disjoint hb,first_size]; omega
  · rw [state,fan_out,card_union_of_disjoint hc,first_size]; omega

/-- The witnesses are consecutive states of a *fixed* order, independent of S. -/
def Scan (u : V) (A B S : Finset V) (p : ℕ) :=
  ∃ i < B.card, centers (state u A B i) S u ≠ centers (state u A B (i+1)) S u ∧
    p ≤ (out (state u A B i) u).card ∧ p ≤ (out (state u A B (i+1)) u).card

theorem unchanged {u : V} {A B S : Finset V} {p : ℕ} (a : p ≤ A.card)
    (dis : Disjoint A B) (nu : u ∉ A ∪ B) (no : ¬ Scan u A B S p) :
    centers (fan u A) S u = centers (fan u (A ∪ B)) S u := by
  have eq (i : ℕ) (le : i ≤ B.card) : centers (fan u A) S u = centers (state u A B i) S u := by
    induction i with
    | zero => simp [state,first]
    | succ i ih =>
      apply (ih (by omega)).trans
      by_contra n
      obtain ⟨_,_,l,r⟩ := adjacent dis nu (show i < B.card by omega)
      exact no ⟨i,by omega,n,by omega,by omega⟩
  simpa only [state,first_all (Nat.le_refl B.card)] using eq B.card le_rfl

theorem forced {u : V} {A B S : Finset V} {p : ℕ}
    (a : p ≤ A.card) (b : p ≤ B.card) (dis : Disjoint A B) (nu : u ∉ A ∪ B)
    (hit : (A ∩ S).Nonempty) : Scan u A B S p ∨ Scan u B A S p := by
  by_contra! no
  have e := unchanged a dis nu no.1
  have f := unchanged b dis.symm (show u ∉ B ∪ A by rwa [union_comm]) no.2
  rw [union_comm B A] at f
  have ma : u ∉ A := fun h => nu (mem_union_left _ h)
  have mb : u ∉ B := fun h => nu (mem_union_right _ h)
  have pos : (centers (fan u A) S u).Nonempty := by
    rw [← card_pos,centers,first_size,fan_nbr ma]
    exact lt_min (by decide) (card_pos.mpr hit)
  obtain ⟨x,m⟩ := pos
  have n : x ∈ centers (fan u B) S u := e.trans f.symm ▸ m
  rw [centers,fan_nbr ma] at m
  rw [centers,fan_nbr mb] at n
  exact disjoint_left.mp dis (mem_inter.mp (first_sub _ _ m)).1 (mem_inter.mp (first_sub _ _ n)).1
end DynamicSpanners.Sharp
