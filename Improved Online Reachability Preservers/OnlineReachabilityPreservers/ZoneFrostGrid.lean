import OnlineReachabilityPreservers.RankPrefixSelect

/-! Refine large cells by the ranks of selected labels. Two consecutive base cells advance by at most three in the new coordinates. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankMesh
open WindowPair Finset
variable {p q T L G : ℕ} {s u : Finset (Fin p)} {a : Fin q → Fin p → ℕ} {b : Fin p → ℕ}
theorem advance (S : Finset ℕ) {x y : ℕ} (h : x ≤ y + 2*L) :
    (predecessors S x).card ≤ (predecessors S y).card + 2*L := by
  have sub : predecessors S x ⊆ predecessors S y ∪ Ico y (y+2*L) := by
    intro i hi
    obtain ⟨m,lt⟩ := mem_filter.mp hi
    rcases lt_or_ge i y with lo|lo
    · exact mem_union_left _ (mem_filter.mpr ⟨m,lo⟩)
    exact mem_union_right _ (mem_Ico.mpr ⟨lo,lt.trans_le h⟩)
  simpa using (card_le_card sub).trans (card_union_le ..)

theorem close {x y : ℕ} (pos : 0 < L) (step : x/L ≤ y/L+1) :
    x ≤ y + 2*L := by
  have := (Nat.lt_mul_div_succ x pos).trans_le
    (Nat.mul_le_mul_left L (Nat.succ_le_succ step))
  rw [Nat.succ_eq_add_one,mul_add,mul_add,mul_one] at this
  have := Nat.mul_div_le y L
  omega

theorem mesh (sub : u ⊆ s) (pos : 0 < L) (pg : 0 < G) :
    ∃ f : ℕ → ℕ, Monotone f ∧ (∀ x ≤ s.card, f x ≤ s.card/L/G + u.card/L) ∧
      (∀ x y, f x = f y → x/L/G = y/L/G) ∧
      (∀ x y : ℕ, x/L ≤ y/L+1 → f x ≤ f y+3) ∧
      ∀ k, (u.filter fun i => f (rank s i) = k).card ≤ L := by
  let S := u.image (rank s)
  let r (x : ℕ) := (predecessors S x).card / L
  let block (x : ℕ) := x/L/G
  have mr : Monotone r := fun _ _ le => Nat.div_le_div_right (predecessor_count_mono S le)
  have mb : Monotone block := fun _ _ le => Nat.div_le_div_right (Nat.div_le_div_right le)
  have both (x y) (e : block x + r x = block y + r y) :
      block x = block y ∧ r x = r y := by
    rcases le_total x y with h | h <;> have := mr h <;> have := mb h <;> omega
  refine ⟨fun x => block x + r x,mb.add mr,?_,fun x y e => (both _ _ e).1,?_,?_⟩
  · exact fun _ hx => Nat.add_le_add (mb hx)
      (Nat.div_le_div_right ((card_filter_le S _).trans card_image_le))
  · intro x y near
    have l := Nat.div_le_div_right (c:=L) (advance S (close pos near))
    rw [Nat.add_mul_div_right _ _ pos] at l
    have b := Nat.div_le_div_right (c:=G) (near.trans (Nat.add_le_add_left pg _))
    rw [Nat.add_div_right _ pg] at b
    dsimp only [block,r]
    omega
  intro k
  by_cases has : ∃ x, block x + r x = k
  · obtain ⟨x,rfl⟩ := has
    refine (card_le_card_of_injOn (rank s) (t := orderBlock S L (r x)) ?_ ?_).trans
      (orderBlock_card _ pos _)
    · intro i hi
      obtain ⟨on,e⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_image_of_mem _ on,(both _ _ e).2⟩
    exact fun _ hi _ hj => predecessor_count_injective s (sub (mem_filter.mp hi).1)
      (sub (mem_filter.mp hj).1)
  push Not at has
  simp [has]

end OnlineReachabilityPreservers.RankMesh
