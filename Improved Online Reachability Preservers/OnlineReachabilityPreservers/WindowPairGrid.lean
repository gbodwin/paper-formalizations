import OnlineReachabilityPreservers.HalfSixWidthSelection

/-! A partition of ordered labels separating two ranks at each occurrence.
The bounds count only the slots needed for the selected labels. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowPair
open Finset
variable {p L g m c : ℕ} {s u : Finset (Fin p)} {a b : Fin p → ℕ}

def rank (s : Finset (Fin p)) (i : Fin p) := (predecessors s i).card

theorem rank_le (s : Finset (Fin p)) (i : Fin p) : rank s i ≤ s.card :=
  card_filter_le ..

/-- If two retained labels share a copy, any retained label whose rank
falls between their scores has to belong to that copy too. -/
def Separate (s u : Finset (Fin p)) (tag a : Fin p → ℕ) : Prop :=
  ∀ ⦃i z R⦄, i ∈ u → z ∈ u → R ∈ u → tag i = tag z →
    a z ≤ rank s R → rank s R ≤ a i → tag R = tag i

def Pack (s : Finset (Fin p)) (a b : Fin p → ℕ) (L m c : ℕ) : Prop :=
  ∃ q, q*L ≤ c + 2*m ∧ ∃ u ⊆ s, m ≤ 50*u.card ∧ ∃ tag : Fin p → ℕ,
    (∀ i ∈ u, tag i < q) ∧ (∀ k, (u.filter fun i => tag i = k).card ≤ L) ∧
    Separate s u tag a ∧ Separate s u tag b

theorem Pack.empty (s : Finset (Fin p)) (a b : Fin p → ℕ) (L c : ℕ) :
    Pack s a b L 0 c := by
  refine ⟨0,by simp,∅,empty_subset _,by simp,fun _ => 0,?_⟩
  simp [Separate]

theorem Pack.raise (h : Pack s a b L m c) {e : ℕ} (le : c ≤ e) : Pack s a b L m e := by
  obtain ⟨q,fit,rest⟩ := h
  exact ⟨q,fit.trans (Nat.add_le_add_right le _),rest⟩

theorem Pack.single (a b : Fin p → ℕ) (small : s.card ≤ L) (room : L ≤ c) :
    Pack s a b L s.card c := by
  refine ⟨1,by omega,s,Subset.rfl,by omega,fun _ => 0,fun _ _ => Nat.zero_lt_one,
    fun _ => (card_filter_le ..).trans small,?_,?_⟩ <;> exact fun _ _ _ _ _ _ _ _ _ => rfl

/-- Refine the coarse partition by ranks among selected labels only.
At unit scale the original rank already bounds occupancy. -/
theorem grid (sub : u ⊆ s) (pos : 0 < L) (g : ℕ) :
    ∃ f : ℕ → ℕ, Monotone f ∧ (∀ x ≤ s.card, f x ≤ s.card/L/g + u.card/L) ∧
      (∀ x y, f x = f y → x/L/g = y/L/g) ∧
      (g = 1 → ∀ x, f x = x/L) ∧
      ∀ k, (u.filter fun i => f (rank s i) = k).card ≤ L := by
  by_cases one : g = 1
  · subst g
    refine ⟨fun x => x/L, fun _ _ h => Nat.div_le_div_right h,?_,
      fun x y h => by simpa only [Nat.div_one] using h,fun _ _ => rfl,?_⟩
    · intro x hx
      rw [Nat.div_one]
      exact (Nat.div_le_div_right hx).trans (Nat.le_add_right ..)
    intro k
    refine (card_le_card ?_).trans (orderBlock_card s pos k)
    exact fun i hi => mem_filter.mpr ⟨sub (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  let S := u.image (rank s)
  let r (x : ℕ) := (predecessors S x).card / L
  let block (x : ℕ) := x/L/g
  have mr : Monotone r := fun _ _ le => Nat.div_le_div_right (predecessor_count_mono S le)
  have mb : Monotone block := fun _ _ le => Nat.div_le_div_right (Nat.div_le_div_right le)
  have both (x y) (e : block x + r x = block y + r y) :
      block x = block y ∧ r x = r y := by
    rcases le_total x y with h | h <;> have := mr h <;> have := mb h <;> omega
  refine ⟨fun x => block x + r x,mb.add mr,?_,fun x y e => (both _ _ e).1,
    fun h => (one h).elim,?_⟩
  · exact fun _ hx => Nat.add_le_add (mb hx)
      (Nat.div_le_div_right ((card_filter_le S _).trans card_image_le))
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

end OnlineReachabilityPreservers.WindowPair
