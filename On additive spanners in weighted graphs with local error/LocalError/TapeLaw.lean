import LocalError.TapeSpec
namespace LocalError.Bernoulli
open Finset
variable {Ω : Type} [DecidableEq Ω] {S X : Finset Ω} {x y : Ω} {j : ℕ}

theorem swap_first (hx : x ∈ S) (hy : y ∈ S) (f : Fin j → Ω) :
    firstLabel S j (fun i => Equiv.swap x y (f i)) =
    (firstLabel S j f).map (Equiv.swap x y) := by
  have hm (a : Ω) : Equiv.swap x y a ∈ S ↔ a ∈ S := by
    by_cases ha : a = x
    · simp [ha,hx,hy]
    by_cases hb : a = y
    · simp [hb,hx,hy]
    rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases h : f 0 ∈ S
    · simp [firstLabel,hm,h]
    · rw [firstLabel,firstLabel,ite_eq_right (mt (hm _).mp h),ite_eq_right h]
      exact ih (Fin.tail f)

variable [Fintype Ω]

def fiber (S : Finset Ω) (j : ℕ) (x : Ω) :=
  (univ : Finset (Fin j → Ω)).filter fun f => firstLabel S j f = some x

def event (S : Finset Ω) (j : ℕ) (X : Finset Ω) := X.biUnion (fiber S j)

theorem event_mem {f : Fin j → Ω} :
    f ∈ event S j X ↔ ∃ x ∈ X, firstLabel S j f = some x := by
  simp [event,fiber]

theorem fiber_le (hx : x ∈ S) (hy : y ∈ S) (j : ℕ) :
    (fiber S j x).card ≤ (fiber S j y).card := by
  apply card_le_card_of_injOn (fun f i => Equiv.swap x y (f i))
  · intro f hf
    exact mem_filter.mpr ⟨mem_univ _,by rw [swap_first hx hy,(mem_filter.mp hf).2]; simp⟩
  · intro a _ b _ he
    exact funext fun i => (Equiv.swap x y).injective (congrFun he i)

theorem event_card (hx : x ∈ S) (h : X ⊆ S) (j : ℕ) :
    (event S j X).card = X.card*(fiber S j x).card := by
  have hd : (↑X : Set Ω).PairwiseDisjoint (fiber S j) := by
    intro a _ b _ hab
    apply disjoint_left.mpr
    intro f ha hb
    exact hab (Option.some.inj (((mem_filter.mp ha).2).symm.trans (mem_filter.mp hb).2))
  rw [event,card_biUnion hd]
  apply (sum_congr rfl (g := fun _ => (fiber S j x).card) (fun i hi =>
    Nat.le_antisymm (fiber_le (h hi) hx j) (fiber_le hx (h hi) j))).trans
  rw [sum_const,smul_eq_mul]

theorem fair (hs : S.Nonempty) (h : X ⊆ S) (c : ℕ) (hc : S.card ≤ c*X.card) (j : ℕ) :
    (event S j S).card ≤ c*(event S j X).card := by
  obtain ⟨x,hx⟩ := hs
  rw [event_card hx Subset.rfl,event_card hx h,← mul_assoc]
  exact Nat.mul_le_mul_right _ hc

theorem enough (S : Finset Ω) (j b : ℕ) (hb : 0 < b) (hj : 2*b ≤ j)
    (he : ∑ f : Fin j → Ω, draws S j f ≤ b * Fintype.card Ω ^ j) :
    Fintype.card Ω ^ j ≤ 2 * (event S j S).card := by
  let D := (univ : Finset (Fin j → Ω)) \ event S j S
  have hd : D.card + (event S j S).card = Fintype.card Ω ^ j := by
    simpa [D,Fintype.card_fun] using card_sdiff_add_card_eq_card (subset_univ (event S j S))
  have hm {i} (g : Fin i → Ω) {a} (h : firstLabel S i g = some a) : a ∈ S := by
    induction i with
    | zero => simp [firstLabel] at h
    | succ i ih =>
      rw [firstLabel] at h
      split at h
      · exact Option.some.inj h ▸ ‹g 0 ∈ S›
      · exact ih _ h
  have hle : D.card * (2*b) ≤ b * Fintype.card Ω ^ j := by
    apply (Nat.mul_le_mul_left _ hj).trans
    rw [← smul_eq_mul,← sum_const]
    apply le_trans _ ((sum_le_sum_of_subset (subset_univ D)).trans he)
    apply sum_le_sum
    intro f hf
    apply le_of_eq
    symm
    apply timeout
    cases h : firstLabel S j f with
    | none => rfl
    | some a => exact ((mem_sdiff.mp hf).2 (event_mem.mpr ⟨a,hm f h,h⟩)).elim
  rw [← mul_assoc,mul_comm _ b] at hle
  have := Nat.le_of_mul_le_mul_left hle hb
  omega

end LocalError.Bernoulli
