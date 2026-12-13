import OnlineReachabilityPreservers.ComparisonCriterion

/-! Select many objects while excluding a short, object-dependent
list of labels. Labels may repeat on arbitrarily many objects. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Corner
open Finset
variable {V A : Type*} [Fintype V] [DecidableEq V] {q r : ℕ}

/-- Replacing the value at the second label encodes a colliding coloring
together with one extra color. -/
theorem pairs {x y : V} (ne : x ≠ y) :
    q*(univ.filter (fun f : V → Fin q => f x = f y)).card ≤ Fintype.card (V → Fin q) := by
  classical
  let S := univ.filter (fun f : V → Fin q => f x = f y)
  let enc (a : S × Fin q) := Function.update a.1.val y a.2
  have inj : Function.Injective enc := by
    rintro ⟨f,c⟩ ⟨g,d⟩ eq
    have off (z : V) (hz : z ≠ y) : f.val z = g.val z := by
      simpa [enc, Function.update_of_ne hz] using congrFun eq z
    apply Prod.ext
    · apply Subtype.ext
      funext z
      by_cases h : z = y
      · subst z
        exact (mem_filter.mp f.property).2.symm.trans
          ((off x ne).trans (mem_filter.mp g.property).2)
      · exact off z h
    · simpa [enc] using congrFun eq y
  simpa only [S,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,mul_comm] using
    Fintype.card_le_of_injective enc inj

theorem clean_colors (x : V) (D : Finset V) (off : x ∉ D)
    (few : D.card ≤ r) (twice : q = 2*r+1) :
    Fintype.card (V → Fin q) ≤
      2*(univ.filter (fun f : V → Fin q => f x ∉ D.image f)).card := by
  classical
  let bad := univ.filter (fun f : V → Fin q => f x ∈ D.image f)
  have sub : bad ⊆ D.biUnion (fun y => univ.filter (fun f : V → Fin q => f x = f y)) := by
    intro f h
    obtain ⟨y,hy,e⟩ := mem_image.mp (mem_filter.mp h).2
    exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨mem_univ _,e.symm⟩⟩
  have small : q*bad.card ≤ r*Fintype.card (V → Fin q) := by
    apply (Nat.mul_le_mul_left q ((card_le_card sub).trans card_biUnion_le)).trans
    rw [mul_sum]
    exact (sum_le_sum fun y hy => pairs (q:=q) (show x ≠ y from
      fun h => off (h.symm ▸ hy))).trans (by
        rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ few)
  have total := card_filter_add_card_filter_not
    (s := (univ : Finset (V → Fin q))) (fun f => f x ∈ D.image f)
  change bad.card + _ = _ at total
  rw [card_univ] at total
  by_contra! fail
  have pos : 0 < bad.card := by omega
  have h := Nat.mul_le_mul_left r (show Fintype.card (V → Fin q) ≤ 2*bad.card by omega)
  apply (Nat.mul_lt_mul_of_pos_right (show 2*r < q by omega) pos).not_ge
  exact (small.trans h).trans_eq (by ring)

def cost (r : ℕ) := 4*(2*r+1)

theorem separate (S : Finset A) (f : A → V) (D : A → Finset V)
    (off : ∀ e ∈ S, f e ∉ D e) (few : ∀ e ∈ S, (D e).card ≤ r) :
    ∃ c : V → Fin (2*r+1), ∃ T ⊆ S, S.card ≤ 2*T.card ∧ ∀ e ∈ T, c (f e) ∉ (D e).image c := by
  classical
  let b := 2*r+1
  let F := V → Fin b
  let good (c : F) := S.filter (fun e => c (f e) ∉ (D e).image c)
  have ne : (univ : Finset F).Nonempty := ⟨fun _ => ⟨0, by unfold b;omega⟩,mem_univ _⟩
  obtain ⟨c,_,top⟩ := exists_max_image univ (fun c => (good c).card) ne
  have half : S.card ≤ 2*(good c).card := by
    apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr ne)
    calc
      _ = ∑ _e ∈ S, Fintype.card F := by simp [mul_comm]
      _ ≤ ∑ e ∈ S, 2*(univ.filter (fun d : F => d (f e) ∉ (D e).image d)).card :=
        sum_le_sum fun e h => clean_colors (f e) (D e) (off e h) (few e h) rfl
      _ = 2 * ∑ d : F, (good d).card := by
        simp only [good,card_filter,← mul_sum]
        rw [sum_comm]
      _ ≤ 2 * ∑ _d : F, (good c).card := Nat.mul_le_mul_left _ (sum_le_sum top)
      _ = _ := by rw [sum_const,smul_eq_mul]; ring
  exact ⟨c,good c,filter_subset _ _,half,fun _ h => (mem_filter.mp h).2⟩

theorem align (S : Finset A) (f g : A → Fin (2*r+1)) :
    ∃ d, ∃ T ⊆ S, S.card ≤ (2*r+1)*T.card ∧ ∀ e ∈ T, f e - g e = d := by
  classical
  let cell (i : Fin (2*r+1)) := S.filter fun e => f e - g e = i
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => (cell i).card)
    (show (univ : Finset (Fin (2*r+1))).Nonempty from ⟨0,mem_univ _⟩)
  refine ⟨i,cell i,filter_subset _ _,?_,fun _ he => (mem_filter.mp he).2⟩
  rw [card_eq_sum_card_fiberwise (f:=fun e => f e - g e) (t:=univ) (fun _ _ => mem_univ _)]
  exact (sum_le_sum hi).trans_eq (by simp)

end OnlineReachabilityPreservers.Comparison.Corner
