import Notes.Regularity
noncomputable section
namespace Density
open Notes Finset
open scoped Classical
variable {V : Type*}
def mean (A : Mat V V) (p : Pair V) := rect A p.1 p.2 / area p
def fixed (A : Mat V V) (p : Pair V) := loss A p (mean A p)

theorem bound (A : Mat V V) {p q : Pair V} (s : q.1 ⊆ p.1) (t : q.2 ⊆ p.2) (c : ℝ) :
    err A q c ≤ loss A p c := by
  rw [loss,Finset.sup'_apply]
  exact le_sup' (fun u => err A u c) (mem_product.mpr ⟨mem_powerset.mpr s,mem_powerset.mpr t⟩)

theorem product (A : Mat V V) (p : Pair V) : mean A p * area p = rect A p.1 p.2 := by
  by_cases h : area p = 0
  · rw [h,mul_zero]
    simp [area] at h
    rcases h with h|h <;> simp [rect,h]
  exact div_mul_cancel₀ _ h

theorem factor (A : Mat V V) (p : Pair V) (c : ℝ) :
    err A p c = |mean A p - c| * area p := by
  rw [← abs_of_nonneg (show 0 ≤ area p by unfold area; positivity),← abs_mul,
    sub_mul,product,area,← mul_assoc]
  rfl

theorem sandwich (A : Mat V V) (p : Pair V) :
    disc A p ≤ fixed A p ∧ fixed A p ≤ 2 * disc A p := by
  refine ⟨disc_le _ _ _,?_⟩
  obtain ⟨c,hc⟩ := minimum A p
  obtain ⟨q,hs,ht,hq⟩ := worst A p (mean A p)
  have harea : area q ≤ area p := mul_le_mul (Nat.cast_le.mpr (card_le_card hs))
    (Nat.cast_le.mpr (card_le_card ht)) (by positivity) (by positivity)
  unfold fixed
  rw [hq,factor,← hc,two_mul]
  calc
    _ ≤ (|mean A q - c| + |c - mean A p|) * area q :=
      mul_le_mul_of_nonneg_right (abs_sub_le _ _ _) (by unfold area; positivity)
    _ ≤ _ := by
      rw [add_mul,abs_sub_comm c]
      refine add_le_add ?_ ((mul_le_mul_of_nonneg_left harea (abs_nonneg _)).trans ?_)
      · rw [← factor]; exact bound A hs ht c
      rw [← factor]
      exact bound A (Subset.refl _) (Subset.refl _) c

def Large (p q : Pair V) (a : ℝ) :=
  q.1 ⊆ p.1 ∧ q.2 ⊆ p.2 ∧ a * p.1.card ≤ q.1.card ∧ a * p.2.card ≤ q.2.card

def Regular (A : Mat V V) (p : Pair V) (a : ℝ) :=
  ∀ q, Large p q a → |mean A q - mean A p| ≤ a

theorem printed (A : Mat V V) (p : Pair V) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    ∃ q, Large p q a ∧ |mean A q - mean A p| ≤ a :=
  ⟨p,⟨Subset.refl _,Subset.refl _,mul_le_of_le_one_left (by positivity) ha.2,
    mul_le_of_le_one_left (by positivity) ha.2⟩,by simpa using ha.1⟩

theorem to_large (A : Mat V V) (p : Pair V) {a : ℝ} (ha : 0 < a)
    (hp : 0 < area p) (hd : disc A p ≤ a^3/2 * area p) : Regular A p a := by
  intro q hq
  obtain ⟨hs,ht,hx,hy⟩ := hq
  have hb : a^2 * area p ≤ area q := by
    unfold area
    rw [sq,mul_mul_mul_comm]
    exact mul_le_mul hx hy (by positivity) (by positivity)
  apply le_of_mul_le_mul_right _ (lt_of_lt_of_le (by positivity) hb)
  rw [← factor]
  calc
    _ ≤ fixed A p := bound A hs ht _
    _ ≤ 2 * disc A p := (sandwich A p).2
    _ ≤ 2 * (a^3/2 * area p) := by gcongr
    _ = a * (a^2 * area p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb ha.le

theorem mean_range (G : SimpleGraph V) (p : Pair V) :
    mean (adj G) p ∈ Set.Icc (0:ℝ) 1 := by
  have h (x y : V) : adj G x y ∈ Set.Icc (0:ℝ) 1 := by
    rw [adj,SimpleGraph.adjMatrix_apply]
    split <;> simp
  have hu : rect (adj G) p.1 p.2 ≤ area p := by
    calc
      _ ≤ ∑ _x ∈ p.1, ∑ _y ∈ p.2, (1:ℝ) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => (h x y).2
      _ = _ := by simp [area]
  have hl : 0 ≤ rect (adj G) p.1 p.2 :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => (h x y).1
  exact ⟨div_nonneg hl (by unfold area; positivity), div_le_one_of_le₀ hu (by unfold area; positivity)⟩

theorem from_large (G : SimpleGraph V) (p : Pair V) {a : ℝ} (ha : 0 ≤ a)
    (h : Regular (adj G) p a) : fixed (adj G) p ≤ a * area p := by
  obtain ⟨q,hs,ht,hq⟩ := worst (adj G) p (mean (adj G) p)
  rw [fixed,hq,factor]
  have hx : (q.1.card:ℝ) ≤ p.1.card := Nat.cast_le.mpr (card_le_card hs)
  have hy : (q.2.card:ℝ) ≤ p.2.card := Nat.cast_le.mpr (card_le_card ht)
  by_cases hb : a * p.1.card ≤ q.1.card ∧ a * p.2.card ≤ q.2.card
  · exact mul_le_mul (h q ⟨hs,ht,hb⟩) (mul_le_mul hx hy (by positivity) (by positivity))
      (by unfold area; positivity) ha
  obtain ⟨hp0,hp1⟩ := mean_range G p
  obtain ⟨hq0,hq1⟩ := mean_range G q
  refine (mul_le_of_le_one_left (show 0 ≤ area q by unfold area; positivity)
    (show |mean (adj G) q - mean (adj G) p| ≤ 1 by rw [abs_le]; constructor <;> linarith)).trans ?_
  unfold area
  rcases not_and_or.mp hb with h1|h2
  · rw [← mul_assoc]
    exact mul_le_mul (le_of_not_ge h1) hy (by positivity) (by positivity)
  rw [mul_left_comm]
  exact mul_le_mul hx (le_of_not_ge h2) (by positivity) (by positivity)

theorem fixed_partition (G : SimpleGraph V) [Fintype V] {e : ℝ} (he : 0 < e) :
    ∃ P : Parts V, Partition P ∧ P.card ≤ tower (4 * rounds (e/2)) ∧
      ∑ p ∈ P ×ˢ P, fixed (adj G) p ≤ e * (Fintype.card V:ℝ)^2 := by
  obtain ⟨P,hp,hc,h⟩ := theorem9 G (half_pos he)
  refine ⟨P,hp,hc,?_⟩
  have hu := sum_le_sum (s := P ×ˢ P) fun p _ => (sandwich (adj G) p).2
  rw [← mul_sum] at hu
  unfold total at h
  linarith
end Density
