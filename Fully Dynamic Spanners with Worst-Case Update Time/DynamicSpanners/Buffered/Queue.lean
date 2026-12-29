import DynamicSpanners.Threshold
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace DynamicSpanners.Buffered
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] [Fintype V]

def marked (k : ℕ) (e : V × V) (xs : List V) : Prop :=
  e.1 ∈ sample k xs ∨ e.2 ∈ sample k xs

instance (k : ℕ) (e : V × V) (xs : List V) : Decidable (marked k e xs) := by
  unfold marked; infer_instance

def spike (k : ℕ) (e : V × V) (xs : List V) :=
  if marked k e xs then Fintype.card V else 0

theorem hits_one (v : V) (k t : ℕ) :
    Fintype.card V * ((tapes V t).filter fun xs => v ∈ sample k xs).card ≤
      k * (tapes V t).card := by
  induction t generalizing k with
  | zero => simp [tapes,sample,filter_singleton]
  | succ t ih =>
    cases k with
    | zero => simp [sample]
    | succ k =>
      let T := tapes V t
      let A := T.filter fun xs => v ∈ sample k xs
      have sub : ((tapes V (t+1)).filter fun xs => v ∈ sample (k+1) xs) ⊆
          (({v} ×ˢ T).map consMap) ∪ ((univ ×ˢ A).map consMap) := by
        intro xs h
        obtain ⟨m,a⟩ := mem_filter.mp h
        rw [tapes] at m
        obtain ⟨⟨w,ws⟩,u,rfl⟩ := mem_map.mp m
        have b : ws ∈ T := (mem_product.mp u).2
        change v ∈ sample (k+1) (w::ws) at a
        simp only [sample,List.take_succ_cons,List.toFinset_cons,mem_insert] at a
        rcases a with rfl | m
        · exact mem_union.mpr (.inl (mem_map.mpr ⟨(_,ws),mem_product.mpr ⟨mem_singleton_self _,b⟩,rfl⟩))
        · exact mem_union.mpr (.inr (mem_map.mpr ⟨(w,ws),mem_product.mpr
            ⟨mem_univ _,mem_filter.mpr ⟨b,m⟩⟩,rfl⟩))
      apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le ..))).trans
      simp only [card_map,card_product,card_singleton,card_univ,Nat.one_mul,tapes]
      exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left (ih k) T.card)).trans (le_of_eq (by unfold T; ring))

theorem spike_mean (e : V × V) (k t : ℕ) :
    ∑ xs ∈ tapes V t, spike k e xs ≤ 2*k*(tapes V t).card := by
  let T := tapes V t
  have sub : T.filter (marked k e) ⊆
      (T.filter fun xs => e.1 ∈ sample k xs) ∪ (T.filter fun xs => e.2 ∈ sample k xs) := by
    intro xs a
    simp only [mem_union,mem_filter,marked] at a ⊢
    tauto
  unfold spike
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.mul_comm]
  apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le ..))).trans
  rw [Nat.mul_add,Nat.two_mul,Nat.add_mul]
  exact Nat.add_le_add (hits_one _ _ _) (hits_one _ _ _)

variable (E : ℕ → V × V) (k B : ℕ) (xs : List V)

/-- Work remaining after t updates. In addition to the regular per-update allowance,
each server has B units of spare capacity. -/
def debt : ℕ → ℕ
  | 0 => 0
  | t+1 => debt t + spike k (E t) xs - B

/-- Extend a lookback past time zero with repeated copies of E 0. Used only
for upper bounds on work over a suffix. -/
def load (t j : ℕ) := ∑ i ∈ range j, spike k (E (t-(i+1))) xs

theorem lag (t : ℕ) (h : 0 < debt E k B xs t) :
    ∃ j, 0 < j ∧ j ≤ t ∧ debt E k B xs t + j*B ≤ load E k xs t j := by
  induction t with
  | zero => exact False.elim (Nat.lt_irrefl 0 h)
  | succ t ih =>
    rw [debt] at h ⊢
    by_cases old : 0 < debt E k B xs t
    · obtain ⟨j,jp,jt,w⟩ := ih old
      refine ⟨j+1,by omega,by omega,?_⟩
      rw [load,sum_range_succ',Nat.succ_mul]
      have eq (i : ℕ) : t+1-(i+1+1) = t-(i+1) := by omega
      simp only [eq,Nat.add_sub_cancel]
      unfold load at w
      omega
    · refine ⟨1,by omega,by omega,?_⟩
      simp only [load,range_one,sum_singleton,Nat.add_sub_cancel,Nat.one_mul]
      omega

theorem load_mean (t j l : ℕ) :
    ∑ ys ∈ tapes V l, load E k ys t j ≤ j*(2*k*(tapes V l).card) := by
  unfold load
  rw [sum_comm]
  exact (sum_le_sum (fun i _ => spike_mean (E (t-(i+1))) k l)).trans (by simp)

theorem short_lag (l t b : ℕ) :
    let T := tapes V l
    B * (T.filter (fun ys => ∃ j, 0 < j ∧ j < 2^b ∧ j*B < load E k ys t j)).card ≤
      b*(4*k*T.card) := by
  classical
  intro T
  induction b with
  | zero =>
    simp
  | succ b ih =>
    let D := 2^b
    let A := T.filter fun ys => ∃ j, 0 < j ∧ j < 2^b ∧ j*B < load E k ys t j
    let C := T.filter fun ys => D*B ≤ load E k ys t (2*D)
    have sub : (T.filter (fun ys => ∃ j, 0 < j ∧ j < 2^(b+1) ∧ j*B < load E k ys t j)) ⊆ A ∪ C := by
      intro ys hy
      obtain ⟨m,j,jp,jt,h⟩ := mem_filter.mp hy
      rw [Nat.pow_succ'] at jt
      by_cases jD : j < D
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨m,j,jp,jD,h⟩))
      have mon : load E k ys t j ≤ load E k ys t (2*D) :=
        sum_le_sum_of_subset_of_nonneg (range_mono jt.le) (fun _ _ _ => Nat.zero_le _)
      exact mem_union.mpr (.inr (mem_filter.mpr ⟨m,
        (Nat.mul_le_mul_right B (le_of_not_gt jD)).trans (h.le.trans mon)⟩))
    have count : B*C.card ≤ 4*k*T.card := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < D from Nat.pow_pos (by decide))
      calc
        _ = ∑ _ ∈ C, D*B := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]; ring
        _ ≤ ∑ ys ∈ C, load E k ys t (2*D) := sum_le_sum fun ys p => (mem_filter.mp p).2
        _ ≤ ∑ ys ∈ T, load E k ys t (2*D) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.zero_le _)
        _ ≤ _ := (load_mean E k t (2*D) l).trans (le_of_eq (by unfold T; ring))
    apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le ..))).trans
    rw [Nat.mul_add,Nat.succ_mul b]
    exact Nat.add_le_add ih count

theorem queue_bound (l t b : ℕ) (ht : t < 2^b) :
    let T := tapes V l
    B * (T.filter (fun ys => 0 < debt E k B ys t)).card ≤ b*(4*k*T.card) := by
  intro T
  apply le_trans _ (short_lag E k B l t b)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro ys hy
  obtain ⟨m,h⟩ := mem_filter.mp hy
  obtain ⟨j,jp,jt,s⟩ := lag E k B ys t h
  exact mem_filter.mpr ⟨m,j,jp,jt.trans_lt ht,by omega⟩

end DynamicSpanners.Buffered
