import FastCost
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Ratio
open Calibrated GraphRegularity.Dynamic
variable {V : Type} [Fintype V]
def family (V : Type) [Fintype V] := powersetCard (Fintype.card V / 2) (univ : Finset V)
def hit (S : Finset V) (p : V × V) : ℝ := if p.1 ∈ S ∧ p.2 ∉ S then 1 else 0
def hits (p : V × V) := ∑ S ∈ family V, hit S p

theorem equal_hits (i j x y : V) (h : i ≠ j) (k : x ≠ y) :
    hits (i,j) = hits (x,y) := by
  let a := Equiv.swap i x
  have e : a i = x := by simp [a]
  let b := a.trans (Equiv.swap (a j) y)
  have bx : b i = x := by
    rw [show b i = _ from Equiv.trans_apply _ _ _,e]
    exact Equiv.swap_apply_of_ne_of_ne (e ▸ a.injective.ne h) k
  have by' : b j = y := by simp [b]
  refine sum_bij' (fun S _ => S.map b.toEmbedding) (fun S _ => S.map b.symm.toEmbedding) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    exact mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map]; exact (mem_powersetCard.mp hS).2⟩
  · intro S hS
    exact mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map]; exact (mem_powersetCard.mp hS).2⟩
  · intro S _
    ext; simp [mem_map_equiv]
  · intro S _
    ext; simp [mem_map_equiv]
  · intro S _
    simp [hit,← bx,← by']

theorem many (a b : V) (hne : a ≠ b) : ((family V).card:ℝ) ≤ 4 * hits (a,b) := by
  let n := Fintype.card V
  let k := n/2
  have eq (S : Finset V) (hs : S ∈ family V) :
      (∑ p, hit S p) = (k:ℝ) * (n-k:ℕ) := by
    have ss : S.card = k := (mem_powersetCard.mp hs).2
    have e : univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S) = S ×ˢ Sᶜ := by ext; simp
    unfold hit
    rw [← sum_filter,e,sum_const,card_product,card_compl,ss]
    simp [n]
  have t : ∑ p : V × V, hits p = (n:ℝ) * ((n:ℝ)-1) * hits (a,b) := by
    have hh (i j : V) : hits (i,j) = hits (a,b) - if i=j then hits (a,b) else 0 := by
      by_cases v : i = j
      · subst j; simp [hits,hit]
      · rw [equal_hits i j a b v hne,ite_eq_right v,sub_zero]
    rw [Fintype.sum_prod_type]
    rw [sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => hh i j))]
    simp_rw [sum_sub_distrib]
    simp [n]
    ring
  unfold hits at t
  rw [sum_comm,sum_congr rfl eq,sum_const,nsmul_eq_mul] at t
  have pn : 1 < n := Fintype.one_lt_card_iff_nontrivial.mpr ⟨a,b,hne⟩
  have pk : k ≤ n := by unfold k; omega
  have gap : (n:ℝ) * (n-1:ℝ) ≤ 4 * ((k:ℝ)*(n-k:ℕ)) := by
    rw [Nat.cast_sub pk]
    have odd : n = 2*k ∨ n = 2*k+1 := by unfold k; omega
    rcases odd with h|h <;> rw [h] <;> push_cast <;> nlinarith [(Nat.cast_nonneg (α := ℝ) k)]
  have pos : 1 < (n:ℝ) := by exact_mod_cast pn
  apply le_of_mul_le_mul_right _ (mul_pos (zero_lt_one.trans pos) (sub_pos.mpr pos))
  unfold hits
  linarith only [t,mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α := ℝ) (family V).card)]

theorem half (A : Mat V) (ha : ∀ p, 0 ≤ A p) (hz : ∀ i, A (i,i) = 0) :
    ∃ S : Finset V, bis V S.card ∧ m A / 2 ≤ Dynamic.score A S := by
  obtain ⟨S,hs,hk⟩ := exists_subset_card_eq
    (show Fintype.card V / 2 ≤ (univ : Finset V).card by rw [card_univ]; omega)
  have ne : (family V).Nonempty := ⟨S,mem_powersetCard.mpr ⟨hs,hk⟩⟩
  have lo (p : V × V) : (family V).card * A p ≤ 4 * (hits p * A p) := by
    rcases p with ⟨a,b⟩
    by_cases he : a=b
    · subst b; simp [hz]
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (many a b he) (ha _)
  have h := sum_le_sum (s := univ) (fun p _ => lo p)
  rw [← mul_sum,← mul_sum] at h
  have e : (∑ p, hits p * A p) = ∑ S ∈ family V, Dynamic.score A S := by
    simp only [hits,sum_mul]
    rw [sum_comm]
    simp [Dynamic.score,cutOf,inside,rect,hit,ite_mul]
  rw [e] at h
  obtain ⟨T,hT,hm⟩ := exists_max_image (family V) (Dynamic.score A) ne
  have g := sum_le_sum hm
  rw [sum_const,nsmul_eq_mul] at g
  refine ⟨T,(mem_powersetCard.mp hT).2,?_⟩
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (family V).card from Nat.cast_pos.mpr (card_pos.mpr ne))
  unfold m total
  linarith only [h,g]

end GraphRegularity.Ratio
