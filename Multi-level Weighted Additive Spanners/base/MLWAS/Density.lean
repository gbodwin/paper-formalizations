import MLWAS.Bundle
namespace MLWAS.Continuous.Pack
open Finset
noncomputable section
open scoped Classical
open Repair (bits hubBits)
variable {V : Type} {G : Continuous.Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j : ℝ} {a b k c N : ℕ} {D : Trip G}

def harm (n : ℕ) := ∑ i ∈ range n, (1:ℝ)/((i:ℝ)+1)
theorem harm_step (m n : ℕ) :
    (n:ℝ) ≤ (harm (m+n) - harm m)*(m+n:ℕ) := by
  unfold harm
  rw [sum_range_add,add_sub_cancel_left,sum_mul]
  conv_lhs => rw [← mul_one (n:ℝ),← nsmul_eq_mul,← card_range n,← sum_const]
  apply sum_le_sum
  intro i hi
  rw [one_div,inv_mul_eq_div,one_le_div (by positivity)]
  exact_mod_cast (show m+i+1 ≤ m+n from Nat.add_assoc .. |>.le.trans
    (Nat.add_le_add_left (mem_range.mp hi) _))

theorem harm_mono : Monotone harm := fun _ _ le => sum_le_sum_of_subset_of_nonneg
  (range_mono le) fun i _ _ => by positivity

theorem harm_pow (n : ℕ) : harm (2^n) ≤ n+1 := by
  induction n with
  | zero => simp [harm]
  | succ n ih =>
    have u : harm (2^(n+1)) ≤ harm (2^n) + 1 := by
      unfold harm
      rw [pow_succ,mul_two,sum_range_add]
      apply add_le_add le_rfl
      have a : ∀ i ∈ range (2^n), (1:ℝ)/(((2^n+i:ℕ):ℝ)+1) ≤ 1/(2^n:ℝ) :=
        fun i _ => one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
      apply (sum_le_card_nsmul _ _ _ a).trans
      rw [card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one_div,div_self (by positivity)]
    push_cast; linarith

variable [Fintype V] {T : Finset (Trip G)} {p : OptionId V}

def reachedBy (S : Finset V) (T : Finset (Trip G)) (p : OptionId V) :=
  T.filter (serves S p)
def score (S : Finset V) (T : Finset (Trip G)) (p : OptionId V) :=
  ((reachedBy S T p).card:ℝ) / scale p.2

def BestHub (S : Finset V) (T : Finset (Trip G)) (p : OptionId V) :=
  p ∈ options G.E G ∧ ∀ q ∈ options G.E G, score S T q ≤ score S T p

theorem unit_sum (ok : Spans G K (2*G.W) S) (m : D ∈ demand G S) :
    1 ≤ ∑ p ∈ options K G, if serves S p D then (1:ℝ)/scale p.2 else 0 := by
  obtain ⟨W,sub,j,lt,size,h⟩ := options_for ok m
  let U := W ×ˢ ({j} : Finset ℕ)
  have inc : U ⊆ options K G := fun _ g => mem_product.mpr
    ⟨sub (mem_product.mp g).1,by rw [mem_singleton.mp (mem_product.mp g).2]; exact mem_range.mpr lt⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => by split <;> positivity))
  apply le_trans _ (sum_le_sum (f := fun _ => (1:ℝ)/scale j) (fun p hp => ?_))
  · rw [sum_const,nsmul_eq_mul,mul_one_div,one_le_div (by unfold scale; positivity)]
    simpa [U] using (Nat.cast_le (α:=ℝ)).mpr size
  · obtain ⟨e,r⟩ := p
    obtain ⟨a,b⟩ := mem_product.mp hp
    obtain rfl := mem_singleton.mp b
    rw [ite_eq_left (h _ a)]

theorem density (ok : Spans G K (2*G.W) S) (m : T ⊆ demand G S) (b : BestHub S T p) :
    (T.card:ℝ) * scale p.2 ≤ (K.card:ℝ) * levels G * (reachedBy S T p).card := by
  have inc : options K G ⊆ options G.E G := fun _ a =>
    mem_product.mpr ⟨ok.1 (mem_product.mp a).1,(mem_product.mp a).2⟩
  have d := sum_le_sum (s := T) (fun t h => unit_sum ok (m h))
  rw [sum_const,nsmul_eq_mul,mul_one,sum_comm] at d
  have w : (T.card:ℝ) ≤ (options K G).card * score S T p := by
    rw [← nsmul_eq_mul]
    apply d.trans
    apply sum_le_card_nsmul
    intro q h
    apply le_trans _ (b.2 q (inc h))
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one_div]
    exact le_rfl
  unfold score options at w
  rw [card_product,card_range,Nat.cast_mul,← mul_div_assoc,le_div_iff₀ (by unfold scale; positivity)] at w
  exact w

end
end MLWAS.Continuous.Pack

