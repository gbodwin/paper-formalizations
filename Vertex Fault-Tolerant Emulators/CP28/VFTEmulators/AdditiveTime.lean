import VFTEmulators.MatrixRun
namespace VFTEmulators.Fast
open Finset
variable {n f : ℕ}
noncomputable section

def Guarantee (G : Graph (Fin n)) (A : Matrix n) (f : ℕ) (four : Bool) (r b : ℕ) :=
  bitCount n f four ≤ drawPoly n*(2*n) ∧
  Fintype.card (Random n f four) = 2^bitCount n f four ∧
  ∃ B : Finset (Random n f four),
    (n+1)^(3*f)*B.card ≤ 2^bitCount n f four ∧
    ∀ w : Random n f four, ticks A f four w ≤ poly n ∧
      (program A f four w).length = n*n ∧
      ∃ H : Graph (Fin n), denotes (program A f four w) H ∧ H.card ≤ b ∧
        (w ∉ B → Additive G H f r)

theorem additive_time (G : Graph (Fin n)) (A : Matrix n)
    (input : ∀ a b, A a b = true ↔ Adj G a b)
    (four : Bool) (hf : 0 < f) (hfn : f ≤ n) {b : ℕ}
    (big : edgeLimit n f four ≤ b) :
    Guarantee G A f four (slack four) b := by
  have r : draws n f four ≤ drawPoly n := (ready four hfn).2.2.1.le.trans (slots_le four hfn)
  have h : width n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have slots_eq : draws n f four = count n f four := (ready four hfn).2.2.1
  refine ⟨Nat.mul_le_mul r (Nat.mul_le_mul_left _ h),tape_card ..,?_⟩
  rw [← tape_card]
  suffices aux : ∃ B : Finset (Random n f four),
      (n+1)^(3*f)*B.card ≤ Fintype.card (Random n f four) ∧
      ∀ w : Random n f four, (result G (degree n f four) w).card ≤ b ∧
        (w ∉ B → Additive G (result G (degree n f four) w) f (slack four)) by
    obtain ⟨B,rare,ok⟩ := aux
    refine ⟨B,rare,fun w => ⟨time A four hfn w,?_,_,?_,ok w⟩⟩
    · simp only [program,evaluate,List.length_map,rows_length]
    unfold program
    rw [(ready four hfn).1]
    exact evaluate_spec A w _ input
  unfold Random
  rw [slots_eq]
  obtain ⟨B,rare,ok⟩ := draw_bound G four hf hfn
  exact ⟨B,rare,fun w => ⟨(size G four (hf.trans_le hfn) w).trans big,ok w⟩⟩

theorem theorem_1_4_time (G : Graph (Fin n)) (A : Matrix n)
    (input : ∀ a b, A a b = true ↔ Adj G a b) (hf : 0 < f) (hfn : f ≤ n) :
    Guarantee G A f false 2 (n*(2*scale n f false)*(1+24*Nat.clog 2 (n+1))) := by
  have a : n*f ≤ scale n f false ^ 2 := (scale_exact n f false).1
  have b : scale n f false + f ≤ 2*scale n f false := by nlinarith
  exact additive_time G A input false hf hfn (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ b))

theorem theorem_1_5_time (G : Graph (Fin n)) (A : Matrix n)
    (input : ∀ a b, A a b = true ↔ Adj G a b) (hf : 0 < f) (hfn : f ≤ n) :
    Guarantee G A f true 4 (n*(scale n f true + f)*(1+24*Nat.clog 2 (n+1))) :=
  additive_time G A input true hf hfn le_rfl
end
end VFTEmulators.Fast
