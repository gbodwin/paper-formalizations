import PublicGoods.RationalBatch
set_option autoImplicit false
namespace PublicGoods.Exact.Bits

def Small (b : ℕ) (q : ℚ) := q.num.natAbs ≤ 2^b ∧ q.den ≤ 2^b
def bitTest (b a : ℕ) := a ≤ 1 ∨ (a-1).log2 < b
instance (b a : ℕ) : Decidable (bitTest b a) := by unfold bitTest; infer_instance

theorem bitTest_iff (b a : ℕ) : bitTest b a ↔ a ≤ 2^b := by
  by_cases h : a ≤ 1
  · exact iff_of_true (Or.inl h) (h.trans (Nat.one_le_two_pow))
  rw [bitTest,or_iff_right h,Nat.log2_lt (by omega : a-1 ≠ 0)]
  omega

instance (b : ℕ) (q : ℚ) : Decidable (Small b q) :=
  decidable_of_iff (bitTest b q.num.natAbs ∧ bitTest b q.den)
    (and_congr (bitTest_iff _ _) (bitTest_iff _ _))

namespace Small
variable {a b : ℕ} {p q : ℚ}

theorem mono (h : Small a p) (he : a ≤ b) : Small b p :=
  ⟨h.1.trans (Nat.pow_le_pow_right (by decide) he),h.2.trans (Nat.pow_le_pow_right (by decide) he)⟩

theorem zero (b : ℕ) : Small b 0 := (by decide : Small 0 0).mono (Nat.zero_le _)
theorem one (b : ℕ) : Small b 1 := (by decide : Small 0 1).mono (Nat.zero_le _)

theorem neg (hp : Small a p) : Small a (-p) := by simpa [Small] using hp

theorem mul (hp : Small a p) (hq : Small b q) : Small (a+b) (p*q) := by
  unfold Small
  rw [Rat.num_mul,Rat.den_mul,pow_add]
  exact ⟨(Int.natAbs_ediv_le_natAbs _ _).trans (by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul hp.1 hq.1),
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul hp.2 hq.2)⟩

theorem add (hp : Small a p) (hq : Small b q) : Small (a+b+1) (p+q) := by
  unfold Small
  rw [Rat.num_add,Rat.den_add,pow_succ,pow_add,mul_two]
  constructor
  · apply (Int.natAbs_ediv_le_natAbs _ _).trans
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,
      Nat.mul_comm q.num.natAbs]
    exact Nat.add_le_add (Nat.mul_le_mul hp.1 hq.2) (Nat.mul_le_mul hp.2 hq.1)
  exact (Nat.div_le_self _ _).trans ((Nat.mul_le_mul hp.2 hq.2).trans (Nat.le_add_right _ _))

theorem sub (hp : Small a p) (hq : Small b q) : Small (a+b+1) (p-q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem total {ι : Type} (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, Small a (f i)) :
    Small (s.card * (a+1)) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul]
    exact ((hf i (Finset.mem_insert_self _ _)).add (ih (fun j hj =>
      hf j (Finset.mem_insert_of_mem hj)))).mono (by omega)

theorem sum {n : ℕ} (f : Fin n → ℚ) (hf : ∀ i, Small a (f i)) :
    Small (n * (a+1)) (∑ i, f i) := by
  simpa using total Finset.univ f (fun i _ => hf i)

theorem ratio {u v : ℤ} (hu : u.natAbs ≤ 2^a) (hv : v.natAbs ≤ 2^a) (hn : v ≠ 0) :
    Small a ((u:ℚ)/v) := by
  unfold Small
  rw [← Rat.divInt_eq_div,Rat.num_divInt,Rat.den_divInt,ite_eq_right hn]
  refine ⟨(Int.natAbs_ediv_le_natAbs _ _).trans ?_,(Nat.div_le_self _ _).trans hv⟩
  simpa [Int.natAbs_mul,Int.natAbs_sign,hn] using hu
end Small

variable {n k b : ℕ}

def Sized (b : ℕ) (r : Row n) := Small b r.bias ∧ ∀ j, Small b (r.coeff j)
def Input (b : ℕ) (D : Data n k) (a : QV n) := (∀ i l, Sized b (D i l)) ∧ ∀ i, Small b (a i)
def evalWidth (n b c : ℕ) := b + n*(b+c+1) + 1

theorem pay_width {D : Data n k} {x : QV n} {c : ℕ}
    (h : ∀ i l, Sized b (D i l)) (hx : ∀ i, Small c (x i)) (i : Fin n) :
    Small (evalWidth n b c) (payQ D x i) := by
  obtain ⟨l,_,hl⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun l => (D i l).evalQ x)
  rw [payQ,hl]
  exact (h i l).1.add (Small.sum _ fun j => ((h i l).2 j).mul (hx j))
end PublicGoods.Exact.Bits
