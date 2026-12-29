import Driver
/-! Rational arithmetic with explicit binary magnitude bounds. -/
namespace Heights
open Sketch Finset
variable {a b m n : ℕ} {x y : ℚ}

/-- Each unsigned magnitude fits in b+1 bits. The sign is separate. -/
def Small (b : ℕ) (x : ℚ) : Prop := x.num.natAbs ≤ 2^b ∧ x.den ≤ 2^b

theorem Small.bits (h : Small b x) : x.num.natAbs < 2^(b+1) ∧ x.den < 2^(b+1) := by
  have he : 2^b < 2^(b+1) := by
    rw [pow_succ]
    have : 0 < 2^b := by positivity
    omega
  exact ⟨h.1.trans_lt he,h.2.trans_lt he⟩

theorem Small.up (h : Small a x) (hab : a ≤ b) : Small b x :=
  let hh := Nat.pow_le_pow_right (by decide : 0 < 2) hab
  ⟨h.1.trans hh,h.2.trans hh⟩

theorem small_zero (b : ℕ) : Small b 0 := by
  exact Small.up (a := 0) (by simp [Small]) (Nat.zero_le _)

theorem small_one (b : ℕ) : Small b 1 :=
  Small.up (a := 0) (by simp [Small]) (Nat.zero_le _)

theorem Small.mul (hx : Small a x) (hy : Small b y) : Small (a+b) (x*y) := by
  unfold Small
  rw [Rat.num_mul,Rat.den_mul,pow_add]
  refine ⟨(Int.natAbs_ediv_le_natAbs _ _).trans ?_,
          (Nat.div_le_self _ _).trans (Nat.mul_le_mul hx.2 hy.2)⟩
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul hx.1 hy.1

theorem Small.add (hx : Small a x) (hy : Small b y) : Small (a+b+1) (x+y) := by
  unfold Small
  rw [Rat.num_add,Rat.den_add,pow_succ,pow_add,mul_two]
  refine ⟨(Int.natAbs_ediv_le_natAbs _ _).trans ((Int.natAbs_add_le _ _).trans ?_),
    (Nat.div_le_self _ _).trans ((Nat.mul_le_mul hx.2 hy.2).trans (Nat.le_add_right _ _))⟩
  simp only [Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.add_le_add (Nat.mul_le_mul hx.1 hy.2)
    ((Nat.mul_le_mul hy.1 hx.2).trans (Nat.mul_comm _ _).le)

theorem Small.sub (hx : Small a x) (hy : Small b y) : Small (a+b+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add (by simpa [Small] using hy : Small b (-y))

theorem Small.inv (hx : Small a x) : Small a x⁻¹ := by
  unfold Small
  rw [Rat.num_inv,Rat.den_inv,Int.natAbs_mul,Int.natAbs_natCast]
  constructor
  · have hs : x.num.sign.natAbs ≤ 1 := by
      rcases lt_trichotomy x.num 0 with h|h|h
      · simp [Int.sign_eq_neg_one_of_neg h]
      · simp [h]
      · simp [Int.sign_eq_one_of_pos h]
    exact (Nat.mul_le_mul_right x.den hs).trans (by simpa using hx.2)
  · split
    · exact Nat.one_le_pow _ _ (by decide)
    · exact hx.1

theorem Small.div (hx : Small a x) (hy : Small b y) : Small (a+b) (x/y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

theorem small_sum {ι : Type} (s : Finset ι) (u : ι → ℚ)
    (h : ∀ i, Small b (u i)) : Small (s.card*(b+1)) (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact small_zero _
  | @insert i t hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.succ_mul,
      show t.card * (b+1) + (b+1) = b + t.card * (b+1) + 1 by omega]
    exact (h i).add ih

def Bounded (b : ℕ) (A : Q m n) := ∀ i j, Small b (A i j)
variable {A B : Q m n}
theorem Bounded.up (h : Bounded a A) (hle : a ≤ b) : Bounded b A :=
  fun i j => (h i j).up hle
theorem bound_zero (b : ℕ) : Bounded b (0 : Q m n) := fun _ _ => small_zero _
theorem Bounded.add (ha : Bounded a A) (hb : Bounded b B) : Bounded (a+b+1) (A+B) :=
  fun i j => (ha i j).add (hb i j)
theorem Bounded.sub (ha : Bounded a A) (hb : Bounded b B) : Bounded (a+b+1) (A-B) :=
  fun i j => (ha i j).sub (hb i j)

def innerBits (m n b : ℕ) := m * (n * (b+b+1) + 1)
def ratioBits (m n b : ℕ) := innerBits m n b + innerBits m n b
def stage (m n b : ℕ) := b + (ratioBits m n b + b) + 1

theorem inner (ha : Bounded b A) (hb : Bounded b B) :
    Small (innerBits m n b) (dot A B) := by
  unfold dot innerBits
  have aux (i : Fin m) := small_sum univ (fun j => A i j * B i j)
    (fun j => (ha i j).mul (hb i j))
  simpa only [card_univ,Fintype.card_fin] using
    small_sum univ (fun i => ∑ j, A i j * B i j) aux

theorem ratio (ha : Bounded b A) (hb : Bounded b B) :
    Small (ratioBits m n b) (dot A B / dot B B) :=
  (inner ha hb).div (inner hb hb)

theorem line_bound (ha : Bounded b A) (hb : Bounded b B) :
    Bounded (ratioBits m n b + b) (line A B) :=
  fun i j => (ratio ha hb).mul (hb i j)

def fitBits (m n : ℕ) : ℕ → ℕ → ℕ
  | 0,b => b
  | k+1,b => let c := stage m n b; c + fitBits m n k c + 1

theorem fit_le (m n k b : ℕ) : b ≤ fitBits m n k b := by
  cases k with
  | zero => exact le_rfl
  | succ k => rw [fitBits]; unfold stage; omega

theorem fit_bound (ha : Bounded b A) (k : ℕ) (L : List (Q m n))
    (hl : ∀ D ∈ L, Bounded b D) : Bounded (fitBits m n k b) (fit A k L) := by
  induction k generalizing b L with
  | zero => rw [fit]; exact bound_zero _
  | succ k ih =>
    cases L with
    | nil => rw [fit]; exact bound_zero _
    | cons D L =>
      obtain ⟨hd,ht⟩ := List.forall_mem_cons.mp hl
      rw [fit,fitBits]
      refine ((line_bound ha hd).up (by unfold stage; omega)).add
        (ih (ha.up (by unfold stage; omega)) _ ?_)
      intro M hm
      obtain ⟨N,hn,rfl⟩ := List.mem_map.mp hm
      exact (ht N hn).sub (line_bound (ht N hn) hd)
end Heights
