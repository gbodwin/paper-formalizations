import Spanning.RankError

namespace Spanning.Shuffle
open Random Finset Prepare Color
variable {n D C r : ℕ}

def width (n C : ℕ) := Nat.clog 2 n + Nat.clog 2 C

def slots (n C r : ℕ) := n*min (samples n C r) n+n

abbrev Coins (n C r : ℕ) := Seed (25*Nat.clog 2 n) (width n C) (slots n C r)

def realizeTape (I : Input n) (dp : 0 < D) (C r : ℕ) (x : Coins n C r) :=
  Random.fixed x (lottery I dp (samples n C r))

theorem fit_width (cp : 0 < C) (scale : D ≤ C*n) :
    n ≤ 2^width n C ∧ D ≤ 2^width n C := by
  rw [width,pow_add,mul_comm]
  have h := Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) C)
    (Nat.le_pow_clog (by decide : 1 < 2) n)
  exact ⟨(Nat.le_mul_of_pos_left _ cp).trans h,scale.trans h⟩

theorem bits (n C r : ℕ) :
    slots n C r * (25*Nat.clog 2 n) * width n C ≤
      n*(100*C*r*Nat.clog 2 n+1)*(25*Nat.clog 2 n)*width n C := by
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  rw [slots,Nat.mul_add n _ 1,mul_one]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  exact (min_le_left _ _).trans_eq (by unfold samples; ring)

theorem fair_regular (I : Input n) (m : Mode) (hn : 1 < n)
    (dp : 0 < D) (cp : 0 < C) (rp : 0 < r) (b : r ≤ C*D)
    (lower : ∀ v, D ≤ C*deg I.graph v) (upper : ∀ v, deg I.graph v ≤ C*D) :
    average (fun x : Coins n C r => penalty I m D C r (realizeTape I dp C r x)) ≤
      1/((n^21:ℕ):ℚ) := by
  have scale : D ≤ C*n := by
    let v : Vertex n := ⟨0,by omega⟩
    have a := (lower v).trans (Nat.mul_le_mul_left C (card_le_univ (nb I.graph v)))
    rwa [Fintype.card_fin] at a
  obtain ⟨large,wide⟩ := fit_width cp scale
  have pos : ∀ t, 0 ≤ penalty I m D C r t := by
    intro t
    cases t with
    | none => exact zero_le_one
    | some t => rw [penalty]; split <;> norm_num
  exact (lottery_compiled I dp (samples n C r) (25*Nat.clog 2 n) large wide
    (penalty I m D C r) rfl pos).trans ((add_le_add
      (ideal_loss I m hn dp cp rp b lower upper) le_rfl).trans (error_budget hn _))

end Spanning.Shuffle
