import Switch.Budget
import Density.Template
namespace VeryFaulty.Unit.Switch
open Fintype Matching
set_option exponentiation.threshold 200000
set_option maxHeartbeats 1200000

def base (a : ℕ) := 2*a
def side (a : ℕ) := a * (base a)^34999
def scale (a : ℕ) := (base a)^a
def pairs (a : ℕ) :=
  (side a ^ a * side a ^ (a-3) * (scale a)^9999 * (scale a)^24999)^2
def loss (a : ℕ) := (4^a * (side a)^3)^2
variable {a : ℕ}

theorem params (ha : 4 ≤ a) : 2*side a = base a ^ 35000 ∧ a+1 < side a ∧
    a ≤ scale a ∧ (2*side a)^a = scale a ^ 35000 := by
  have b : a+a = base a := by unfold base; omega
  have eq : 2*side a = base a ^ 35000 := by
    unfold side; rw [← mul_assoc]; change base a * _ = _
    rw [pow_succ' (base a) 34999]
  have bi : 1 < base a := by omega
  refine ⟨eq,?_,le_trans (by omega : a ≤ base a) (Nat.le_pow (by omega)),?_⟩
  · have : 2 ≤ base a ^ 34999 := le_trans (by omega : 2 ≤ base a) (Nat.le_pow (by decide))
    exact lt_of_lt_of_le (by omega : a+1 < a*2) (Nat.mul_le_mul_left _ this)
  · rw [eq,scale,← pow_mul,← pow_mul,mul_comm]

theorem identity (ha : 4 ≤ a) :
    (scale a)^89998 * (scale a)^119998 = loss a * pairs a := by
  obtain ⟨_,_,_,e⟩ := params ha
  have eq : (2*side a)^a * (2*side a)^a = 4^a * side a ^ 3 * side a ^ a * side a ^ (a-3) := by
    calc
      _ = (2*2)^a * side a ^ a * side a ^ a := by rw [mul_pow,mul_pow]; ring
      _ = 4^a * side a ^ a * side a ^ (3+(a-3)) := by rw [show 3+(a-3)=a by omega]
      _ = _ := by rw [pow_add]; ring
  rw [e] at eq
  unfold loss pairs
  calc
    _ = (scale a ^ 35000 * scale a ^ 35000 * scale a ^ 9999 * scale a ^ 24999)^2 := by ring
    _ = _ := by rw [eq]; ring

theorem near : Density.NearFull (fun a => scale a ^ 180000)
    (fun a => scale a ^ 89998 * scale a ^ 119998) pairs := by
  intro k hk
  refine ⟨max 4 (max (4^(2*k)) (35000*(3*(2*k)))),fun a ha => ?_⟩
  obtain ⟨h4,hk1,hk2⟩ := (show 4 ≤ a ∧ 4^(2*k) ≤ a ∧ 35000*(3*(2*k)) ≤ a by simpa only [ge_iff_le,max_le_iff] using ha)
  obtain ⟨e,b,c,_⟩ := params (show 4 ≤ a by omega)
  have h1 : 1 ≤ scale a := by omega
  have u : (4^a)^(2*k) ≤ scale a := by
    rw [← pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (by unfold base; omega) _
  have v : (side a ^3)^(2*k) ≤ scale a := by
    calc
      _ ≤ ((base a ^ 35000)^3)^(2*k) := by gcongr; omega
      _ = base a ^ (35000*(3*(2*k))) := by rw [← pow_mul,← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by unfold base; omega) (by omega)
  dsimp only; rw [identity h4,mul_pow]
  apply Nat.mul_le_mul_right
  unfold loss
  rw [← pow_mul,mul_pow]
  apply (Nat.mul_le_mul u v).trans
  rw [← sq]
  exact Nat.pow_le_pow_right h1 (by decide)

theorem realizeLarge (ha : 2^712 ≤ a) :
    Realizes (scale a ^ 180000) (scale a ^ 89998) (scale a ^ 119998) (pairs a) (scale a ^ 2) := by
  obtain ⟨_,b,c,e⟩ := params (show 4 ≤ a by omega)
  let m := side a
  have big : a+1 < m := b
  have hm : 1 < m := by omega
  have sz : (a*m^2+1)*card (Fin (m^(a-3))) < m^a := by
    rw [card_fin]
    calc
      _ < m^3 * m^(a-3) := by
        apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
        have : 0 < m^2 := by positivity
        calc
          _ ≤ (a+1)*m^2 := by rw [Nat.succ_mul]; omega
          _ < m*m^2 := Nat.mul_lt_mul_of_pos_right big this
          _ = _ := by ring
      _ = _ := by rw [← pow_add,show 3+(a-3)=a by omega]
  obtain ⟨M⟩ := Matching.build _ sz
  have hh : 2^712 ≤ scale a := ha.trans c
  have hc : card (Box a m) ≤ scale a ^ 35000 := by
    simp only [Box,card_fun,card_fin,← e]
    exact Nat.pow_le_pow_left (by change m ≤ 2*m; omega) _
  have hr : card (Fin (m^(a-3))) ≤ scale a ^ 35000 := by
    rw [card_fin]
    apply le_trans _ hc
    simp only [Box,card_fun,card_fin]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hu : card (Box a (2*m)) = scale a ^ 35000 := by
    simp only [Box,card_fun,card_fin]; exact e
  obtain ⟨F⟩ := geom hh hr
  have even : 2 ∣ scale a ^ 2 := by
    have e1 : 2 ∣ base a := dvd_mul_right 2 a
    have e2 : 2 ∣ scale a := dvd_pow e1 (by omega)
    exact dvd_pow e2 (by decide)
  obtain ⟨fit,hl⟩ := evenFit even
  have f := construct M F (by positivity) (by unfold arm; omega) fit hl (expandedBudget hh hc hr hu)
  rw [hu] at f
  simp only [West,East,Box,card_fun,card_fin] at f
  rw [← pow_add,← pow_add,← pow_mul,← pow_mul] at f
  exact f
end VeryFaulty.Unit.Switch
