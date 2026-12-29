prelude
import LocalGraph
namespace LocalGraph
open JointCover Coins Sample Rounding
variable {n k b d : Nat}

structure Window (n b k : Nat) : Prop where
  bp : 0 < b
  even : ∃ d, b = 2*d
  kp : 0 < k
  low : 4*(b*b)*k+2 ≤ n
  high : n ≤ 8*(b*b)*k

structure Rich (f : State n) (b k : Nat) : Prop where
  few : ∀ x, (adj f x).length ≤ 16*b*k+k
  many : ∀ x, b*k ≤ (adj f x).length
  mix : ∀ x y, k ≤ (common f x y).length

theorem degree_law (hb : 0 < b) (x : V n) :
    Trials (samples n b) (row x) (unit x) b :=
  trials (u := key x) hb (fun _ _ => pair _) (fun _ _ _ _ h => inject h)

theorem codeg_law (hb : 0 < b) {x y : V n} (he : x ≠ y) :
    Trials (samples n b) (rest x y) (fun z f => unit x z f && unit y z f) (b*b) := by
  apply double (u := key x) (v := key y) hb (fun _ _ => pair _) (fun _ _ => pair _)
    (fun _ _ _ _ h => inject h) (fun _ _ _ _ h => inject h)
  intro z hz w _ h
  rcases sides h with hd|hd
  · exact he hd.1.symm
  · exact ((rest_mem _ _ _).mp hz).2 hd.1.symm

theorem small (h : Window n b k) (x : V n) :
    count (samples n b) (fun f => (adj f x).length < b*k)*2^k ≤ (samples n b).length := by
  have hl : 4*b*(b*k) ≤ (row x).length := by
    rw [row_len,show 4*b*(b*k)=4*(b*b)*k by ac_rfl]; have := h.low; omega
  have e := lower (row_nd x) (degree_law h.bp x) h.bp hl
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_mul_of_pos_left k h.bp))) e

theorem big (h : Window n b k) (x : V n) :
    count (samples n b) (fun f => 16*b*k+k < (adj f x).length)*2^k ≤ (samples n b).length := by
  obtain ⟨d,rfl⟩ := h.even
  apply upper (k := k) (t := 16*(2*d)*k) (row_nd x) (degree_law h.bp x)
    (by have := h.bp; omega)
  rw [row_len]
  apply Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans h.high (Nat.le_of_eq _))
  rw [show 16 = 8*2 by decide]; ac_rfl

theorem sparse (h : Window n b k) (x y : V n) :
    count (samples n b) (fun f => (common f x y).length < k)*2^k ≤ (samples n b).length := by
  by_cases he : x = y
  · subst y
    have eq (f : State n) : common f x x = adj f x := by
      simp [common,rest,List.erase_of_not_mem (show x ∉ row x by simp),adj]
    apply Nat.le_trans _ (small h x)
    apply Nat.mul_le_mul_right
    unfold count
    apply mono
    intro f _
    simp only [eq]
    by_cases hl : (adj f x).length < k
    · simp [hl,Nat.lt_of_lt_of_le hl (Nat.le_mul_of_pos_left k h.bp)]
    · simp [hl]
  have hl : 4*(b*b)*k ≤ (rest x y).length := by
    rw [rest,List.length_erase_of_mem (show y ∈ row x by simp [Ne.symm he]),row_len]
    have := h.low; omega
  exact lower (rest_nd x y) (codeg_law h.bp he) (Nat.mul_pos h.bp h.bp) hl

theorem simultaneous (h : Window n b k) :
    count (samples n b) (fun f => ¬ Rich f b k)*2^k ≤
      (n*n+n+n)*(samples n b).length := by
  let xs := samples n b
  let bad := fun f : State n => ∃ x y, (common f x y).length < k
  let lo := fun f : State n => ∃ x, (adj f x).length < b*k
  let hi := fun f : State n => ∃ x, 16*b*k+k < (adj f x).length
  have h₁ : count xs bad*2^k ≤ n*n*xs.length := by
    rw [← inventory n]
    apply Rounding.union (fails := fun e f => (common f e.1 e.2).length < k)
    · rintro f _ ⟨x,y,hx⟩; exact ⟨(x,y),pair _,hx⟩
    · exact fun e _ => sparse h _ _
  have h₂ : count xs lo*2^k ≤ n*xs.length :=
    Nat.le_trans (Rounding.union (ys := vs n) (fails := fun x f => (adj f x).length < b*k)
      (fun _ _ ⟨x,hx⟩ => ⟨x,mem _,hx⟩) (fun x _ => small h x)) (by simp [size,xs])
  have h₃ : count xs hi*2^k ≤ n*xs.length :=
    Nat.le_trans (Rounding.union (ys := vs n) (fails := fun x f => 16*b*k+k < (adj f x).length)
      (fun _ _ ⟨x,hx⟩ => ⟨x,mem _,hx⟩) (fun x _ => big h x)) (by simp [size,xs])
  rw [Nat.add_mul,Nat.add_mul]
  apply Nat.le_trans _ (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃)
  rw [← Nat.add_mul,← Nat.add_mul]
  apply Nat.mul_le_mul_right
  unfold count
  rw [← mplus,← mplus]
  apply mono
  intro f _
  by_cases hb : bad f
  · simp [hb,bit]; split <;> omega
  by_cases hl : lo f
  · simp [hl,bit]; split <;> omega
  by_cases hh : hi f
  · simp [hh,bit]; split <;> omega
  have ok : Rich f b k := ⟨fun x => Nat.le_of_not_gt fun t => hh ⟨x,t⟩,
    fun x => Nat.le_of_not_gt fun t => hl ⟨x,t⟩,
    fun x y => Nat.le_of_not_gt fun t => hb ⟨x,y,t⟩⟩
  simp [ok]
end LocalGraph
