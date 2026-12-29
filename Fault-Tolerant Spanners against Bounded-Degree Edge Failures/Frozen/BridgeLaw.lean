prelude
import Banks
namespace WalkMix
open LocalGraph JointCover Sample Coins Rounding
variable {n N b u k m : Nat} {f : State n}

structure Range (n b u k m : Nat) : Prop where
  bp : 0 < b
  even : ∃ e, b = 2*e
  kp : 0 < k
  degree : k ≤ u
  low : 16*b*u+1 ≤ n
  high : n ≤ 20*b*u
  middle : k ≤ m
  expected : 4*b*m ≤ u*u
  compare : u*u ≤ 8*b*m

structure Good (f : State n) (u m : Nat) : Prop where
  reg : Regular f (4*u) (41*u)
  join : ∀ x y, m ≤ bridges u x y f

theorem small (h : Range n b u k m) (x : V n) :
    count (samples n b) (fun f => deg f x < 4*u)*2^k ≤ (samples n b).length := by
  have hl : 4*b*(4*u) ≤ (row x).length := by
    rw [row_len,show 4*b*(4*u)=16*b*u by rw [show 16=4*4 by decide]; ac_rfl]
    have := h.low; omega
  apply Nat.le_trans _ (lower (row_nd x) (degree_law h.bp x) h.bp hl)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by have := h.degree; omega))

theorem big (h : Range n b u k m) (x : V n) :
    count (samples n b) (fun f => 41*u < deg f x)*2^k ≤ (samples n b).length := by
  obtain ⟨d,rfl⟩ := h.even
  have he : (row x).length ≤ d*(40*u) := by
    rw [row_len]
    apply Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans h.high (Nat.le_of_eq _))
    rw [show 40=20*2 by decide]; ac_rfl
  apply Nat.le_trans _ (upper (k := u) (row_nd x) (degree_law h.bp x) (by have := h.bp; omega) he)
  rw [show 41*u=40*u+u by omega]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h.degree)

def miss (u m : Nat) (x y : V n) (f : State n) :=
  Regular f (4*u) (41*u) ∧ bridges u x y f < m

theorem sparse (h : Range n b u k m) (x y : V n) :
    count (samples n b) (miss u m x y)*2^k ≤ (samples n b).length := by
  apply stratify _ (banks u x y)
  intro a
  let l := fiber (samples n b) (banks u x y) a
  by_cases hw : ∃ f ∈ l, miss u m x y f
  · obtain ⟨f,hf,r,_⟩ := hw
    have ha := of_decide_eq_true (List.mem_filter.mp hf).2
    have hs : Split f u x y a := ha ▸ divide r x y
    have he : 4*b*m ≤ (pool a).length := by rw [pool_size hs]; exact h.expected
    apply Nat.le_trans _ (lower (distinct hs) (exposed h.bp hs) h.bp he)
    apply Nat.mul_le_mul _ (Nat.pow_le_pow_right (by decide) h.middle)
    apply mono
    intro g hg
    have eq : banks u x y g = a := of_decide_eq_true (List.mem_filter.mp hg).2
    by_cases hh : miss u m x y g
    · have hb := hh.2
      rw [bridges,eq] at hb
      simp [hh,hb]
    · simp [hh]
  · have hz : count l (miss u m x y) = 0 := by
      unfold count
      rw [Host.list_congr (g := fun _ => 0) (fun f hf => Sample.no (fun hm => hw ⟨f,hf,hm⟩)),mconst,Nat.mul_zero]
    change count l _ * _ ≤ l.length
    simp [hz]

theorem simultaneous (h : Range n b u k m) :
    count (samples n b) (fun f => ¬ Good f u m)*2^k ≤
      (n*n+n+n)*(samples n b).length := by
  let xs := samples n b
  let bad := fun f : State n => ∃ x y, miss u m x y f
  let lo := fun f : State n => ∃ x, deg f x < 4*u
  let hi := fun f : State n => ∃ x, 41*u < deg f x
  have h₁ : count xs bad*2^k ≤ n*n*xs.length := by
    rw [← inventory n]
    apply Rounding.union (fails := fun e f => miss u m e.1 e.2 f)
    · rintro f _ ⟨x,y,hx⟩; exact ⟨(x,y),pair _,hx⟩
    · exact fun e _ => sparse h _ _
  have h₂ : count xs lo*2^k ≤ n*xs.length :=
    Nat.le_trans (Rounding.union (ys := vs n) (fails := fun x f => deg f x < 4*u)
      (fun _ _ ⟨x,hx⟩ => ⟨x,mem _,hx⟩) (fun x _ => small h x)) (by simp [LocalGraph.size,xs])
  have h₃ : count xs hi*2^k ≤ n*xs.length :=
    Nat.le_trans (Rounding.union (ys := vs n) (fails := fun x f => 41*u < deg f x)
      (fun _ _ ⟨x,hx⟩ => ⟨x,mem _,hx⟩) (fun x _ => big h x)) (by simp [LocalGraph.size,xs])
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
  have hr : Regular f (4*u) (41*u) :=
    ⟨by have := h.kp; have := h.degree; omega,fun x => Nat.le_of_not_gt fun t => hl ⟨x,t⟩,
     fun x => Nat.le_of_not_gt fun t => hh ⟨x,t⟩,by omega⟩
  have ok : Good f u m := ⟨hr,fun x y => Nat.le_of_not_gt fun t => hb ⟨x,y,hr,t⟩⟩
  simp [ok]

theorem global_bound (w : Range n b u k m) (hn : n ≤ N) (hk : 8*(N.log2+1)+2 ≤ k) :
    Lottery.safe (samples n b) (fun f => Good f u m) (N^6) := by
  have hN : 0 < N := by have := w.low; omega
  refine ⟨by rw [samples,Coins.size w.bp]; exact Nat.pow_pos w.bp,?_⟩
  have h : N^6*(n*n+n+n) ≤ 2^k :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul hn hn) hn) hn)) (mass_bound hk)
  apply Nat.le_of_mul_le_mul_right (c := n*n+n+n) _ (by have := w.low; omega)
  rw [Nat.mul_assoc,Nat.mul_comm (samples _ _).length]
  exact Nat.le_trans (Nat.mul_le_mul_left _ h) (simultaneous w)

end WalkMix
