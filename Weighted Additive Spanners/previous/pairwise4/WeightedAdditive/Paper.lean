import WeightedAdditive.Parameters
open Finset
open scoped Classical
noncomputable section
namespace WA
variable {V : Type} {G : Graph V} {F H A B : Ed V} {Z Y : Finset V}
  {x y z : V} {a b c : ℝ} {i j d : ℕ}

variable {P : Finset (V × V)} {k b C q : ℕ}

theorem assemble (a : Round G P i c)
    (next : ∀ T : Finset (V × V), 128*#T ≤ #P → ∃ H, Spans G H T c ∧ #H ≤ j) :
    ∃ H, Spans G H P c ∧ #H ≤ i+j := by
  obtain ⟨A,sa,ca,T,ct,good⟩ := a
  obtain ⟨B,sp,cb⟩ := next T ct
  refine ⟨A ∪ B,⟨union_subset sa sp.1,?_⟩,(card_union_le ..).trans (Nat.add_le_add ca cb)⟩
  intro p h reach
  by_cases ht : p ∈ T
  · exact (sp.2 p ht reach).mono subset_union_right
  exact (good p h ht reach).mono subset_union_left

theorem slack (hk : 0 < k) (hmax : k ≤ 7) (hb : 0 < b)
    (step : ∀ q : ℕ, 0 < q → ∀ P : Finset (V × V), #P ≤ q^k → Round G P (C*q^b) c)
    (q : ℕ) (P : Finset (V × V)) (hp : #P ≤ q^k) :
    ∃ H, Spans G H P c ∧ #H ≤ 3*C*q^b := by
  by_cases hz : q = 0
  · simp [hz,Nat.ne_of_gt hk] at hp
    subst P
    exact ⟨∅,by simp [Spans]⟩
  let t := if q = 1 then 0 else (q+1)/2
  have lt : t < q := by unfold t; split <;> omega
  have red : 3*t ≤ 2*q := by unfold t; split <;> omega
  have power : 3*t^b ≤ 2*q^b := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
    rw [pow_succ',pow_succ' q,← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul red (Nat.pow_le_pow_left lt.le _)
  have a := step q (by omega) P hp
  have recur : ∀ T : Finset (V × V), 128*#T ≤ #P → ∃ H, Spans G H T c ∧ #H ≤ 3*C*t^b := by
    intro T hT
    apply slack hk hmax hb step t T
    by_cases he : q = 1
    · rw [he,one_pow] at hp
      omega
    have sm : q ≤ 2*t := by simp [t,he]; omega
    have hpow : 2^k ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) hmax
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 128)
    calc
      _ ≤ q^k := hT.trans hp
      _ ≤ (2*t)^k := Nat.pow_le_pow_left sm _
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_right _ hpow
  obtain ⟨H,sp,sz⟩ := assemble a recur
  have hmul := Nat.mul_le_mul_left C power
  rw [show C*(3*t^b) = 3*C*t^b by ring,show C*(2*q^b) = 2*(C*q^b) by ring] at hmul
  rw [mul_assoc 3 C (q^b)]
  exact ⟨H,sp,by omega⟩
termination_by q

theorem pairsPower (hk : 0 < k) (hmax : k ≤ 7) (hb : 0 < b)
    (step : ∀ q : ℕ, 0 < q → ∀ P : Finset (V × V), #P ≤ q^k → Round G P (C*q^b) c)
    (P : Finset (V × V)) :
    ∃ H, Spans G H P c ∧ #H^k ≤ (3*C*2^b)^k * #P^b := by
  obtain ⟨q,lo,hi⟩ := ceilRoot (n := #P) (Nat.ne_of_gt hk)
  obtain ⟨H,sp,sz⟩ := slack hk hmax hb step q P lo
  refine ⟨H,sp,(Nat.pow_le_pow_left sz k).trans ?_⟩
  rw [mul_pow,← pow_mul,mul_comm b k,pow_mul]
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi b)).trans
  rw [mul_pow (2^k),← mul_assoc,← pow_mul,mul_comm k b,pow_mul,← mul_pow]

theorem repeatRound (step : ∀ P : Finset (V × V), Round G P C c) (j : ℕ)
    (P : Finset (V × V)) (hp : #P < 2^j) : ∃ H, Spans G H P c ∧ #H ≤ j*C := by
  induction j generalizing P with
  | zero =>
    have : P = ∅ := card_eq_zero.mp (by rw [pow_zero] at hp; omega)
    subst P
    exact ⟨∅,by simp [Spans]⟩
  | succ j ih =>
    rw [pow_succ] at hp
    rw [Nat.succ_mul,add_comm]
    exact assemble (step P) (fun T ht => ih T (by omega))

variable [Fintype V]
local notation "n" => Fintype.card V

theorem emptyVertices (G : Graph V) (P : Finset (V × V)) (c : ℝ) (h : ¬ 0 < n) :
    Spans G ∅ P c := by
  have hp : #P ≤ n*n := by simpa using card_le_univ P
  have : P = ∅ := card_eq_zero.mp (by rw [show n = 0 by omega] at hp; simpa using hp)
  simp [this,Spans]

theorem theorem7 (G : Graph V) (P : Finset (V × V)) :
    ∃ H, Spans G H P (2*G.W) ∧ #H^3 ≤ (9228*n)^3 * #P := by
  by_cases hn : 0 < n
  · obtain ⟨H,sp,sz⟩ := pairsPower (G := G) (C := 1538*n) (k := 3) (b := 1)
      (c := 2*G.W) (by decide) (by decide) (by decide)
      (fun _ h _ hp => by rw [pow_one]; exact roundTwo G hn h hp) P
    exact ⟨H,sp,sz.trans (by apply le_of_eq; ring)⟩
  exact ⟨∅,emptyVertices _ _ _ hn,by simp⟩

theorem theorem8 (G : Graph V) (P : Finset (V × V)) :
    ∃ H, Spans G H P (4*G.W) ∧ #H^7 ≤ (453003300*n)^7 * #P^2 := by
  by_cases hn : 0 < n
  · obtain ⟨H,sp,sz⟩ := pairsPower (G := G) (C := 37750275*n) (k := 7) (b := 2)
      (c := 4*G.W) (by decide) (by decide) (by decide)
      (fun _ h _ hp => roundFourPairs G hn h hp) P
    rw [show 3*(37750275*n)*2^2 = 453003300*n by ring] at sz
    exact ⟨H,sp,sz⟩
  exact ⟨∅,emptyVertices _ _ _ hn,by simp⟩

theorem theorem9 (G : Graph V) (P : Finset (V × V)) :
    ∃ H, Spans G H P (8*G.W) ∧ #H^4 ≤ (3378*n)^4 * #P := by
  by_cases hn : 0 < n
  · obtain ⟨H,sp,sz⟩ := pairsPower (G := G) (C := 563*n) (k := 4) (b := 1)
      (c := 8*G.W) (by decide) (by decide) (by decide)
      (fun _ h _ hp => by rw [pow_one]; exact roundEight G hn h hp) P
    exact ⟨H,sp,sz.trans (by apply le_of_eq; ring)⟩
  exact ⟨∅,emptyVertices _ _ _ hn,by simp⟩

theorem theorem11 (G : Graph V) :
    ∃ H, Spans G H univ (4*G.W) ∧
      #H^5 ≤ (151001100*(Nat.log 2 (n*n)+1))^5 * n^7 := by
  by_cases hn : 0 < n
  · obtain ⟨q,lo,hi⟩ := ceilRoot («n» := n) (k := 5) (by decide)
    have hq : 0 < q := Nat.pos_of_ne_zero (fun h => by simp [h] at lo; omega)
    let t := Nat.log 2 (n*n)+1
    obtain ⟨H,sp,sz⟩ := repeatRound (roundFourAll G hn hq lo) t univ
      (by simpa [t] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n*n))
    refine ⟨H,sp,(Nat.pow_le_pow_left sz 5).trans ?_⟩
    rw [mul_pow,mul_pow (37750275*n),show (q^2)^5 = (q^5)^2 by ring]
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi 2))).trans
    dsimp [t]
    apply le_of_eq
    ring
  exact ⟨∅,emptyVertices _ _ _ hn,by simp⟩

end WA
