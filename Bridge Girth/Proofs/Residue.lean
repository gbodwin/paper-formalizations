import Charge
set_option autoImplicit false
namespace Bridge.Clean
variable {P V : Type} {E : Edge P V} {s : Rows P V} {ps : List P} {vs : List V}
  {n p k T L g A a b h d : Nat}

def heavyAt (E : Edge P V) (s : Rows P V) (k g h : Nat) (r : P) (x : V) :=
  h ≤ count s (conflict E k g (r,x))

/-- Rebuild all precedence and return relations after each round. -/
noncomputable def residual (E : Edge P V) (s : Rows P V) (k g h : Nat) : Nat → Rows P V
  | 0 => s
  | i+1 => let K := heavyAt E s k g h
           residual (restrict E K) (retained s K) k g h i

theorem nest (E : Edge P V) (s : Rows P V) (K H : P → V → Prop) :
    restrict (restrict E K) H = restrict E (fun r x => K r x ∧ H r x) ∧
    retained (retained s K) H = retained s (fun r x => K r x ∧ H r x) := by
  constructor
  · funext r x y
    apply propext
    exact ⟨fun e => ⟨e.1.1,⟨e.1.2.1,e.2.1⟩,e.1.2.2,e.2.2⟩,
      fun e => ⟨⟨e.1,e.2.1.1,e.2.2.1⟩,e.2.1.2,e.2.2.2⟩⟩
  unfold retained select
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases hk : K x.1 x.2 <;> by_cases hh : H x.1 x.2 <;> simp [hk,hh]

theorem residualSub (E : Edge P V) (s : Rows P V) (k g h d : Nat) :
    (residual E s k g h d).Sublist s := by
  induction d generalizing E s with
  | zero => exact List.Sublist.refl _
  | succ i ih => exact (ih _ _).trans sub

/-- A single rebuilt system witnesses the guarantee. No replication
of any incidence, ground vertex, path label or demand budget is used. -/
theorem Data.peel (data : Data E s ps vs) (free : Free E All k) (g h d : Nat) :
    ∃ K : P → V → Prop, NoBypass (restrict E K) g ∧
      s.length ≤ d*h*(retained s K).length + (residual E s k g h d).length := by
  induction d generalizing E s with
  | zero =>
    obtain ⟨K,ok,_⟩ := data.chooseSafe free g h
    exact ⟨K,ok,by simp [residual]⟩
  | succ d ih =>
    let M := heavyAt E s k g h
    obtain ⟨K,ok,bound⟩ := data.chooseSafe free g h
    obtain ⟨H,safe,ind⟩ := ih (data.filtered M) (free.restrictTo M)
    change s.length ≤ h*(retained s K).length + (retained s M).length at bound
    let J := fun r x => M r x ∧ H r x
    obtain ⟨e,f⟩ := nest E s M H
    rw [e] at safe
    rw [f] at ind
    change (retained s M).length ≤ d*h*(retained s J).length +
      (residual E s k g h (d+1)).length at ind
    by_cases cmp : (retained s J).length ≤ (retained s K).length
    · refine ⟨K,ok,?_⟩
      have := Nat.mul_le_mul_left (d*h) cmp
      rw [Nat.succ_mul,Nat.add_mul]
      omega
    refine ⟨J,safe,?_⟩
    have := Nat.mul_le_mul_left h (Nat.le_of_not_ge cmp)
    rw [Nat.succ_mul,Nat.add_mul]
    omega

theorem Data.peelCharge (data : Data E s ps vs) (free : Free E All k)
    (hk : 2 ≤ k) (hn : 2 ≤ n) (hp : 0 < p) (np : p ≤ n*n)
    (vn : vs.length ≤ n) (rp : ps.length ≤ p) (size : s.length ≤ T)
    (cap : Preserver n p a b A) (enough : a*span T p 1 < b*g)
    (ph : 0 < h) (pd : 0 < d) :
    s.length ≤ 18*(d*h)*A + (residual E s k g h d).length := by
  have base := cap.baseline hn np
  have pos := Nat.mul_pos pd ph
  have top : 18*A ≤ 18*(d*h)*A := Nat.mul_le_mul_right A (Nat.le_mul_of_pos_right _ pos)
  by_cases high : 2*p < T
  · obtain ⟨width,_,space⟩ := scales hp (show 0 < 1 by decide) (show 0 < 1 by decide)
      (T := T) (by omega) (show 1 ≤ 1*1 by decide)
    obtain ⟨K,safe,bound⟩ := data.peel free g h d
    have t : (retained s K).length ≤ s.length := sub.length_le
    have keep := (data.filtered K).safeMass (free.restrictTo K) safe hk vn rp cap width
      enough (Nat.le_trans t (Nat.le_trans size space))
    have hi := Nat.mul_le_mul_left (d*h)
      (Nat.le_trans keep (by omega : 5*A+p ≤ 18*A))
    rw [Nat.mul_left_comm (d*h) 18,← Nat.mul_assoc] at hi
    omega
  omega

theorem peel50 (data : Data E s ps vs) (free : Free E All k)
    (hk : 2 ≤ k) (hn : 2 ≤ n) (hp : 0 < p) (np : p ≤ n*n)
    (vn : vs.length ≤ n) (rp : ps.length ≤ p) (size : s.length = T)
    (cap : Preserver n p (2*p*k) T A) (ph : 0 < h) (pd : 0 < d)
    (pt : 0 < T) (small : 2*(residual E s k k h d).length ≤ T) :
    T ≤ 36*(d*h)*A := by
  have low : 2*p*span T p 1 ≤ T-1 := by
    unfold span; rw [Nat.mul_one]; exact Nat.mul_div_le _ _
  have short := Nat.mul_lt_mul_of_pos_right
    (show 2*p*span T p 1 < T by omega) (show 0 < k by omega)
  rw [Nat.mul_right_comm] at short
  have z := data.peelCharge free hk hn hp np vn rp (Nat.le_of_eq size) cap short ph pd
  rw [show 36=2*18 by rfl,Nat.mul_assoc 2 18,Nat.mul_assoc 2 (18*(d*h))]
  omega

end Bridge.Clean
