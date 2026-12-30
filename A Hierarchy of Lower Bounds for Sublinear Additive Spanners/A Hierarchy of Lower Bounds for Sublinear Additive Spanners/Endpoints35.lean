import Init
set_option autoImplicit false
namespace Endpoints35

/-- The case split at v3 L1623–1626 uses max, unlike the display at L1538. -/
def Recurs (l : Nat) (I C : Nat → Nat) : Prop :=
  I 0 = 1 ∧ C 0 = 0 ∧ C 1 = 6 ∧
  (∀ i, I (i+1) = l^(i+1) + 3 * I i) ∧
  (∀ i, C (i+2) = max (l*C (i+1)) ((l-1)*C (i+1) + 4*I (i+1)))

/-- A witness, so the conditional formulas are nonvacuous. -/
def inc (l : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => l^(i+1) + 3*inc l i

def err (l : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 6
  | i+2 => max (l*err l (i+1)) ((l-1)*err l (i+1) + 4*inc l (i+1))

theorem witness (l : Nat) : Recurs l (inc l) (err l) := by
  exact ⟨rfl,rfl,rfl,fun i => by rw [inc],fun i => by rw [err]⟩

variable {I C : Nat → Nat}

theorem two (h : Recurs 2 I C) (j : Nat) :
    I j + 2^(j+1) = 3^(j+1) ∧
    C (j+1) + 4*2^(j+2) = 2*3^(j+2) + 4 := by
  obtain ⟨a,_,b,f,g⟩ := h
  induction j with
  | zero => rw [a,b]; decide
  | succ i ih =>
    have m : 1 ≤ 3^(i+1) := Nat.one_le_pow _ _ (by decide)
    have v := ih.2
    rw [Nat.pow_succ 2 (i+1),Nat.pow_succ 3 (i+1)] at v
    have u := f i
    have l : 2*C (i+1) ≤ (2-1)*C (i+1) + 4*I (i+1) := by omega
    constructor
    · rw [Nat.pow_succ 2 (i+1),Nat.pow_succ 3 (i+1)]
      omega
    · rw [g i,Nat.max_eq_right l,Nat.pow_succ 2 (i+2),Nat.pow_succ 3 (i+2),
        Nat.pow_succ 2 (i+1),Nat.pow_succ 3 (i+1)]
      omega

theorem sharpTwo (h : Recurs 2 I C) (j : Nat) :
    C j ≤ 2*3^(j+1) ∧ C 3 = 102 ∧ 3^4 < C 3 := by
  have v := (two h 2).2
  change C 3 + 64 = 166 at v
  refine ⟨?_,by omega,by omega⟩
  cases j with
  | zero => rw [h.2.1];decide
  | succ i =>
    have := (two h i).2
    have m : 1 ≤ 2^(i+2) := Nat.one_le_pow _ _ (by decide)
    change C (i+1) ≤ 2*3^(i+2)
    omega

theorem three (h : Recurs 3 I C) (j : Nat) :
    I j = (j+1)*3^j ∧
    C (j+1) + 12*3^(j+1) = 4*I (j+1) + 9*2^(j+1) := by
  obtain ⟨a,_,b,f,g⟩ := h
  induction j with
  | zero => rw [a,b,f,a];decide
  | succ i ih =>
    have m : 2^(i+1) ≤ 3^(i+1) := Nat.pow_le_pow_left (by decide) _
    have l : 3*C (i+1) ≤ (3-1)*C (i+1) + 4*I (i+1) := by omega
    constructor
    · rw [f i,ih.1,Nat.pow_succ 3 i,Nat.succ_mul (i+1),← Nat.mul_assoc (i+1) (3^i) 3]
      omega
    · rw [g i,Nat.max_eq_right l,f (i+1),Nat.pow_succ 2 (i+1),Nat.pow_succ 3 (i+1)]
      omega

theorem sharpThree (h : Recurs 3 I C) (j : Nat) : C j ≤ 4*j*3^j := by
  cases j with
  | zero => rw [h.2.1];decide
  | succ i =>
    have v := (three h i).2
    rw [(three h (i+1)).1,Nat.succ_mul (i+1)] at v
    have m : 2^(i+1) ≤ 3^(i+1) := Nat.pow_le_pow_left (by decide) _
    rw [Nat.mul_assoc]
    change C (i+1) ≤ 4*((i+1)*3^(i+1))
    have k : 2^i ≤ 3^i := Nat.pow_le_pow_left (by decide) _
    omega

theorem counterexample : ∃ I C, Recurs 2 I C ∧ 3^4 < C 3 :=
  ⟨_,_,witness 2,(sharpTwo (witness 2) 3).2.2⟩

end Endpoints35
