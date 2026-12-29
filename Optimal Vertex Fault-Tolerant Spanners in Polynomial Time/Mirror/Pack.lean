import Drop.Distinct

namespace PolynomialVFT.Mirror
variable {p r q : ℕ} [Fact p.Prime]

def center (z : ZMod p) := (z + ↑(p/2 : ℕ)).val

theorem center_neg (hp : 3 ≤ p) (z : ZMod p) :
    center z + center (-z) + 1 = p := by
  obtain ⟨k,hk⟩ := Nat.Prime.odd_of_ne_two (Fact.out : p.Prime) (by omega)
  let a := z + ↑(p/2 : ℕ)
  let c : ZMod p := -z + ↑(p/2 : ℕ)
  have h : a + c = ↑(p-1 : ℕ) := by
    rw [show p-1=p/2+p/2 by omega,Nat.cast_add]
    unfold a c
    ring
  have e := congrArg ZMod.val h
  rw [ZMod.val_add,ZMod.val_natCast_of_lt (by omega : p-1 < p)] at e
  change a.val + c.val + 1 = p
  have ha := a.val_lt
  have hc := c.val_lt
  by_cases ht : a.val+c.val < p
  · rw [Nat.mod_eq_of_lt ht] at e
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at e
    omega

def pack : (r : ℕ) → (Fin r → ZMod p) → ℕ
  | 0, _ => 0
  | r+1, z => center (z 0) + p*pack r (fun i => z i.succ)

theorem complement (hp : 3 ≤ p) (z : Fin r → ZMod p) :
    pack r z + pack r (-z) + 1 = p^r := by
  induction r with
  | zero => simp [pack]
  | succ r ih =>
    rw [pack,pack,pow_succ']
    have h := ih (fun i => z i.succ)
    simp only [Pi.neg_apply] at h ⊢
    change pack r (fun i => z i.succ) + pack r (fun i => -z i.succ) + 1 = p^r at h
    nlinarith only [congrArg (p * ·) h,center_neg hp (z 0)]

theorem pack_inj (r : ℕ) : Function.Injective (pack (p:=p) r) := by
  induction r with
  | zero => intro x y _; exact funext fun i => Fin.elim0 i
  | succ r ih =>
    intro x y he
    rw [pack,pack] at he
    have hm := congrArg (· % p) he
    simp only [Nat.add_mul_mod_self_left,center,Nat.mod_eq_of_lt (ZMod.val_lt _)] at hm
    have h0 := add_right_cancel (ZMod.val_injective p hm)
    rw [h0] at he
    have ht := ih (Nat.eq_of_mul_eq_mul_left (NeZero.pos p) (Nat.add_left_cancel he))
    funext i
    cases i using Fin.cases with
    | zero => exact h0
    | succ j => exact congrFun ht j

def reduce (q : ℕ) (z : Fin r → ZMod p) : ZMod q := ↑(min (pack r z) (pack r (-z)))

theorem alternatives (hp : 3 ≤ p) (hq : p^r < 2*q) {u v : Fin r → ZMod p}
    (h : reduce q u = reduce q v) : u = v ∨ u = -v := by
  have hl (z : Fin r → ZMod p) : min (pack r z) (pack r (-z)) < q := by
    have := complement hp z
    omega
  have he := congrArg ZMod.val h
  unfold reduce at he
  rw [ZMod.val_natCast_of_lt (hl u),ZMod.val_natCast_of_lt (hl v)] at he
  rcases (show pack r u = pack r v ∨ pack r u = pack r (-v) by
    have := complement hp u
    have := complement hp v
    omega) with he|he
  · exact Or.inl (pack_inj r he)
  · exact Or.inr (pack_inj r he)

end PolynomialVFT.Mirror
