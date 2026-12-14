import OnlineReachabilityPreservers.ShoreContest

/-! Compare a triangle and a two-step return between the same pair of
blocks. Both distance intervals must contain the actual separation. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset Detour OrderedExpansion NarrowBudget HalfCrossing AllCrossings LastArc Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Family n p} {i j a : Fin p} {x y z w v : Fin n}

abbrev Plan (n p : ℕ) := Fin p → Fin n → Fin (n+1)
abbrev Keys (n p : ℕ) := Fin p → Fin n → Finset (Fin (n+1))

/-- A pair of retained positions only needs to cover the scales between
the inner and outer reaches. Either endpoint can pay for a scale. -/
def Cover (src rows : Family n p) (W : ℕ) (L R : Plan n p) (S : Keys n p) :=
  ∀ ⦃i x y⦄, Before rows i x y → block src W i x = block src W i y →
    ∀ k, (L i x ≤ k ∧ k ≤ L i y) ∨ (R i y ≤ k ∧ k ≤ R i x) →
      k ∈ S i x ∨ k ∈ S i y

structure Active (src rows : Family n p) (W : ℕ) (L R : Plan n p) (S : Keys n p) : Prop where
  fit : ∀ i, ∀ x ∈ rows i, Fits src W i x (L i x) (R i x)
  back : ∀ i, ∀ x ∈ rows i, Backups src rows W i x (L i x) (R i x)
  cover : Cover src rows W L R S
  agree : ∃ f : Fin (n+1) → Fin 3, ∀ i, ∀ x ∈ rows i, ∀ k ∈ S i x,
    f k = tint (block src W i x) (2^k.val)

variable {L R : Plan n p} {S : Keys n p}
theorem Active.remote (act : Active src rows W L R S)
    (base : Support src rows 6) (one : Unique src)
    (e : Triangle rows i j a x y z) :
    block src W i x < block src W i y := by
  have low := (distances base one e (act.back _ _ e.first.1) (act.back _ _ e.first.2.1)).1
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.two_pow_pos _)) low

theorem Active.conflict (act : Active src rows W L R S)
    (base : Support src rows 6) (one : Unique src)
    (e : Triangle rows i j a x y z) (vw : v ∈ src i) (ww : w ∈ src i)
    {b c : Fin p} {u : Fin n} (ret : Jump src i v w b c u)
    (yv : Before rows i y v) (wx : Before rows i w x)
    (first : block src W i w = block src W i x)
    (last : block src W i v = block src W i y) : False := by
  let A := block src W i x
  let B := block src W i y
  obtain ⟨lo,hi⟩ := distances base one e (act.back _ _ e.first.1) (act.back _ _ e.first.2.1)
  change A+2^(L i y).val ≤ B at lo
  change A+2^(R i x).val ≤ B at hi
  have top : B < A+2^((L i v).val+1) := by
    by_contra! bad
    apply (act.fit i v yv.2.1).leftCap w
    refine ⟨vw,ww,?_,b,c,u,ret⟩
    rw [first,last]
    exact bad
  have cap : B < A+2^((R i w).val+1) := by
    by_contra! bad
    apply (act.fit i w wx.1).rightCap v
    refine ⟨vw,ww,?_,b,c,u,ret⟩
    rw [first,last]
    exact bad
  have pos : 0 < B - A := Nat.sub_pos_of_lt (act.remote base one e)
  have front : 2^(Nat.log 2 (B-A)) ≤ B-A := Nat.pow_log_le_self _ pos.ne'
  have back := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (B-A)
  have down (k : Fin (n+1)) (h : A + 2^k.val ≤ B) : k.val ≤ Nat.log 2 (B-A) :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) pos.ne').mpr (by omega)
  have up (k : Fin (n+1)) (h : B < A + 2^(k.val+1)) : Nat.log 2 (B-A) ≤ k.val := by
    by_contra! bad
    have t := Nat.pow_le_pow_right (by decide : 0 < 2) bad
    omega
  let k : Fin (n+1) := ⟨Nat.log 2 (B-A),lt_of_le_of_lt (up _ top) (L i v).isLt⟩
  obtain ⟨f,matchAll⟩ := act.agree
  have ta : f k = tint A (2^k.val) := by
    rcases act.cover wx first k (.inr ⟨down _ hi,up _ cap⟩) with h|h
    · rw [matchAll i w wx.1 k h,first]
    exact matchAll i x wx.2.1 k h
  have tb : f k = tint B (2^k.val) := by
    rcases act.cover yv last.symm k (.inl ⟨down _ lo,up _ top⟩) with h|h
    · exact matchAll i y yv.1 k h
    rw [matchAll i v yv.2.1 k h,last]
  change B-A < 2^(k.val+1) at back
  change 2^k.val ≤ B-A at front
  rw [pow_succ,mul_comm _ 2] at back
  exact different (u:=A) (v:=B) (Nat.two_pow_pos k.val) (by omega) (by omega) (ta.symm.trans tb)

end OnlineReachabilityPreservers.Shore
