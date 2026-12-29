import PolynomialVFT.General

noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

/-- Little-endian base p encoding, evaluated by repeated quotient and remainder.
Only a vertex numbering, and no table of embeddings, is needed. -/
def digits (p : ℕ) : (d : ℕ) → ℕ → Fin d → ZMod p
  | 0, _, i => Fin.elim0 i
  | d+1, x, i => Fin.cases (x : ZMod p) (digits p d (x/p)) i

theorem digits_injective {p : ℕ} (hp : 0 < p) (d : ℕ) {x y : ℕ}
    (hx : x < p^d) (hy : y < p^d) (he : digits p d x = digits p d y) :
    x = y := by
  induction d generalizing x y with
  | zero => simp at hx hy; omega
  | succ d ih =>
    rw [pow_succ] at hx hy
    have hl := congrFun he 0
    have hm := congrArg ZMod.val hl
    simp [digits,ZMod.val_natCast] at hm
    have ht : digits p d (x/p) = digits p d (y/p) := by
      funext i
      simpa [digits] using congrFun he i.succ
    have hd := ih ((Nat.div_lt_iff_lt_mul hp).mpr hx) ((Nat.div_lt_iff_lt_mul hp).mpr hy) ht
    rw [← Nat.div_add_mod x p,hd,hm,Nat.div_add_mod]

def digitCode {n p d : ℕ} (hp : 0 < p) (hn : n ≤ p^d) : Fin n ↪ (Fin d → ZMod p) :=
  ⟨fun x => digits p d x.val,fun x y h =>
    Fin.ext (digits_injective hp d (x.isLt.trans_le hn) (y.isLt.trans_le hn) h)⟩

def residueCode {p d : ℕ} [NeZero p] {r : ℕ} (hr : 0 < r) (hn : p ≤ r^d) :
    ZMod p ↪ (Fin d → ZMod r) :=
  ⟨fun x => digits r d x.val,fun x y h =>
    ZMod.val_injective p (digits_injective hr d (x.val_lt.trans_le hn) (y.val_lt.trans_le hn) h)⟩

/-- The numbering is an input representation, shared by all hash functions. -/
def blocks [Fintype V] (rank : V ≃ Fin (Fintype.card V)) (q : ℕ) [NeZero q] :
    V ↪ Groups V q × ZMod q where
  toFun x := (⟨(rank x).val/q, Nat.lt_succ_of_le (Nat.div_le_div_right (rank x).isLt.le)⟩,
    ((rank x).val : ZMod q))
  inj' := by
    intro x y h
    have hh := congrArg (fun z => z.1.val) h
    have hm := congrArg (fun z => z.2.val) h
    simp only [ZMod.val_natCast] at hm
    apply rank.injective
    apply Fin.ext
    dsimp only at hh
    rw [← Nat.div_add_mod (rank x).val q,hh,hm,Nat.div_add_mod]

def stages (L : ℕ) := Nat.log 2 L + 2

theorem cube_log (a : ℕ) : (a+2)^3 ≤ 32*2^a := by
  induction a with
  | zero => decide
  | succ a ih =>
    by_cases ha : a < 2
    · interval_cases a <;> decide
    have hratio : (a+1+2)^3 ≤ 2*(a+2)^3 := by
      obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show 2 ≤ a by omega)
      rw [hb]
      nlinarith only [Nat.zero_le b,Nat.zero_le (b^2),Nat.zero_le (b^3)]
    rw [pow_succ]
    exact hratio.trans (by omega)

theorem stages_cube {L : ℕ} (hl : 1 ≤ L) : (stages L)^3 ≤ 32*L :=
  (cube_log _).trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega)))

theorem stage_room {L p r A : ℕ} (hr : 2 ≤ r) (hp : p ≤ A*L) (ha : A ≤ r) :
    p ≤ r^(stages L) := by
  unfold stages
  rw [pow_succ,mul_comm]
  exact hp.trans (Nat.mul_le_mul ha ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le.trans
    (Nat.pow_le_pow_left hr _)))
end PolynomialVFT
