import Drop.Counts
namespace PolynomialVFT.Mirror
open Generate.Field FieldDomain Module
variable {p s r d n x y : ℕ}

def pad (p s x : ℕ) := x%s+1 + p*(x/s)
def spanSize (p r s : ℕ) := p^r*s

theorem pad_mod (hp : 2*s < p) (hs : 0 < s) (x : ℕ) :
    pad p s x % p = x%s+1 := by
  unfold pad
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by have := Nat.mod_lt x hs; omega)]

theorem pad_div (hp : 2*s < p) (hs : 0 < s) (x r : ℕ) :
    pad p s x / p^(r+1) = x / spanSize p r s := by
  rw [pow_succ',← Nat.div_div_eq_div_mul,pad,Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt (show x%s+1 < p by have := Nat.mod_lt x hs; omega),zero_add,Nat.div_div_eq_div_mul,
    mul_comm s,spanSize]

theorem pad_inj (hp : 2*s < p) (hs : 0 < s) : Function.Injective (pad p s) := by
  intro x y he
  have hm := congrArg (· % p) he
  rw [pad_mod hp hs,pad_mod hp hs] at hm
  have hv : x%s = y%s := by omega
  unfold pad at he
  rw [hv] at he
  have hh := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (Nat.add_left_cancel he)
  rw [← Nat.div_add_mod x s,hh,hv,Nat.div_add_mod]

theorem pad_lt (hp : 2*s < p) (hs : 0 < s)
    (hx : x < (p^(r+1))^d*spanSize p r s) : pad p s x < (p^(r+1))^(d+1) := by
  have hp' : 0 < p := by omega
  rw [pow_succ (p^(r+1)),← Nat.div_lt_iff_lt_mul (by positivity),pad_div hp hs]
  exact (Nat.div_lt_iff_lt_mul (by unfold spanSize; positivity)).mpr hx

noncomputable section
variable [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
variable (b : Basis (Fin (r+1)) (ZMod p) K)

def block (s d x : ℕ) := code (labels b) d (pad p s x)
def raw (s d : ℕ) (a : K) (x : ℕ) := fieldHash a (block b s d x)

theorem head_val (hp : 2*s < p) (hs : 0 < s) (d x : ℕ) :
    (b.equivFun (block b s d x).2 0).val = x%s+1 := by
  unfold block code
  dsimp only
  rw [Drop.coord]
  simp only [digits,Fin.cases_zero,ZMod.val_natCast]
  rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero r)),pad_mod hp hs]

theorem opposite (hp : 2*s < p) (hs : 0 < s) (d x y : ℕ) :
    block b s d x ≠ -block b s d y := by
  intro he
  have ht : b.equivFun (block b s d x).2 0 = -b.equivFun (block b s d y).2 0 := by
    rw [he]
    simp
  have : NeZero (b.equivFun (block b s d y).2 0) := ⟨by
    intro h
    have h' := head_val b hp hs d y
    rw [h,ZMod.val_zero] at h'
    omega⟩
  have hv := congrArg ZMod.val ht
  rw [ZMod.val_neg_of_ne_zero,head_val b hp hs,head_val b hp hs] at hv
  have := Nat.mod_lt x hs
  have := Nat.mod_lt y hs
  omega

end
end PolynomialVFT.Mirror
