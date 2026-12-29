import PolynomialVFT.Specialize

namespace PolynomialVFT.Range52

/-- All arithmetic uses natural quotient, remainder, multiplication, addition,
subtraction and comparison. No operation in the target alphabet is required. -/
def run (p a d x : ℕ) : ℕ × ℕ :=
  let s := p/2
  let z := horner p a d (x/s)
  let r := (a*z.1 + (x%s+1))%p
  (min r (p-r),z.2+9)

noncomputable section
open Finset Polynomial
attribute [local instance] Classical.propDecidable
variable {p q s d n : ℕ} [Fact p.Prime]

def fold (q : ℕ) (a : ZMod p) : ZMod q := ↑(min a.val (p-a.val))

theorem ambiguity (hp : p < 2*q) {a b : ZMod p} (h : fold q a = fold q b) :
    a = b ∨ a = -b := by
  have e := congrArg ZMod.val h
  unfold fold at e
  rw [ZMod.val_natCast_of_lt (show min a.val (p-a.val) < q by omega),
    ZMod.val_natCast_of_lt (show min b.val (p-b.val) < q by omega)] at e
  by_cases he : a.val = b.val
  · exact Or.inl (ZMod.val_injective _ he)
  have ha := a.val_lt
  have hb := b.val_lt
  have : NeZero b := ⟨by
    intro hb0
    have hb1 : b.val = 0 := by simp [hb0]
    omega⟩
  right
  apply ZMod.val_injective
  rw [ZMod.val_neg_of_ne_zero]
  omega

def low (p s x : ℕ) : ZMod p := ↑(x%s+1)

omit [Fact p.Prime] in
theorem low_val (hp : 2*s < p) (hs : 0 < s) (x : ℕ) :
    (low p s x).val = x%s+1 :=
  ZMod.val_natCast_of_lt (by have := Nat.mod_lt x hs; omega)

theorem asymmetric (hp : 2*s < p) (hs : 0 < s) (x y : ℕ) :
    low p s x ≠ -low p s y := by
  have hx := Nat.mod_lt x hs
  have hy := Nat.mod_lt y hs
  have : NeZero (low p s y) := ⟨by
    intro h
    have hh := low_val hp hs y
    rw [h,ZMod.val_zero] at hh
    omega⟩
  intro he
  have hh := congrArg ZMod.val he
  rw [ZMod.val_neg_of_ne_zero,low_val hp hs,low_val hp hs] at hh
  omega

def parts (p s d x : ℕ) := (digits p d (x/s),low p s x)
def hashes (q s d : ℕ) (a : ZMod p) (x : Fin n) :=
  fold q (fieldHash a (parts p s d x.val))

omit [Fact p.Prime] in
theorem same (hp : 2*s < p) (hs : 0 < s) {x y : ℕ} (he : x/s = y/s)
    (hl : low p s x = low p s y) : x = y := by
  have hh := congrArg ZMod.val hl
  rw [low_val hp hs,low_val hp hs] at hh
  rw [← Nat.div_add_mod x s,he,show x%s = y%s by omega,Nat.div_add_mod]

theorem reverse (x : (Fin d → ZMod p) × ZMod p) (a : ZMod p) :
    fieldHash a (-x) = -fieldHash a x := by
  simp [fieldHash,message,Finset.sum_neg_distrib,add_comm]

theorem collision (hp : 2*s < p) (hs : 0 < s) (hq : p < 2*q)
    (hn : n ≤ p^d*s) (x y : Fin n) (hxy : x ≠ y) :
    count (fun a : ZMod p => hashes q s d a x = hashes q s d a y) ≤ 2*d := by
  let X := parts p s d x.val
  let Y := parts p s d y.val
  have hn1 : X ≠ Y := by
    intro he
    have h (z : Fin n) := (Nat.div_lt_iff_lt_mul hs).mpr (z.isLt.trans_le hn)
    exact hxy (Fin.ext (same hp hs
      (digits_injective (NeZero.pos p) d (h x) (h y) (congrArg Prod.fst he)) (congrArg Prod.snd he)))
  have hn2 : X ≠ -Y := fun he => asymmetric hp hs _ _ (congrArg Prod.snd he)
  rw [two_mul]
  refine le_trans (count_mono ?_) ((count_or _ _).trans
    (Nat.add_le_add ((theorem52 _ d).1 X Y hn1) ((theorem52 _ d).1 X (-Y) hn2)))
  intro a ha
  rw [reverse]
  exact ambiguity hq ha

theorem fiber (hp : 2*s < p) (hs : 0 < s) (hq : p < 2*q)
    (d : ℕ) (a : ZMod p) (y : ZMod q) :
    count (fun x : Fin n => hashes q s d a x = y) ≤ 2*(n/s+1) := by
  let v (x : Fin n) := fieldHash a (parts p s d x.val)
  let bit (x : Fin n) := decide ((v x).val ≤ p-(v x).val)
  rw [count_def,← Fintype.card_fin (n/s+1),← Fintype.card_bool,← Fintype.card_prod,← card_univ]
  apply card_le_card_of_injOn (fun x : Fin n => (bit x,
    (⟨x.val/s,Nat.lt_succ_of_le (Nat.div_le_div_right x.isLt.le)⟩ : Fin (n/s+1))))
  · exact fun _ _ => mem_univ _
  intro x hx z hz he
  obtain ⟨hb,he'⟩ := Prod.mk.inj he
  have ht : x.val/s = z.val/s := congrArg Fin.val he'
  have hm : fold q (v x) = fold q (v z) := ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm)
  have hv : v x = v z := by
    rcases ambiguity hq hm with e|e
    · exact e
    by_cases hh : v z = 0
    · rw [e,hh,neg_zero]
    have : NeZero (v z) := ⟨hh⟩
    unfold bit at hb
    rw [e,ZMod.val_neg_of_ne_zero] at hb
    have := (v z).val_lt
    apply ZMod.val_injective
    rw [e,ZMod.val_neg_of_ne_zero]
    simp only [decide_eq_decide] at hb
    omega
  apply Fin.ext
  apply same hp hs ht
  simp only [v,fieldHash,parts,ht] at hv
  exact add_left_cancel hv

end
end PolynomialVFT.Range52
