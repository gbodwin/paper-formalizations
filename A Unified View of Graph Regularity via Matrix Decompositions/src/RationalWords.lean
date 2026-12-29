import LongArithmetic
namespace GraphRegularity.Machine

/-- Signed numerator, natural denominator. Canonical values have positive denominator. -/
abbrev Cell := ℤ × ℕ
def rep (x : ℚ) : Cell := (x.num,x.den)

def signed (p : ℤ) (x : ℕ) : ℤ := if p < 0 then -(x:ℤ) else x

theorem exact_sign (p : ℤ) (g : ℕ) (hg : g ∣ p.natAbs) :
    signed p (p.natAbs/g) = p / (g:ℤ) := by
  have e : (g:ℤ) ∣ (p.natAbs:ℤ) := Int.natCast_dvd_natCast.mpr hg
  unfold signed
  rw [Int.natCast_ediv]
  split
  · rw [← Int.neg_ediv_of_dvd e]
    congr 1; omega
  · congr 1; omega

def normalize (w : ℕ) (x : Cell) : Timed Cell :=
  if x.2 = 0 then ((0,1),1) else
  let g := common w w x.1.natAbs x.2
  let a := split w x.1.natAbs g.1
  let b := split w x.2 g.1
  ((signed x.1 a.1.1,b.1.1),g.2+a.2+b.2+5)

def normalTime (w : ℕ) := w*(16*w+2)+16*w+5
def Fits (w : ℕ) (x : Cell) := x.1.natAbs < 2^w ∧ x.2 < 2^w

theorem normalized {w : ℕ} {x : Cell} (h : Fits w x) :
    (normalize w x).1 = rep (mkRat x.1 x.2) ∧ (normalize w x).2 ≤ normalTime w := by
  obtain ⟨p,d⟩ := x
  change p.natAbs < 2^w ∧ d < 2^w at h
  unfold normalize normalTime
  dsimp only
  split
  · subst d; rw [Rat.mkRat_zero]; exact ⟨rfl,by omega⟩
  rename_i hn
  obtain ⟨eg,tg⟩ := common_spec le_rfl h.1 h.2
  have hp := Nat.gcd_pos_of_pos_right p.natAbs (Nat.pos_of_ne_zero hn)
  obtain ⟨ea,ta⟩ := split_spec h.1 hp
  obtain ⟨eb,tb⟩ := split_spec h.2 hp
  rw [eg,ea,eb]
  simp only [rep,Rat.num_mkRat,Rat.den_mkRat,ite_eq_right hn,Nat.gcd_comm d p.natAbs,
    exact_sign p _ (Nat.gcd_dvd_left _ _)]
  exact ⟨trivial,by omega⟩

/-- Multiply a signed magnitude by a natural via the digit loop. -/
def byNat (w : ℕ) (x : ℤ) (y : ℕ) : Timed ℤ :=
  let u := times w x.natAbs y
  (signed x u.1,u.2+3)

theorem byNat_spec {w : ℕ} {x : ℤ} (h : x.natAbs < 2^w) (y : ℕ) :
    (byNat w x y).1 = x*(y:ℤ) ∧ (byNat w x y).2 ≤ 5*w+3 := by
  obtain ⟨e,t⟩ := times_spec h y
  unfold byNat
  dsimp only
  rw [e]
  refine ⟨?_,by omega⟩
  unfold signed
  rw [Int.natCast_mul]
  split
  · rw [← neg_mul,show -(x.natAbs:ℤ) = x by omega]
  · rw [show (x.natAbs:ℤ) = x by omega]

def negIf (b p : ℤ) := if b < 0 then -p else p
theorem negIf_mul (b p : ℤ) : negIf b (p*(b.natAbs:ℤ)) = p*b := by
  unfold negIf; split
  · rw [← mul_neg,show -(b.natAbs:ℤ) = b by omega]
  · rw [show (b.natAbs:ℤ) = b by omega]

inductive Op | plus | minus | mul | div
  deriving Repr, DecidableEq

def eval : Op → ℚ → ℚ → ℚ
  | .plus, x,y => x+y
  | .minus,x,y => x-y
  | .mul,x,y => x*y
  | .div,x,y => x/y

def raw (w : ℕ) (op : Op) (x y : Cell) : Timed Cell :=
  match op with
  | .plus | .minus =>
    let a := byNat w x.1 y.2
    let b := byNat w y.1 x.2
    let c := times w x.2 y.2
    ((if op = .plus then a.1+b.1 else a.1-b.1,c.1),a.2+b.2+c.2+2)
  | .mul =>
    let a := byNat w x.1 y.1.natAbs
    let c := times w x.2 y.2
    ((negIf y.1 a.1,c.1),a.2+c.2+3)
  | .div =>
    let a := byNat w x.1 y.2
    let c := times w y.1.natAbs x.2
    ((negIf y.1 a.1,c.1),a.2+c.2+3)

def formula : Op → ℚ → ℚ → Cell
  | .plus,x,y => (x.num*y.den+y.num*x.den,x.den*y.den)
  | .minus,x,y => (x.num*y.den-y.num*x.den,x.den*y.den)
  | .mul,x,y => (x.num*y.num,x.den*y.den)
  | .div,x,y => (negIf y.num (x.num*y.den),y.num.natAbs*x.den)

variable {x y : ℚ} {w : ℕ}
theorem raw_spec (op : Op) (hx : Fits w (rep x)) (hy : Fits w (rep y)) :
    (raw w op (rep x) (rep y)).1 = formula op x y ∧
    (raw w op (rep x) (rep y)).2 ≤ 15*w+8 := by
  obtain ⟨hx,hd⟩ := hx
  obtain ⟨hy,he⟩ := hy
  simp only [rep] at hx hd hy he
  obtain ⟨a,ta⟩ := byNat_spec hx y.den
  obtain ⟨b,tb⟩ := byNat_spec hy x.den
  obtain ⟨c,tc⟩ := times_spec hd y.den
  obtain ⟨d,td⟩ := byNat_spec hx y.num.natAbs
  obtain ⟨e,te⟩ := times_spec hy x.den
  cases op <;> simp only [↓reduceIte,show Op.minus ≠ Op.plus by decide,raw,rep,formula,a,b,c,d,e,negIf_mul,true_and] <;> omega

theorem value (op : Op) (x y : ℚ) :
    mkRat (formula op x y).1 (formula op x y).2 = eval op x y := by
  cases op with
  | plus => simp only [eval,formula,Rat.add_def,Rat.normalize_eq_mkRat]
  | minus =>
    rw [eval,sub_eq_add_neg,Rat.add_def,Rat.normalize_eq_mkRat]
    simp [formula,sub_eq_add_neg]
  | mul => simp only [eval,formula,Rat.mul_def,Rat.normalize_eq_mkRat]
  | div =>
    have h := Rat.divInt_div_divInt x.num x.den y.num y.den
    rw [Rat.num_divInt_den,Rat.num_divInt_den] at h
    rw [eval,h,← Rat.divInt_ofNat]
    simp only [formula,negIf,Int.natCast_mul]
    split
    · rw [show (y.num.natAbs:ℤ) = -y.num by omega,neg_mul,mul_comm _ (x.den:ℤ),
        Rat.neg_divInt_neg]
    · rw [show (y.num.natAbs:ℤ) = y.num by omega,mul_comm y.num (x.den:ℤ)]

end GraphRegularity.Machine
