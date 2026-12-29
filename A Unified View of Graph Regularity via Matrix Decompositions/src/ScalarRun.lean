import RationalWords
namespace GraphRegularity.Machine
open Cost
def wide (w : ℕ) := w+w+1
def scalarTime (w : ℕ) := 15*w+8+normalTime (wide w)

def compute (w : ℕ) (op : Op) (x y : Cell) : Timed Cell :=
  let u := raw w op x y
  let v := normalize (wide w) u.1
  (v.1,u.2+v.2)

variable {x y : ℚ} {w : ℕ}

theorem fits_bits (h : Bits w (x:ℝ)) : Fits (w+1) (rep x) := by
  obtain ⟨r,e,a,b⟩ := binary_length h
  obtain rfl := Rat.cast_injective e
  exact ⟨a,b⟩

theorem formulaBound (op : Op) (hx : Fits w (rep x)) (hy : Fits w (rep y)) :
    Fits (wide w) (formula op x y) := by
  have a := Nat.mul_lt_mul_of_lt_of_lt hx.1 hy.2
  have b := Nat.mul_lt_mul_of_lt_of_lt hy.1 hx.2
  have c := Nat.mul_lt_mul_of_lt_of_lt hx.2 hy.2
  have d := Nat.mul_lt_mul_of_lt_of_lt hx.1 hy.1
  simp only [rep] at a b c d
  unfold Fits wide
  rw [pow_succ,pow_add]
  have h := Int.natAbs_add_le (x.num*(y.den:ℤ)) (y.num*(x.den:ℤ))
  have g := Int.natAbs_sub_le (x.num*(y.den:ℤ)) (y.num*(x.den:ℤ))
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at h g
  cases op <;> simp only [formula,negIf,Int.natAbs_mul] <;> omega

theorem compute_spec (op : Op) (hx : Fits w (rep x)) (hy : Fits w (rep y)) :
    (compute w op (rep x) (rep y)).1 = rep (eval op x y) ∧
    (compute w op (rep x) (rep y)).2 ≤ scalarTime w := by
  obtain ⟨e,t⟩ := raw_spec op hx hy
  obtain ⟨f,u⟩ := normalized (formulaBound op hx hy)
  unfold compute
  dsimp only
  rw [e,f,value]
  exact ⟨rfl,Nat.add_le_add t u⟩

def lessEq (w : ℕ) (x y : Cell) : Timed Bool :=
  let a := byNat w x.1 y.2
  let b := byNat w y.1 x.2
  (decide (a.1 ≤ b.1),a.2+b.2+1)

theorem compare_spec (hx : Fits w (rep x)) (hy : Fits w (rep y)) :
    (lessEq w (rep x) (rep y)).1 = decide (x ≤ y) ∧ (lessEq w (rep x) (rep y)).2 ≤ 10*w+7 := by
  obtain ⟨a,t⟩ := byNat_spec hx.1 y.den
  obtain ⟨b,u⟩ := byNat_spec hy.1 x.den
  simp only [rep] at a b t u
  simp only [lessEq,rep,a,b]
  refine ⟨?_,by omega⟩
  have h : x.num * (y.den:ℤ) ≤ y.num * (x.den:ℤ) ↔ x ≤ y := by
    have hx' : (0:ℚ) < x.den := by exact_mod_cast x.den_pos
    have hy' : (0:ℚ) < y.den := by exact_mod_cast y.den_pos
    have h := div_le_div_iff₀ (a := (x.num:ℚ)) (c := (y.num:ℚ)) hx' hy'
    rw [Rat.num_div_den,Rat.num_div_den] at h
    exact_mod_cast h.symm
  simp only [h]

def rounds (w : ℕ) (x : Cell) : Timed (ℕ × ℕ) :=
  if x.1 < 0 then ((0,0),1) else
  let z := split w x.1.natAbs x.2
  ((z.1.1,if z.1.2 = 0 then z.1.1 else z.1.1+1),z.2+4)

theorem round_spec (hx : Fits w (rep x)) :
    (rounds w (rep x)).1 = (⌊x⌋₊,⌈x⌉₊) ∧ (rounds w (rep x)).2 ≤ 8*w+4 := by
  unfold rounds rep
  dsimp only
  split
  · rename_i h
    have n := Rat.num_nonpos.mp h.le
    rw [Nat.floor_of_nonpos n,Nat.ceil_eq_zero.mpr n]
    exact ⟨rfl,by omega⟩
  rename_i h
  have n := Rat.num_nonneg.mp (le_of_not_gt h)
  obtain ⟨e,t⟩ := split_spec hx.1 x.den_pos
  simp only [rep] at e t
  rw [e]; dsimp only
  let q := x.num.natAbs/x.den
  let r := x.num.natAbs%x.den
  have u := Nat.mod_add_div x.num.natAbs x.den
  have v := Nat.mod_lt x.num.natAbs x.den_pos
  have d : 0 < (x.den:ℚ) := by exact_mod_cast x.den_pos
  have eq : x = (x.num.natAbs:ℚ)/x.den := by
    have hh : ((x.num.natAbs:ℕ):ℤ) = x.num := by omega
    rw [← Int.cast_natCast,hh,Rat.num_div_den]
  have lo : (q:ℚ) ≤ x := by
    rw [eq,le_div_iff₀ d]
    have l : q*x.den ≤ x.num.natAbs := by rw [mul_comm]; unfold q; omega
    exact_mod_cast l
  have hi : x < (q:ℚ)+1 := by
    rw [eq,div_lt_iff₀ d]
    have l : x.num.natAbs < (q+1)*x.den := by rw [mul_comm,mul_add,mul_one]; unfold q; omega
    exact_mod_cast l
  rw [(Nat.floor_eq_iff n).mpr ⟨lo,hi⟩]
  refine ⟨Prod.ext rfl ?_,by omega⟩
  change (if r = 0 then q else q+1) = ⌈x⌉₊
  split
  · rename_i hr
    have a : x = q := by
      rw [eq,div_eq_iff d.ne']
      have e : x.num.natAbs = q*x.den := by rw [mul_comm]; unfold q; unfold r at hr; omega
      exact_mod_cast e
    rw [a,Nat.ceil_natCast]
  · rename_i hr
    symm
    apply (Nat.ceil_eq_iff (by exact Nat.succ_ne_zero _)).mpr
    rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    refine ⟨?_,hi.le⟩
    rw [eq,lt_div_iff₀ d]
    have l : q*x.den < x.num.natAbs := by rw [mul_comm]; unfold q; unfold r at hr; omega
    exact_mod_cast l

end GraphRegularity.Machine
