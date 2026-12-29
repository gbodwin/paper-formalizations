import WMatrix
namespace GraphRegularity.Machine.WL
open Cost Expr
variable {n b : ℕ} {A F : MatrixQ n} {z : DistQ n} {τ v : ℚ}

def gateTicks (b : ℕ) := price b 1 + (10*w b 1 + 7) + 2
def gate (hb : 4 ≤ b) (ht : Bits b (τ:ℝ)) (hv : Bits b (v:ℝ)) :
    Bill (decide (|v| ≤ 2*τ)) (gateTicks b) := by
  let e := binary .mul (.lit 2) (.lit τ)
  have h2 : Bits b ((2:ℚ):ℝ) := by simpa using natBit (show 2 ≤ b by omega)
  have he : Valid b 1 e := ⟨⟨h2,ht⟩,le_rfl⟩
  let t := runE e he
  have ht' : Bits (Expr.width 1 b) (t.out:ℝ) := by rw [t.exactOut]; exact valBits he.1
  have hv' : Bits (Expr.width 1 b) (mag v:ℝ) := by
    rw [mag_eq,Rat.cast_abs]; exact hv.abs.mono (by unfold Expr.width; omega)
  let a := lessEq (w b 1) (rep (mag v)) (rep t.out)
  have spec := compare_spec (fits_bits hv') (fits_bits ht')
  exact ⟨a.1,t.ticks+a.2+2,by rw [show a.1 = _ from spec.1,mag_eq,t.exactOut]; rfl,
    Nat.add_le_add_right (Nat.add_le_add t.within spec.2) _⟩

def factorTicks (b : ℕ) := gateTicks b + 2 + price b 1
def factorWord (hb : 4 ≤ b) (ht : Bits b (τ:ℝ)) (hv : Bits b (v:ℝ)) :
    Bill (factorQ τ v) (factorTicks b) := by
  let c := gate hb ht hv
  exact if h : c.out then by
    have ok : |v| ≤ 2*τ := of_decide_eq_true (c.exactOut.symm.trans h)
    exact ⟨0,c.ticks,by rw [factorQ,ite_eq_left ok],
      c.within.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))⟩
  else by
    let s := if v.num < 0 then -τ else τ
    have h4 : Bits b ((4:ℚ):ℝ) := by simpa using natBit hb
    have hs : Bits b (s:ℝ) := by unfold s; split; rw [Rat.cast_neg]; exact ht.neg; exact ht
    let a := runE (binary .div (.lit s) (.lit 4)) (b := b) (k := 1) ⟨⟨hs,h4⟩,le_rfl⟩
    have bad : ¬|v| ≤ 2*τ := fun y => h (c.exactOut.trans (decide_eq_true y))
    refine ⟨a.out,c.ticks+2+a.ticks,?_,Nat.add_le_add (Nat.add_le_add_right c.within _) a.within⟩
    rw [a.exactOut,factorQ,ite_eq_right bad]
    change s/4 = _
    simp only [s,Rat.num_nonneg,← not_le,ite_not]

def tailWidth (n b : ℕ) := readWidth n (Expr.width 7 b) + b
def tailTicks (n b U : ℕ) := n*(n*price b 7) + U + price (Expr.width 7 b) (sumOps n)

def ask (q : OracleQ n) (U : ℕ) (hn : n ≤ b) (ha : Sized b A) (hz : Sized b z) (hf : Sized b F) :
    Bill (q (resid A z F),read (resid A z F) (q (resid A z F))) (tailTicks n b U) := by
  let R := subWord hn ha hz hf
  let C := q R.out
  have hR : Sized (Expr.width 7 b) R.out := by rw [R.exactOut]; exact sub_bits hn ha hz hf
  let v := readWord hR C
  exact ⟨(C,v.out),R.ticks+U+v.ticks,by rw [v.exactOut]; unfold C; rw [R.exactOut],
    Nat.add_le_add (Nat.add_le_add_right R.within _) v.within⟩

theorem reply_width (q : OracleQ n) (U : ℕ) (hn : n ≤ b) (ha : Sized b A) (hz : Sized b z)
    (hf : Sized b F) : Bits (tailWidth n b) ((ask q U hn ha hz hf).out.2:ℝ) := by
  rw [(ask q U hn ha hz hf).exactOut]
  exact (read_bits (sub_bits hn ha hz hf) _).mono (Nat.le_add_right _ _)

def passWord (q : OracleQ n) (U : ℕ) (hn : n ≤ b) (hb : 4 ≤ b) (ha : Sized b A)
    (ht : Bits b (τ:ℝ)) (hz : Sized b z) (hf : Sized b F) :
    Bill (accepted A τ q z F) (tailTicks n b U + gateTicks (tailWidth n b)) := by
  let r := ask q U hn ha hz hf
  let g := gate (hb.trans (Nat.le_add_left _ _)) (ht.mono (Nat.le_add_left _ _))
    (reply_width q U hn ha hz hf)
  exact ⟨g.out,r.ticks+g.ticks,by rw [g.exactOut,r.exactOut,accepted,residView],
    Nat.add_le_add r.within g.within⟩

end GraphRegularity.Machine.WL
