import WCut
namespace GraphRegularity.Machine.WL
open Cost Expr
variable {n b k : ℕ} {A F : MatrixQ n} {z : DistQ n} {τ v : ℚ}

theorem coeff_bits (ht : Bits k (τ:ℝ)) (v : ℚ) : Bits (k+4) (factorQ τ v:ℝ) := by
  unfold factorQ
  split
  · rw [Rat.cast_zero]; exact Bits.zero
  · have q : Bits 4 ((4:ℚ):ℝ) := by simpa using natBit (le_refl 4)
    rw [Rat.cast_div]
    split
    · exact ht.div q
    · rw [Rat.cast_neg]; exact ht.neg.div q

theorem masked {C : Cut (Fin n)} (hv : Bits k (v:ℝ)) (p : Fin n × Fin n) :
    Bits k (((if inside C p then v else 0):ℚ):ℝ) := by
  split
  · exact hv
  · rw [Rat.cast_zero]; exact Bits.zero

theorem prefix_size (ht : Bits k (τ:ℝ)) (A : MatrixQ n) (q : OracleQ n) (z : DistQ n) (r : ℕ) :
    Sized (listSize k r) (prefixQ A τ q z r).F := by
  induction r with
  | zero =>
    intro p; simp [prefixQ]; exact Bits.zero
  | succ r ih =>
    intro p
    simp only [prefixQ,store_eq,Rat.cast_add]
    exact ((ih p).add (masked (coeff_bits ht _) _)).mono (by unfold listSize; rw [Nat.succ_mul]; omega)

def maskWord (C : Cut (Fin n)) (hf : Sized b F) (hv : Bits b (v:ℝ)) :
    Bill (fun p => F p + if inside C p then v else 0) (n*(n*price b 1)) :=
  gridBill fun p => runE (binary .plus (.lit (F p)) (.lit (if inside C p then v else 0)))
    ⟨⟨hf p,masked hv p⟩,le_rfl⟩

def rowTicks (n b U : ℕ) :=
  tailTicks n b U + factorTicks (tailWidth n b) + n*(n*price b 1)

structure Room (n k b : ℕ) : Prop where
  hn : n ≤ b
  hk : k+4 ≤ b
  rows : listSize k (n^2) ≤ b

theorem Room.fit (c : Room n k b) {r : ℕ} (h : r ≤ n^2) :
    listSize k r ≤ b := (Nat.mul_le_mul_right _ h).trans c.rows

def wordPrefix (q : OracleQ n) (U : ℕ) (c : Room n k b) (ha : Sized b A)
    (ht : Bits k (τ:ℝ)) (hz : Sized b z) :
    (r : ℕ) → r ≤ n^2 → Bill (prefixQ A τ q z r) (r*rowTicks n b U)
  | 0,_ => ⟨⟨0,Fin.elim0,Fin.elim0⟩,0,rfl,Nat.zero_le _⟩
  | r+1,h => by
    have hr : r ≤ n^2 := by omega
    let D := wordPrefix q U c ha ht hz r hr
    have f : Sized b D.out.F := by
      rw [D.exactOut]
      exact (prefix_size ht A q z r).mono (c.fit hr)
    let a := ask q U c.hn ha hz f
    have g := c.hk.trans (Nat.le_add_left b (readWidth n (Expr.width 7 b)))
    let v := factorWord ((Nat.le_add_left 4 k).trans g)
      (ht.mono ((Nat.le_add_right _ _).trans g)) (reply_width q U c.hn ha hz f)
    have ev : Bits b (v.out:ℝ) := by rw [v.exactOut]; exact (coeff_bits ht _).mono c.hk
    let m := maskWord a.out.1 f ev
    refine ⟨⟨m.out,Fin.snoc D.out.mask a.out.1,Fin.snoc D.out.coef v.out⟩,
      D.ticks+(a.ticks+v.ticks+m.ticks),?_,?_⟩
    · rw [m.exactOut,v.exactOut,a.exactOut,D.exactOut]
      simp only [prefixQ,store_eq,residView]
    · rw [Nat.succ_mul]
      exact Nat.add_le_add D.within (Nat.add_le_add (Nat.add_le_add a.within v.within) m.within)

end GraphRegularity.Machine.WL
