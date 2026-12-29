import WLPay
namespace GraphRegularity.Machine.WL
open Cost Expr
variable {n b j : ℕ} {l : Axes n} {p u : DistQ n} {P : ℚ} {M : MatrixQ n}

def pivotWidth (n b : ℕ) := precision n (b + stored n b b)
def pivotTime (n b : ℕ) := 2*n*wordStage n (pivotWidth n b)
def resultBits (n b : ℕ) := outSize n b b (stored n b b)

theorem len (hl : l.Nodup) : l.length ≤ 2*n := by
  rw [← List.toFinset_card_of_nodup hl]
  simpa using Finset.card_le_univ l.toFinset

theorem safeRun (hl : l.Nodup) (hm : Sized b M) (hu : Sized b u) :
    ready M u (pivotWidth n b) (2*n) (l.map unitVec) :=
  all_ready hm hu (order_safe hm hu _ hl)

/-- The word pivot's audit recurses on mathematical rows. Avoid running
this auxiliary trace or re-evaluating callbacks by charging a fixed block. -/
def pivotWord (hl : l.Nodup) (hm : Sized b M) (hu : Sized b u) :
    Bill (eliminate M u (2*n) (l.map unitVec)).1 (pivotTime n b) := by
  let a := walkWords M u _ _ _ (safeRun hl hm hu)
  exact ⟨a.val,pivotTime n b,a.property,le_rfl⟩

theorem pivot_charged (hl : l.Nodup) (hm : Sized b M) (hu : Sized b u) :
    audit M u (pivotWidth n b) (2*n) (l.map unitVec) ≤ (pivotWord hl hm hu).ticks :=
  audit_le _ _ (safeRun hl hm hu) (by rw [List.length_map]; exact len hl)

theorem pivot_bits (hl : l.Nodup) (hm : Sized b M) (hu : Sized b u)
    {v : VecQ n} (h : (eliminate M u (2*n) (l.map unitVec)).1 = some v) :
    Sized (resultBits n b) v := by
  have g := eliminate_eq M u (2*n) (l.map unitVec)
  rw [h,Option.map_some] at g
  intro i
  have a := terminal (M := pack M) (u := pack u) hm hu (order_safe hm hu _ hl) g.symm i
  rw [Fintype.card_fin] at a
  exact a

theorem Sized.mono {I : Type} {p : I → ℚ} {c : ℕ} (h : Sized b p) (g : b ≤ c) :
    Sized c p := fun i => (h i).mono g

def testTime (n b : ℕ) := n*price b 4 + pivotTime n (Expr.width 4 b)
def testBits (n b : ℕ) := resultBits n (Expr.width 4 b)

def testWord (hl : l.Nodup) (hm : Sized b M) (hn : n ≤ b) (hj : j ≤ b)
    (hp : Sized b p) (hP : Bits b (P:ℝ)) :
    Bill (testQ l M P j p).1 (testTime n b) := by
  let s := scaleWord hn hj hp hP
  have hs : Sized (Expr.width 4 b) s.out := by rw [s.exactOut]; exact scale_bits hn hj hp hP
  let t := pivotWord hl (hm.mono (Nat.le_add_left _ _)) hs
  exact ⟨t.out,s.ticks+t.ticks,by rw [t.exactOut,s.exactOut,testQ,view_eq],
    Nat.add_le_add s.within t.within⟩

theorem test_bits (hl : l.Nodup) (hm : Sized b M) (hn : n ≤ b) (hj : j ≤ b)
    (hp : Sized b p) (hP : Bits b (P:ℝ)) {v : VecQ n}
    (h : (testQ l M P j p).1 = some v) : Sized (testBits n b) v := by
  rw [testQ,view_eq] at h
  exact pivot_bits hl (hm.mono (Nat.le_add_left _ _)) (scale_bits hn hj hp hP) h

end GraphRegularity.Machine.WL
