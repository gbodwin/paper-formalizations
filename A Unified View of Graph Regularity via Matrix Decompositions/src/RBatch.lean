import RScore
namespace GraphRegularity.Occ.Word.RR
open Machine Machine.WL Cost GraphRegularity.RefineRun

variable {n b : ℕ} {D : MatrixQ n}
def inspect (q : OracleQ n) (U : ℕ) (P : Part (Fin n)) (mode : Bool) (D : MatrixQ n) :=
  if mode then
    let z := fun j => (reply (Equiv.refl (Fin n)) q U D P.f j).1
    ((RefineRun.tab (pairs (Equiv.refl (Fin n))) (strongMatch P.f (fun j => (z j).1))).1,
      ∑ j, (z j).2)
  else
    ((RefineRun.tab (pairs (Equiv.refl (Fin n))) (weakMatch P.f (q D))).1,
      (readCut D (q D)).1)

def inspectCost (n b U : ℕ) := allCost n b U + singleCost n b U + n*n*(20+n*n*10)

def inspectWord (q : OracleQ n) (U : ℕ) (P : Part (Fin n)) (mode : Bool) (hd : Sized b D) :
    Bill (inspect q U P mode D) (inspectCost n b U) := by
  exact if yes : mode then by
    let a := all q U hd P
    let r := RefineRun.tab (pairs (Equiv.refl (Fin n))) (strongMatch P.f a.out.1)
    exact ⟨(r.1,a.out.2),a.ticks+n*n*(20+n*n*10),by
      unfold r; rw [a.exactOut,inspect,ite_eq_left yes],
      Nat.add_le_add_right (a.within.trans (Nat.le_add_right _ _)) _⟩
  else by
    let a := single q U hd
    let r := RefineRun.tab (pairs (Equiv.refl (Fin n))) (weakMatch P.f a.out.1)
    exact ⟨(r.1,a.out.2),a.ticks+n*n*(20+n*n*10),by
      unfold r; rw [a.exactOut,inspect,ite_eq_right yes],
      Nat.add_le_add_right (a.within.trans (Nat.le_add_left _ _)) _⟩

def scoreWidth (n b : ℕ) := n*n*(readWidth n b+1)+readWidth n b

theorem inspect_bits (q : OracleQ n) (U : ℕ) (P : Part (Fin n)) (mode : Bool) (hd : Sized b D) :
    Bits (scoreWidth n b) ((inspect q U P mode D).2:ℝ) := by
  unfold inspect
  split
  · dsimp only; rw [Rat.cast_sum]
    have h (j) := one_width q U hd P j
    simp only [Bill.exactOut] at h
    have g := Bits.sum h
    rw [Fintype.card_prod,Fintype.card_fin] at g
    have u : P.k ≤ n := by simpa using P.size
    exact g.mono (le_trans (by gcongr) (Nat.le_add_right (n*n*(readWidth n b+1)) _))
  · dsimp only; rw [qRead,Rat.cast_abs]
    exact (read_bits hd _).abs.mono (Nat.le_add_left _ _)

def config (q : OracleQ n) (U : ℕ) (mode : Bool) (A : MatrixQ n) (α : ℚ) :
    Config (Fin n) n := ⟨Equiv.refl _,q,U,A,α,mode⟩

theorem inspect_eq (q : OracleQ n) (U : ℕ) (P : Part (Fin n)) (mode : Bool)
    (A : MatrixQ n) (α : ℚ) :
    inspect q U P mode (RefineRun.residual (Equiv.refl (Fin n)) A α P.f).1 =
      (sample (config q U mode A α) P).1 := by
  cases mode
  · rfl
  · simp only [inspect,sample,config,strongNext,RefineRun.strong,↓reduceIte,load,addUp,Prod.fst_sum,tab_eq]

end GraphRegularity.Occ.Word.RR
