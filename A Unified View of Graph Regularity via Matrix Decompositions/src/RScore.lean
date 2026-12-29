import OccBits
import WMatrix
namespace GraphRegularity.Occ.Word
open Machine Machine.WL Cost
namespace RR
open GraphRegularity.RefineRun
variable {n b : ℕ} {D : MatrixQ n}
theorem qRead (D : MatrixQ n) (C : Cut (Fin n)) :
    (readCut D C).1 = |Machine.read D C| := by
  apply Rat.cast_injective (α := ℝ)
  rw [read_eq,Rat.cast_abs,rect_read]; rfl

def singleCost (n b U : ℕ) := U + WL.price b (sumOps n) + 2
def single (q : OracleQ n) (U : ℕ) (hd : Sized b D) :
    Bill (q D,(readCut D (q D)).1) (singleCost n b U) := by
  let c := q D
  let a := readWord hd c
  exact ⟨(c,mag a.out), U+a.ticks+2,by rw [mag_eq,a.exactOut,qRead],
    Nat.add_le_add_right (Nat.add_le_add_left a.within _) _⟩

def oneCost (n b U : ℕ) := singleCost n b U + n*n*10
def one (q : OracleQ n) (U : ℕ) (hd : Sized b D) (P : Part (Fin n)) (j : Fin P.k × Fin P.k) :
    Bill (reply (Equiv.refl (Fin n)) q U D P.f j).1 (oneCost n b U) := by
  let r := (localQuery (Equiv.refl (Fin n)) D P.f j).1
  have hr : Sized b r := by
    intro p
    unfold r localQuery
    rw [tab_eq]
    change Bits _ (((if (atCell P.f j p).1 then D p else 0):ℚ):ℝ)
    split
    · exact hd _
    · rw [Rat.cast_zero]; exact Bits.zero
  let m := single q U hr
  exact ⟨m.out,m.ticks+n*n*10,m.exactOut,Nat.add_le_add_right m.within _⟩

theorem one_width (q : OracleQ n) (U : ℕ) (hd : Sized b D) (P : Part (Fin n))
    (j : Fin P.k × Fin P.k) :
    Bits (readWidth n b) ((one q U hd P j).out.2:ℝ) := by
  rw [(one q U hd P j).exactOut]
  let r := (localQuery (Equiv.refl (Fin n)) D P.f j).1
  have hr : Sized b r := by
    intro p
    unfold r localQuery
    rw [tab_eq]
    change Bits _ (((if (atCell P.f j p).1 then D p else 0):ℚ):ℝ)
    split
    · exact hd _
    · rw [Rat.cast_zero]; exact Bits.zero
  change Bits _ ((readCut r (q r)).1:ℝ)
  rw [qRead,Rat.cast_abs]
  exact (read_bits hr _).abs

def allCost (n b U : ℕ) :=
  n*n*(oneCost n b U+3) + WL.price (readWidth n b) (sumOps n)

def all (q : OracleQ n) (U : ℕ) (hd : Sized b D) (P : Part (Fin n)) :
    Bill ((fun j => (reply (Equiv.refl (Fin n)) q U D P.f j).1.1),
        ∑ j, (reply (Equiv.refl (Fin n)) q U D P.f j).1.2) (allCost n b U) := by
  let a := tab (pairs (Equiv.refl (Fin P.k))) fun j =>
    ((one q U hd P j).out, (one q U hd P j).ticks)
  let r := fun j => (a.1 j).2
  have h : Sized (readWidth n b) r := by
    intro j
    dsimp only [r,a]
    rw [tab_eq]
    exact one_width q U hd P j
  have sz : P.k ≤ n := by simpa using P.size
  let e := collect fun i => collect fun j => Expr.lit (r (i,j))
  have g : Valid (readWidth n b) (sumOps n) e := by
    have h0 := collectBudget (b := readWidth n b) (k := P.k)
      (fun i => collect fun j => Expr.lit (r (i,j))) (fun i => by
        simpa using collectBudget (k := 0) (b := readWidth n b) (fun j => Expr.lit (r (i,j)))
          (fun j => ⟨h _,le_rfl⟩))
    exact ⟨h0.1,h0.2.trans (by unfold sumOps; gcongr)⟩
  let s := runE e g
  have ae : ∀ j, a.1 j = (reply (Equiv.refl (Fin n)) q U D P.f j).1 := by
    intro j; dsimp only [a]; rw [tab_eq]; exact (one q U hd P j).exactOut
  refine ⟨((fun j => (a.1 j).1),s.out),a.2+s.ticks,?_,Nat.add_le_add ?_ s.within⟩
  · simp only [s.exactOut,e,collected,Expr.value,r,ae,Fintype.sum_prod_type]
  · have t := tab_le (pairs (Equiv.refl (Fin P.k))) (fun j =>
        ((one q U hd P j).out, (one q U hd P j).ticks)) (k := oneCost n b U)
        (fun j => (one q U hd P j).within)
    rw [Fintype.card_prod,Fintype.card_fin] at t
    exact t.trans (by gcongr)
end RR
end GraphRegularity.Occ.Word
