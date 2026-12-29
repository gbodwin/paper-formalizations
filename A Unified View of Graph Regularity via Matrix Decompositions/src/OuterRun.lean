import TrialRun
namespace GraphRegularity.Machine
open Algorithmic Quad
variable {n : ℕ}

structure Record (n : ℕ) where
  len : ℕ
  weights : DistQ n
  t : Prefix n len

def data (D : Record n) : TableRun.Data (Fin n) := ⟨D.len,D.weights,D.t.mask⟩
def output (D : Record n) : Output (Fin n) := ⟨pack D.weights,D.len,D.t.mask,pack D.t.coef⟩

theorem fit (D : Option (Record n)) : TableRun.Fits (D.map output) (D.map data) := by
  cases D with
  | none => trivial
  | some D => exact ⟨D.weights,fun _ => rfl,rfl⟩

def loss (e w : DistQ n) := fun i => (⌊w i / e i⌋₊:ℚ)
def hadQ (A F : MatrixQ n) := fun p => A p*F p

theorem had_eq (A F : MatrixQ n) : pack (hadQ A F) = had (pack A) (pack F) := by
  funext p; simp [hadQ,pack,had]

variable (A : MatrixQ n) (τ : ℚ) (q : OracleQ n) (l : Axes n) (κ : ℕ)
def accepted (x : DistQ n) (F : MatrixQ n) :=
  let R := matrixView (residBuf A x F)
  decide (|read R (q R)| ≤ 2*τ)

def failed (z : DistQ n) (F : MatrixQ n) :=
  let M := matrixView (matrixArray (hadQ A F))
  let h := chooseQ l M |read M (q M)| (8*κ)
  (view (distArray (loss (weightsQ z) h.1)),h.2)

variable {q l} {Q : OracleR n} [NeZero n]
theorem trial_record (hq : Match q Q) (z : DistQ n) (hz : Learn.Prob (pack z)) (r : ℕ) :
    let D := prefixQ A τ q z r
    let t := trial (pack A) τ Q (pack z) r
    output ⟨r,weightsQ z,D⟩ = t ∧ (accepted A τ q z D.F ↔ passed (pack A) τ Q r (pack z)) := by
  obtain ⟨e,g,h⟩ := prefix_eq A τ z hq hz r
  intro D t
  constructor
  · unfold output
    dsimp only
    rw [weights_eq,g,h]
    rfl
  · have eq : pack (resid A z D.F) = t.R (pack A) := by rw [resid_eq,e]; rfl
    simp only [accepted,residView,decide_eq_true_eq,passed]
    have f := rect_read (resid A z D.F) (q (resid A z D.F))
    rw [hq,eq] at f
    rw [← f,hq,eq]
    norm_cast

theorem failed_eq (hq : Match q Q) (hl : Compatible l) (z : DistQ n) (hz : Learn.Prob (pack z))
    (r : ℕ) :
    pack (failed A q l κ z (prefixQ A τ q z r).F).1 =
      reward (pack A) τ Q (certificate Q κ) r (pack z) := by
  let M := hadQ A (prefixQ A τ q z r).F
  have e : pack M = had (pack A) (trial (pack A) τ Q (pack z) r).F := by
    rw [had_eq,(prefix_eq A τ z hq hz r).1]
  have a : pack (chooseQ l M |read M (q M)| (8*κ)).1 = certificate Q κ (pack M) := by
    rw [choose_eq _ _ _ _ hl,Rat.cast_abs,rect_read,hq]
    rfl
  funext i
  rw [reward,← e,← a,← weights_eq]
  simp only [failed,store_eq,view_eq,loss,pack,M,Rat.cast_natCast]
  rw [← DPTime.floor_transfer,Rat.cast_div]

end GraphRegularity.Machine
