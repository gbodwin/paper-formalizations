import AddrGrid
import AddrMemory
namespace GraphRegularity.Gate.Addr
open Machine
variable {n b : ℕ} {d : Data n}
def axisData (d : Data n) (z : Bool) : Data n :=
  {d with y := project d.M d.u d.x d.y z}
def matrixData (d : Data n) (P : Occ.Part (Fin n)) : Data n :=
  {d with M := values d P}
def axisBill (n b : ℕ) (z : Bool) := applyTime n (precision n b) 3 (changeTime n b z) (2*n)
def matrixBill (n b : ℕ) := gridTime n + applyTime n (resWidth n b) 5 (matrixTime n b) (n*n)
def memory (w : ℕ) (d : Data n) := table w (cells d)

theorem updateAxis (h : Sized b d) (z : Bool) :
    let w := precision n b
    (Trace.advance tick)^[axisBill n b z]
      (beginAt (changed z) 3 n (memory w d) []) =
      .done (fresh n) [] (memory w (axisData d z)) := by
  intro w
  have t := changedT h (e := ⟨memory w d,[],[]⟩) rfl z
  have v := installT t w 3 (2*n) (headX d) (vector w d.y) (mcode w d.M)
    (lengthX d) (formatX w d) (by rw [lengthV,lengthV]) (lengthV _ _)
  unfold memory
  rw [formatX w (axisData d z)]
  exact v.run rfl

theorem matrixTapes [NeZero n] (ha : WL.Sized b d.M) (hd : WL.Sized b d.u)
    (P : Occ.Part (Fin n)) :
    let w := resWidth n b
    Within tick (matrixBill n b) (initial n (memory w d) (Occ.Stack.encodePart P))
      (.done (fresh n) (eqGrid P) (memory w (matrixData d P))) := by
  intro w
  have t := residualsT ha hd (e := ⟨memory w d,eqGrid P,[]⟩) rfl P rfl
  have v := installT t w 5 (n*n) (headY d) (mcode w d.M) []
    (lengthY d) (formatY w d) (by rw [lengthM,lengthM]) (lengthM _ _)
  unfold memory
  rw [formatY w (matrixData d P)]
  exact (gridT (memory w d) P).trans v

theorem updateMatrix [NeZero n] (ha : WL.Sized b d.M) (hd : WL.Sized b d.u)
    (P : Occ.Part (Fin n)) :
    let w := resWidth n b
    (Trace.advance tick)^[matrixBill n b] (initial n (memory w d) (Occ.Stack.encodePart P)) =
      .done (fresh n) (eqGrid P) (memory w (matrixData d P)) :=
  (matrixTapes ha hd P).run rfl
end GraphRegularity.Gate.Addr
