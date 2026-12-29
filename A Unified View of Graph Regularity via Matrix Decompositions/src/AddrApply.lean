import AddrBatch
namespace GraphRegularity.Gate.Addr
open Machine Cost Occ.Word
variable {n b : ℕ} {d : Data n} {e : Env}
structure Sized (b : ℕ) (d : Data n) : Prop where
  matrix : WL.Sized b d.M
  weights : WL.Sized b d.u
  left : WL.Sized b d.x
  right : WL.Sized b d.y
def change (z sideBit : Bool) := each .p (pivot z sideBit ⋉ .save)
def axisTime (n b : ℕ) (z : Bool) := eachTime n
  (pivotTime n (precision n b) z+saveTime (precision n b) (adjOps n)+1)
def changed (z : Bool) := change z true ⋉ change z false
def changeTime (n b : ℕ) (z : Bool) := axisTime n b z+axisTime n b z+1
def vector (w : ℕ) (v : VecQ n) :=
  vcode w (fun i => v (false,i)) ++ vcode w (fun i => v (true,i))

theorem axis (h : Sized b d) (hm : e.mem = table (precision n b) (cells d))
    (z sideBit : Bool) :
    Runs (change z sideBit) (axisTime n b z) (fresh n) e [] (fresh n)
      (store e (vcode (precision n b) (fun i => project d.M d.u d.x d.y z (sideBit,i)))) [] := by
  rw [vcode_eq]
  unfold change axisTime
  apply batch (n := n) (r := fresh n) .p rfl (by decide) rfl
  intro i t
  obtain ⟨u,v⟩ := adjustment d.M d.u d.x d.y h.matrix h.weights h.left h.right z (sideBit,i)
  have a := (loopReady n).set .p i.val (.inl rfl)
  exact commit (pivotT a (e := store e t) hm z sideBit i (by simp [put])) u v

theorem changedT (h : Sized b d) (hm : e.mem = table (precision n b) (cells d)) (z : Bool) :
    Runs (changed z) (changeTime n b z) (fresh n) e [] (fresh n)
      (store e (vector (precision n b) (project d.M d.u d.x d.y z))) [] := by
  let v := project d.M d.u d.x d.y z
  have a := axis h hm z true
  have c := axis h (e := store e (vcode (precision n b) (fun i => v (true,i)))) hm z false
  unfold vector store
  rw [List.append_assoc]
  exact a.seq c

def resWidth (n b : ℕ) := Expr.width (residualOps n) b + 1
def residuals := each .p (each .q (residual ⋉ .save))
def matrixTime (n b : ℕ) := eachTime n (eachTime n
  (resTime n (resWidth n b)+saveTime (resWidth n b) (residualOps n)+1))
def values (d : Data n) (P : Occ.Part (Fin n)) : MatrixQ n :=
  fun p => (RefineRun.entry d.M d.u P.f p).1

theorem residualsT (ha : WL.Sized b d.M) (hd : WL.Sized b d.u)
    (hm : e.mem = table (resWidth n b) (cells d)) (P : Occ.Part (Fin n)) (hg : e.grid = eqGrid P) :
    Runs residuals (matrixTime n b) (fresh n) e [] (fresh n)
      (store e (mcode (resWidth n b) (values d P))) [] := by
  unfold residuals matrixTime mcode
  apply batch (n := n) (r := fresh n) .p rfl (by decide) rfl
  intro i t
  rw [vcode_eq]
  have a := (loopReady n).set .p i.val (.inl rfl)
  apply batch (n := n) (r := put (fresh n) .p i.val) .q (by simp [put,fresh]) (by decide) (by simp [put,fresh])
  intro j s
  have c := a.set .q j.val (.inr rfl)
  have g := residualT c (e := store (store e t) s) hg hm (i,j)
    (by simp [put]) (by simp [put])
  have eq := residual_eq P d.M d.u (i,j)
  have h := residual_valid P ha hd (i,j)
  have z := commit g h.1 h.2
  dsimp only at z
  rw [eq] at z
  exact z
end GraphRegularity.Gate.Addr
