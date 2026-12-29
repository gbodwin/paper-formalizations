import CalibSeed
namespace GraphRegularity.Gate.Calib
open Machine Addr Occ.Word Cost
variable {n b : ℕ} {A : MatrixQ n} {C ε : ℚ}
def fields (w : ℕ) (d : Data n) := vcode w d.u ++ (vector w d.x ++ vector w d.y)
theorem format (w : ℕ) (d : Data n) :
    memory w d = table w [0,1] ++ (fields w d ++ mcode w d.M) := by
  rw [formatU]
  simp only [rest,fields,List.append_assoc]
theorem length (w : ℕ) (d : Data n) : (fields w d).length = 5*n*(w+1) := by
  simp [fields,vcode,Addr.row,lengthV]
  ring
def init (z : Bool) := blank ⋉ (blank ⋉ (blank ⋉ (blank ⋉ lane z)))
def initTime (n w : ℕ) :=
  let d := blankTime n w
  d+(d+(d+(d+laneTime n w+1)+1)+1)+1
def bill (n b : ℕ) := applyTime n (width n b) 0 (initTime n (width n b)) (5*n)
theorem build [NeZero n] (h : WL.Sized b A) (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ)) :
    let w := width n b
    Within Addr.tick (bill n b) (beginAt (init (decide (1≤C))) 0 n (memory w (input A C ε)) [])
      (.done (fresh n) [] (memory w (seed A (delta A C ε)))) := by
  intro w
  let e : Env := ⟨memory w (input A C ε),[],[]⟩
  let Z := vcode w (fun _ : Fin n => 0)
  let e₁ := store e Z
  let e₂ := store e₁ Z
  let e₃ := store e₂ Z
  let e₄ := store e₃ Z
  have hm : e.mem = memory (width n b) (input A C ε) := rfl
  have a := (blankT hm).seq ((blankT (e:=e₁) hm).seq ((blankT (e:=e₂) hm).seq
    ((blankT (e:=e₃) hm).seq (laneT h hc he (e:=e₄) hm))))
  have u : Runs (init (decide (1≤C))) (initTime n w) (fresh n) e [] (fresh n)
      (store e (fields w (seed A (delta A C ε)))) [] := by
    unfold fields vector store
    simp only [List.append_assoc]
    exact a
  have v := installT u w 0 (5*n) [0,1] (fields w (input A C ε)) (mcode w A)
    (by simp) (format w _) (by rw [length,length]) (length w _)
  rw [format w (seed A (delta A C ε))]
  exact v
end GraphRegularity.Gate.Calib
