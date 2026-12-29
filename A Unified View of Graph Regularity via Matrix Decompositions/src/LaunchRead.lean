import GraphMachine
namespace GraphRegularity.Gate.Launch
open Addr Machine Occ.Word Cost
variable {n b w : ℕ} {A : MatrixQ n} {C ε : ℚ}
def fields (n : ℕ) (C ε : ℚ) : List ℚ := [0,1,C,ε,4,2,n]
def ptr : ℕ → Cmd
  | 0 => .loop .tmp .bump
  | i+1 => ptr i ⋉ .bump
def seek (i : ℕ) := 1+i*2
theorem ptrT {r : Bank} (h : Ready n r) (i : ℕ) : Offset r (ptr i) (seek i) i := by
  induction i with
  | zero =>
    intro e s j k
    exact .one (by simp [Addr.step,ptr,put,h.ht])
  | succ i ih =>
    rw [ptr,show seek (i+1)=seek i+1+1 by unfold seek;omega]
    exact ih.seq (bump _)
def write (i : ℕ) := (ptr i ⋉ .load) ⋉ .save
def ticks (n w i : ℕ) := seek i+readTime w i+1+saveTime w (residualOps n)+1
def header (w n : ℕ) (C ε : ℚ) := table w (fields n C ε)
def B (n b : ℕ) := nextWidth n (Calib.bits n b)
theorem readT {r : Bank} {i : ℕ} {x : ℚ} (h : Ready n r)
    (g : At (fields n C ε) i x) (hx : Bits (B n b) (x:ℝ)) (t : Store) :
    let w := Calib.width n b
    let m := header w n C ε
    Runs (write i) (ticks n w i) r ⟨m,[],t⟩ [] r ⟨m,[],record w x ++ t⟩ [] := by
  intro w m
  obtain ⟨u,rfl⟩ := List.getElem?_eq_some_iff.mp g
  have a := literal h.hp (w:=w) (e:=⟨m,[],t⟩) rfl (ptrT h i) u
  exact commit (b:=B n b) (K:=residualOps n) a hx (Nat.zero_le _)
def rowCode (i : ℕ) := each .i (write i)
def rowTime (n w i : ℕ) := eachTime n (ticks n w i)
def lane (w n : ℕ) (x : ℚ) := vcode w (fun _ : Fin n => x)
theorem laneT {i : ℕ} {x : ℚ} (g : At (fields n C ε) i x)
    (hx : Bits (B n b) (x:ℝ)) (t : Store) :
    let w := Calib.width n b
    let m := header w n C ε
    Runs (rowCode i) (rowTime n w i) (fresh n) ⟨m,[],t⟩ [] (fresh n) ⟨m,[],lane w n x ++ t⟩ [] := by
  intro w m
  let e : Env := ⟨m,[],t⟩
  suffices a : Runs (rowCode i) (rowTime n w i) (fresh n) e [] (fresh n)
      (store e (lane w n x)) [] from a
  rw [lane,vcode_eq]
  apply batch (r:=fresh n) (n:=n) .i rfl (by decide) rfl
  intro j u
  exact readT ((loopReady n).toReady.set .i j.val (by decide) (by decide) (by decide)) g hx (u++t)
end GraphRegularity.Gate.Launch
