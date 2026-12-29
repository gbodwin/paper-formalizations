import AddrMagnitude
namespace GraphRegularity.Gate.Addr.Weak
open Machine Occ.Word
variable {α : Type} (o : Port α) {n b U : ℕ} {d : Data n} {q : OracleQ n}
def seekTime (n b : ℕ) := gridTime n+(matrixTime n b+baseTime n 5+1)+1
def slot (n : ℕ) := put (fresh n) .ptr (2+5*n)
theorem requestT [NeZero n] (ha : WL.Sized b d.M) (hd : WL.Sized b d.u)
    (P : Occ.Part (Fin n)) :
    let w := resWidth n b
    Within (move o) (seekTime n b)
      (.work (initial n (memory w d) (Occ.Stack.encodePart P)))
      (.call (slot n) (memory w d) (eqGrid P) (o.send (mcode w (values d P)))) := by
  intro w
  let e : Env := ⟨memory w d,eqGrid P,[]⟩
  let data := mcode w (values d P)
  have h := residualsT ha hd (e := e) rfl P rfl
  have p := baseT (loopReady n).toReady 5 (store e data) [] 0
  have z : put (fresh n) .ptr 0 = fresh n := Function.update_eq_self _ _
  rw [z,zero_add] at p
  have u := ((h.seq p) []).lift (g := tick) State.exec (by intro i j t; simp only [tick,t])
  have t := before o ((gridT (memory w d) P).trans u) (by trivial)
  have fix : store e data = ⟨memory w d,eqGrid P,data⟩ := by simp [e,store]
  rw [fix] at t
  refine t.trans (.one ?_)
  simp [move,tick,step,put,slot,data,show Function.update (fresh n) Reg.ptr 0 = fresh n from z]

theorem gridLen (P : Occ.Part (Fin n)) : (eqGrid P).length = n*(n+1) := by
  unfold eqGrid
  rw [Occ.Stack.Tag.tape_len n _ (by simp [Occ.Stack.inputRows,Occ.Stack.bits])]
  simp [Occ.Stack.inputRows]

def portTime (n w U : ℕ) :=
  U+(n*(n+1)+1+(replaceTime w (2+5*n) (n*n)+1)+1)
theorem exchange {w : ℕ} (ho : Contract o q w b U)
    (P : Occ.Part (Fin n)) (hr : WL.Sized b (values d P)) :
    let M := values d P
    Within (move o) (portTime n w U) (.call (slot n) (memory w d) (eqGrid P) (o.send (mcode w M)))
      (.update (.done (fresh n) (reply (q M)) (memory w (matrixData d P)))) := by
  intro M
  let cuts := reply (q M)
  obtain ⟨t,ht,st,rt⟩ := ho M hr
  have a := ht.lift (g := move o) (.call (slot n) (memory w d) (eqGrid P))
    (by intro i j h; simp only [move,h])
  have c := clearGrid o (slot n) (memory w d) (eqGrid P) (mcode w M) cuts
  have z : put (slot n) .ptr 0 = fresh n := by
    simp [slot,put,show Function.update (fresh n) Reg.ptr 0 = fresh n from Function.update_eq_self _ _]
  have f : slot n .ptr = 2+5*n := by simp [slot,put]
  rw [gridLen,z,f] at c
  have p := (replaceT w (headY d) (mcode w d.M) (mcode w M) []
    (by rw [lengthM,lengthM]) (n*n) (lengthM _ _)).lift (g := tick) (.install (fresh n) cuts)
    (by intro i j h; simp only [tick,h])
  rw [lengthY,← formatY w d] at p
  have k := (p.trans (.cons rfl (.refl _))).lift (g := move o) Q.update
    (by intro i j h; simp only [move,h])
  rw [show memory w (matrixData d P) = table w (headY d) ++ (mcode w M ++ []) from
    formatY w (matrixData d P)]
  exact a.trans (.cons (by simp only [move,st,rt,cuts]) (.exactT (c.trans k)))
end GraphRegularity.Gate.Addr.Weak
