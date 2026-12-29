import GraphEdge
namespace GraphRegularity.Gate.GraphOut
open Addr Machine Occ.Word Cost
variable {n b w : ℕ} {e : Env} {d : Data n} {P : Occ.Part (Fin n)}
theorem edgesT (z : Mode) (ha : WL.Sized b d.M) (hd : WL.Sized b d.u)
    (hm : e.mem = memory (resWidth n b) d) (hg : e.grid = inputGrid z P) :
    let w := resWidth n b
    Runs (edges z) (edgesTime n w) (fresh n) e [] (fresh n) (store e (mcode w (value z d P))) [] := by
  intro w
  unfold edges edgesTime mcode
  apply batch (n:=n) (r:=fresh n) .p rfl (by decide) rfl
  intro i u
  rw [vcode_eq]
  have a := (loopReady n).set .p i.val (.inl rfl)
  apply batch (n:=n) (r:=put (fresh n) .p i.val) .q a.hn (by decide) (by simp [put,fresh])
  intro j v
  exact emitCell z (a.set .q j.val (.inr rfl)) ha hd (e:=store (store e u) v) hg hm (i,j)
    (by simp [put]) (by simp [put])
theorem nodesT (z : Mode) (hd : WL.Sized b d.u)
    (hm : e.mem = memory (resWidth n b) d) :
    let w := resWidth n b
    Runs (nodes z) (nodeTime n w) (fresh n) e [] (fresh n) (store e (vcode w (node z d))) [] := by
  intro w
  unfold nodes nodeTime
  rw [vcode_eq]
  apply batch (n:=n) (r:=fresh n) .p rfl (by decide) rfl
  intro i u
  have a := (loopReady n).set .p i.val (.inl rfl)
  have m : (store e u).mem = table w (cells d) := hm
  cases z with
  | active =>
    have v := vectorT a.toReady m (t:=0) (v:=d.u) rfl (by decide) (i:=i) (z:=.p)
      ⟨by simp [put],by decide,by decide⟩
    exact commit (b:=b) (K:=residualOps n) v (hd i) (Nat.zero_le _)
  | _ => exact commit (b:=b) (K:=residualOps n) (oneT a.toReady m) WL.oneBit (Nat.zero_le _)
def output (w : ℕ) (z : Mode) (d : Data n) (P : Occ.Part (Fin n)) :=
  vcode w (node z d) ++ mcode w (value z d P)
def start (n : ℕ) (z : Mode) (m : Store) (g : Grid) := S.go [code z] (fresh n) ⟨m,g,[]⟩ []
theorem write (z : Mode) (ha : WL.Sized b d.M) (hd : WL.Sized b d.u) (P : Occ.Part (Fin n)) :
    let w := resWidth n b
    let m := memory w d
    let g := inputGrid z P
    Within Addr.step (duration n w) (start n z m g)
      (.go [] (fresh n) ⟨m,g,output w z d P⟩ []) := by
  intro w m g
  let e : Env := ⟨m,g,[]⟩
  have u := edgesT z ha hd (P:=P) (e:=e) rfl rfl
  have t := nodesT z hd (e:=store e (mcode w (value z d P))) rfl
  simpa only [store,e,List.append_nil] using! (u.seq t) []
end GraphRegularity.Gate.GraphOut
