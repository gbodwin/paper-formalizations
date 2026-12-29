import SymRead
namespace GraphRegularity.Gate.Trial.Symmetric
open Machine Addr Cost LearnRun
variable {n b k w j κ U : ℕ} {τ ε a C : ℚ} {A F : MatrixQ n} {z : DistQ n}
def half := bin .div (Orbit.read 5) (bin .plus (Orbit.read 1) (Orbit.read 1))
def halfTicks (n w : ℕ) :=
  binTime (Orbit.cost w 5) (binTime (Orbit.cost w 1) (Orbit.cost w 1))+saveTime w (adjOps n)+1
theorem halfT {v : ℚ} (hv : Bits b (v:ℝ)) (n j : ℕ) (τ : ℚ) :
    let w := precision n b
    let m := header w n j τ ++ record w v
    (exec (half ⋉ .save)).Runs (halfTicks n w) (n,m,[],[]) (n,m,[],record w (v/2)) := by
  intro w m
  let e : Env := ⟨m,[],[]⟩
  have h : e.mem=table w (Orbit.fields n j τ ++ [v]) := by simp [e,m,header,table]
  have t := (loopReady n).toReady
  have a := Orbit.readT t h (i:=1) (x:=1) rfl
  have r := Orbit.readT t h (i:=5) (x:=v) rfl
  have u := Builds.binT .div r (Builds.binT .plus a a)
  have g := commit u ⟨hv,WL.oneBit,WL.oneBit⟩
    (show 2 ≤ adjOps n by unfold adjOps;omega)
  apply execT
  simpa only [e,store,List.append_nil,Expr.value,eval,one_add_one_eq_two] using! g
theorem dupQ (w : ℕ) (v : ℚ) :
    (copy Symbol).Runs (Copy.time (w+1)) (record w v,[]) (record w v,record w v) := by
  simpa [record] using cloneT (record w v)
theorem padH (w n j : ℕ) (τ : ℚ) (s : Store) :
    let h := header w n j τ
    (copy Symbol).Runs (Copy.time (5*(w+1))) (h,s) (h,h++s) := by
  simpa only [lenH] using copyT (header w n j τ) s
theorem clearQ (w n j : ℕ) (τ v : ℚ) :
    (wipe Symbol).Runs (5*(w+1)+(w+1)) (header w n j τ ++ record w v) () := by
  simpa only [List.length_append,lenH,record,digits_length,List.length_cons,List.length_nil] using
    wipeT (header w n j τ ++ record w v)
def halve1 : Box (ℕ × Store × Store) (ℕ × Store × Store × Store) :=
  (peel sign).route (fun (n₀,h₀,s₀) => (s₀,(n₀,h₀)))
    (fun (d₀,c₀) (n₀,h₀) => (n₀,h₀,d₀,c₀))
def halve2 : Box (ℕ × Store × Store × Store) (ℕ × Store × Store × Store) :=
  (copy Symbol).route (fun (n₀,h₀,d₀,c₀) => ((h₀,c₀),(n₀,d₀)))
    (fun (h₀,m₀) (n₀,d₀) => (n₀,h₀,d₀,m₀))
def halve3 : Box (ℕ × Store × Store × Store) (ℕ × Store × Store × Store × Store) :=
  (exec (half ⋉ .save)).route (fun (n₀,h₀,d₀,m₀) => ((n₀,m₀,[],[]),(h₀,d₀)))
    (fun (n₀,m₀,_,x₀) (h₀,d₀) => (n₀,h₀,d₀,m₀,x₀))
def halve4 : Box (ℕ × Store × Store × Store × Store) (ℕ × Store × Store × Store) :=
  (wipe Symbol).route (fun (n₀,h₀,d₀,m₀,x₀) => (m₀,(n₀,h₀,d₀,x₀)))
    (fun () (n₀,h₀,d₀,x₀) => (n₀,h₀,d₀,x₀))
def halve5 : Box (ℕ × Store × Store × Store) (ℕ × Store × Store × Store × Store) :=
  (copy Symbol).route (fun (n₀,h₀,d₀,x₀) => ((x₀,[]),(n₀,h₀,d₀)))
    (fun (x₀,y₀) (n₀,h₀,d₀) => (n₀,h₀,d₀,x₀,y₀))
def halve := halve1 ▷▷ halve2 ▷▷ halve3 ▷▷ halve4 ▷▷ halve5
def halveCost (n w : ℕ) :=
  Box.join (peelCost w) (Box.join (Copy.time (5*(w+1))) (Box.join (halfTicks n w) (Box.join (5*(w+1)+(w+1)) ((Copy.time (w+1))))))
theorem halveT {v : ℚ} (hv : Bits b (v:ℝ)) (n j : ℕ) (τ : ℚ) (d : Store) :
    let w := precision n b
    let h := header w n j τ
    let x := record w (v/2)
    halve.Runs (halveCost n w) (n,h,record w v++d) (n,h,d,x,x) := by
  intro w h x
  let y := x
  let c := record w v
  let s := c++d
  let m := h++c
  have u1 : halve1.Runs (peelCost w) (n,h,s) (n,h,d,c) := by
    unfold halve1
    apply Box.wiring _ _ _ (n,h) (takeQ w v d) <;> rfl
  have u2 : halve2.Runs (Copy.time (5*(w+1))) (n,h,d,c) (n,h,d,m) := by
    unfold halve2
    apply Box.wiring _ _ _ (n,d) (padH w n j τ c) <;> rfl
  have u3 : halve3.Runs (halfTicks n w) (n,h,d,m) (n,h,d,m,x) := by
    unfold halve3
    apply Box.wiring _ _ _ (h,d) (halfT hv n j τ) <;> rfl
  have u4 : halve4.Runs (5*(w+1)+(w+1)) (n,h,d,m,x) (n,h,d,x) := by
    unfold halve4
    apply Box.wiring _ _ _ (n,h,d,x) (clearQ w n j τ v) <;> rfl
  have u5 : halve5.Runs (Copy.time (w+1)) (n,h,d,x) (n,h,d,x,y) := by
    unfold halve5
    apply Box.wiring _ _ _ (n,h,d) (dupQ w (v/2)) <;> rfl
  exact u1.seqT (u2.seqT (u3.seqT (u4.seqT (u5))))

end GraphRegularity.Gate.Trial.Symmetric
