import SymRead
namespace GraphRegularity.Gate.Trial.Symmetric
open Machine Addr Cost LearnRun
variable {n b k w j κ U : ℕ} {τ ε a C : ℚ} {A F : MatrixQ n} {z : DistQ n}
def turned (M : Cut (Fin n)) : Cut (Fin n) := (M.2,M.1)
theorem joinSides (f g : Fin n → Bool) :
    (move (Option Bool)).Runs (Copy.time (n+1)) (side f,side g) (reply (f,g)) := by
  rw [fields,← sideLen f]
  exact moveT _ _
theorem dupSide (f : Fin n → Bool) :
    (copy (Option Bool)).Runs (Copy.time (n+1)) (side f,[]) (side f,side f) := by
  rw [← sideLen f]
  exact cloneT _
def both1 : Box (Grid) (Grid × Grid) :=
  (peel Option.isNone).route (fun s₀ => (s₀,()))
    (fun (u₀,l₀) () => (u₀,l₀))
def both2 : Box (Grid × Grid) (Grid × Grid × Grid) :=
  (peel Option.isNone).route (fun (u₀,l₀) => (u₀,l₀))
    (fun (t₀,r₀) l₀ => (t₀,l₀,r₀))
def both3 : Box (Grid × Grid × Grid) (Grid × Grid × Grid × Grid) :=
  (copy (Option Bool)).route (fun (t₀,l₀,r₀) => ((l₀,[]),(t₀,r₀)))
    (fun (l₀,p₀) (t₀,r₀) => (t₀,l₀,p₀,r₀))
def both4 : Box (Grid × Grid × Grid × Grid) (Grid × Grid × Grid × Grid × Grid) :=
  (copy (Option Bool)).route (fun (t₀,l₀,p₀,r₀) => ((r₀,[]),(t₀,l₀,p₀)))
    (fun (r₀,q₀) (t₀,l₀,p₀) => (t₀,l₀,p₀,r₀,q₀))
def both5 : Box (Grid × Grid × Grid × Grid × Grid) (Grid × Grid × Grid × Grid) :=
  (move (Option Bool)).route (fun (t₀,l₀,p₀,r₀,q₀) => ((l₀,r₀),(t₀,p₀,q₀)))
    (fun x₀ (t₀,p₀,q₀) => (t₀,x₀,p₀,q₀))
def both6 : Box (Grid × Grid × Grid × Grid) (Grid × Grid × Grid) :=
  (move (Option Bool)).route (fun (t₀,x₀,p₀,q₀) => ((q₀,p₀),(t₀,x₀)))
    (fun y₀ (t₀,x₀) => (t₀,x₀,y₀))
def both := both1 ▷▷ both2 ▷▷ both3 ▷▷ both4 ▷▷ both5 ▷▷ both6
def bothCost (n : ℕ) :=
  Box.join (peelCost n) (Box.join (peelCost n) (Box.join (Copy.time (n+1)) (Box.join (Copy.time (n+1)) (Box.join (Copy.time (n+1)) ((Copy.time (n+1)))))))
theorem bothT (M : Cut (Fin n)) (t : Grid) :
    both.Runs (bothCost n) (reply M++t) (t,reply M,reply (turned M)) := by
  let l := side M.1
  let r := side M.2
  let u := r++t
  let s := l++u
  let p := l
  let q := r
  let x := reply M
  let y := reply (turned M)
  have u1 : both1.Runs (peelCost n) s (u,l) := by
    unfold both1
    apply Box.wiring _ _ _ () (takeG M.1 u) <;> rfl
  have u2 : both2.Runs (peelCost n) (u,l) (t,l,r) := by
    unfold both2
    apply Box.wiring _ _ _ l (takeG M.2 t) <;> rfl
  have u3 : both3.Runs (Copy.time (n+1)) (t,l,r) (t,l,p,r) := by
    unfold both3
    apply Box.wiring _ _ _ (t,r) (dupSide M.1) <;> rfl
  have u4 : both4.Runs (Copy.time (n+1)) (t,l,p,r) (t,l,p,r,q) := by
    unfold both4
    apply Box.wiring _ _ _ (t,l,p) (dupSide M.2) <;> rfl
  have u5 : both5.Runs (Copy.time (n+1)) (t,l,p,r,q) (t,x,p,q) := by
    unfold both5
    apply Box.wiring _ _ _ (t,p,q) (joinSides M.1 M.2) <;> rfl
  have u6 : both6.Runs (Copy.time (n+1)) (t,x,p,q) (t,x,y) := by
    unfold both6
    apply Box.wiring _ _ _ (t,x) (joinSides M.2 M.1) <;> rfl
  have total := u1.seqT (u2.seqT (u3.seqT (u4.seqT (u5.seqT (u6)))))
  rw [show reply M++t=s by rw [fields,List.append_assoc]]
  exact total
end GraphRegularity.Gate.Trial.Symmetric
