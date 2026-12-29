import SymHalf
import SymMasks
import SymSpace
namespace GraphRegularity.Gate.Trial.Symmetric
open Machine Addr Cost LearnRun
variable {n b k w j κ U : ℕ} {τ ε a C : ℚ} {A F : MatrixQ n} {z : DistQ n}
def double (F : MatrixQ n) (M : Cut (Fin n)) (v : ℚ) :=
  added (added F M (v/2)) (turned M) (v/2)
theorem halfBits {v : ℚ} (hv : Bits (k+4) (v:ℝ)) : Bits (k+4+2) ((v/2:ℚ):ℝ) := by
  rw [Rat.cast_div]
  exact hv.div (by simpa using WL.natBit (le_refl 2))
theorem plusOne {r : ℕ} (hf : WL.Sized (limit k r) F) (M : Cut (Fin n)) {v : ℚ}
    (hv : Bits (k+4+2) (v:ℝ)) : WL.Sized (limit k (r+1)) (added F M v) := by
  intro p
  rw [added,Rat.cast_add]
  exact ((hf p).add (WL.masked hv _)).mono (by unfold limit;rw [Nat.succ_mul];omega)
abbrev Work := ℕ × Store × Store × Grid × Store × Grid × Store × Grid × Store
def turn1 : Box (ℕ × Store × Store × Grid × Store × Grid × Store × Grid × Store) (ℕ × Store × Store × Grid × Store × Grid × Store × Grid × Store × Grid × Grid) :=
  (both).route (fun (n₀,h₀,f₀,g₀,d₀,l₀,a₀,r₀,c₀) => (g₀,(n₀,h₀,f₀,d₀,l₀,a₀,r₀,c₀)))
    (fun (m₀,u₀,t₀) (n₀,h₀,f₀,d₀,l₀,a₀,r₀,c₀) => (n₀,h₀,f₀,m₀,d₀,l₀,a₀,r₀,c₀,u₀,t₀))
def turn2 : Box (ℕ × Store × Store × Grid × Store × Grid × Store × Grid × Store × Grid × Grid) (ℕ × Store × Store × Grid × Store × Grid × Store × Grid × Store × Grid × Grid × Store × Store) :=
  (halve).route (fun (n₀,h₀,f₀,m₀,d₀,l₀,a₀,r₀,c₀,u₀,t₀) => ((n₀,h₀,d₀),(f₀,m₀,l₀,a₀,r₀,c₀,u₀,t₀)))
    (fun (n₀,h₀,e₀,x₀,y₀) (f₀,m₀,l₀,a₀,r₀,c₀,u₀,t₀) => (n₀,h₀,f₀,m₀,e₀,l₀,a₀,r₀,c₀,u₀,t₀,x₀,y₀))
def turn3 : Box (ℕ × Store × Store × Grid × Store × Grid × Store × Grid × Store × Grid × Grid × Store × Store) (ℕ × Store × Store × Grid × Store × Grid × Store × Grid × Store × Grid × Store) :=
  (install).route (fun (n₀,h₀,f₀,m₀,e₀,l₀,a₀,r₀,c₀,u₀,t₀,x₀,y₀) => ((n₀,h₀,f₀,u₀,x₀,l₀,a₀),(m₀,e₀,r₀,c₀,t₀,y₀)))
    (fun (n₀,h₀,i₀,p₀,s₀) (m₀,e₀,r₀,c₀,t₀,y₀) => (n₀,h₀,i₀,m₀,e₀,p₀,s₀,r₀,c₀,t₀,y₀))
def turn4 : Box (ℕ × Store × Store × Grid × Store × Grid × Store × Grid × Store × Grid × Store) (ℕ × Store × Store × Grid × Store × Grid × Store × Grid × Store) :=
  (install).route (fun (n₀,h₀,i₀,m₀,e₀,p₀,s₀,r₀,c₀,t₀,y₀) => ((n₀,h₀,i₀,t₀,y₀,r₀,c₀),(m₀,e₀,p₀,s₀)))
    (fun (n₀,h₀,o₀,q₀,b₀) (m₀,e₀,p₀,s₀) => (n₀,h₀,o₀,m₀,e₀,p₀,s₀,q₀,b₀))
def turn := turn1 ▷▷ turn2 ▷▷ turn3 ▷▷ turn4
def turnCost (n w : ℕ) :=
  Box.join (bothCost n) (Box.join (halveCost n w) (Box.join (installCost n w) ((installCost n w))))
theorem turnT {z : ℕ} {v : ℚ} (hf : WL.Sized (limit k z) F) (hz : z+2 ≤ 2*n^2)
    (hv : Bits (k+4) (v:ℝ)) (κ j : ℕ) (τ : ℚ) (M : Cut (Fin n)) (m : Grid) (e : Store)
    (l : Grid) (a : Store) (r : Grid) (c : Store) :
    let w := wd n k κ
    let h := header w n j τ
    let x := record w (v/2)
    turn.Runs (turnCost n w) (n,h,mcode w F,reply M++m,record w v++e,l,a,r,c)
      (n,h,mcode w (double F M v),m,e,reply M++l,x++a,reply (turned M)++r,x++c) := by
  intro w h x
  have room := coefSpace n k κ
  have hv₂ := (halfBits hv).mono room
  let f := mcode w F
  let g := reply M++m
  let d := record w v++e
  let u := reply M
  let t := reply (turned M)
  let y := x
  let i := mcode w (added F M (v/2))
  let o := mcode w (double F M v)
  let p := u++l
  let q := t++r
  let s := x++a
  let b := x++c
  have u1 : turn1.Runs (bothCost n) (n,h,f,g,d,l,a,r,c) (n,h,f,m,d,l,a,r,c,u,t) := by
    unfold turn1
    apply Box.wiring _ _ _ (n,h,f,d,l,a,r,c) (bothT M m) <;> rfl
  have u2 : turn2.Runs (halveCost n w) (n,h,f,m,d,l,a,r,c,u,t) (n,h,f,m,e,l,a,r,c,u,t,x,y) := by
    unfold turn2
    apply Box.wiring _ _ _ (f,m,l,a,r,c,u,t) (halveT (hv.mono (show k+4 ≤ bits n k κ by omega)) n j τ e) <;> rfl
  have u3 : turn3.Runs (installCost n w) (n,h,f,m,e,l,a,r,c,u,t,x,y) (n,h,i,m,e,p,s,r,c,t,y) := by
    unfold turn3
    apply Box.wiring _ _ _ (m,e,r,c,t,y) (installT (hf.mono (space (by omega))) hv₂ M j τ l a) <;> rfl
  have u4 : turn4.Runs (installCost n w) (n,h,i,m,e,p,s,r,c,t,y) (n,h,o,m,e,p,s,q,b) := by
    unfold turn4
    apply Box.wiring _ _ _ (m,e,p,s) (installT ((plusOne hf M (halfBits hv)).mono (space (by omega))) hv₂ (turned M) j τ r c) <;> rfl
  exact u1.seqT (u2.seqT (u3.seqT (u4)))

end GraphRegularity.Gate.Trial.Symmetric
