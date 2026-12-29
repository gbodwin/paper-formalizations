import TrialMatrix
namespace GraphRegularity.Gate.Trial
open Addr Machine Cost
variable {n b j : ℕ} {A F : MatrixQ n} {z : DistQ n}
def matCost (n w : ℕ) (p : Bool) := tileCost n w (queryTime n w p)
theorem compute [NeZero n] (hn : n ≤ b) (ha : WL.Sized b A) (hz : WL.Sized b z)
    (hf : WL.Sized b F) (j : ℕ) (τ : ℚ) (p : Bool) :
    let w := precision n b
    let m := pair w j τ z A F
    (exec (tile (query p))).Runs (matCost n w p) (n,m,[],[]) (n,m,[],mcode w (result p A z F)) := by
  intro w m
  have sm (t) : WL.Valid b (adjOps n) (formula p A z F t) := by
    have h : 7 ≤ adjOps n := by have u := NeZero.ne n; unfold adjOps pairOps;omega
    cases p
    · exact ⟨(WL.sub_ok hn ha hz hf t).1,(WL.sub_ok hn ha hz hf t).2.trans h⟩
    · exact ⟨⟨ha t,hf t⟩,(show 1 ≤ adjOps n by omega)⟩
  have l := fill (e:=⟨m,[],[]⟩) (a:=query p) (k:=queryTime n w p) (formula p A z F) sm
    (fun i l t r h f g => queryT (A:=A) (F:=F) (z:=z) (w:=w) (j:=j) (τ:=τ)
      (e:=store ⟨m,[],[]⟩ t) h rfl f g p)
  have eq : (fun t => (formula p A z F t).value) = result p A z F := by cases p <;> rfl
  dsimp only at l
  rw [eq] at l
  apply execT
  simpa only [store,List.append_nil] using! l

def mask (a c : Cmd) := Cmd.add .i .ptr ⋉ .branch
  ((.add .size .ptr ⋉ .bump ⋉ .add .j .ptr) ⋉ .branch a c) c
def maskCost (n k : ℕ) := testTime n (testTime n k)
theorem masked {r : Bank} {e : Env} {C : Cut (Fin n)} {i j : Fin n} {w k : ℕ}
    {a c : Cmd} {x y : ℚ}
    (h : Ready n r) (hg : e.grid = reply C) (f : Ref r .i i) (g : Ref r .j j)
    (m : Builds r e w a k (.lit x)) (z : Builds r e w c k (.lit y)) :
    Builds r e w (mask a c) (maskCost n k) (.lit (if inside C (i,j) then x else y)) := by
  have a := plus r .i f.ok
  have b := (plus r .size (by decide)).seq ((bump r).seq (plus r .j g.ok))
  rw [f.val] at a
  rw [h.hn,g.val,← add_assoc n 1 j.val] at b
  let row := fun v : Fin n → Bool => Occ.Stack.row ((List.finRange n).map v)
  have l : e.grid = row C.1 ++ row C.2 := by simp [hg,row,reply,Occ.Stack.Tr.packed,
    Occ.Stack.weakFields,Occ.Stack.tape]
  have len : (row C.1).length = n+1 := by simp [row,Occ.Stack.row]
  have left : At e.grid i.val (some (C.1 i)) := by
    rw [l,At,List.getElem?_append_left (by omega)]
    unfold row Occ.Stack.row
    rw [List.getElem?_append_left (by simp)]
    simp
  have right : At e.grid (n+1+j.val) (some (C.2 j)) := by
    rw [l,At,List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left]
    unfold row Occ.Stack.row
    rw [
      List.getElem?_append_left (by simp )]
    simp
  have q := bitT h b right (by omega) (by unfold addCost; omega) m z
  have v := bitT h a left (by omega) (by unfold addCost;omega) q (z.mono (by unfold testTime;omega))
  cases h₁ : C.1 i <;> cases h₂ : C.2 j <;> simpa [mask,inside,h₁,h₂,maskCost] using v
end GraphRegularity.Gate.Trial
