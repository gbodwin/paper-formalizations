import AddrEndpoint
namespace GraphRegularity.Gate.Addr
open Machine Occ.Word
variable {n w k l : ℕ} {r : Bank} {e : Env} {a b u : Cmd} {x y : Expr}

def reply (C : Cut (Fin n)) := Occ.Stack.Tr.packed (Occ.Stack.weakFields C) (List.finRange n)
def testTime (n k : ℕ) := addCost n+1+addCost n+1+1+(2*n+1+1+(2*n+1+1)+(k+1)+1)+1

theorem bitT {p : ℕ} {v : Bool} (h : Ready n r) (f : Offset r u l p)
    (g : At e.grid p (some v)) (hp : p ≤ 2*n+1) (hl : l ≤ addCost n+1+addCost n+1+1)
    (ha : Builds r e w a k x) (hb : Builds r e w b k y) :
    Builds r e w (u ⋉ .branch a b) (testTime n k) (if v then x else y) := by
  intro s
  have m := f e s 0
  rw [zero_add,show put r .ptr 0 = r by rw [← h.hp]; exact Function.update_eq_self _ _] at m
  obtain ⟨d,t,hg,hd⟩ := g.prefix
  have z := branchT r e s h.hp hg a b (k := k)
    (s' := Program.code w (if v then x else y) ++ s) (by cases v; exact hb s; exact ha s)
  rw [hd] at z
  exact (m.seq z).mono (by unfold testTime; omega)

def inclusion := Cmd.add .i .ptr ⋉ .branch
  ((.add .size .ptr ⋉ .bump ⋉ .add .j .ptr) ⋉ .branch (getM .i .j) zero) zero
def cutSum := total .i zero (total .j zero inclusion)
def cutTime (n w : ℕ) :=
  let k := cap n w
  sumTime n k (sumTime n k (testTime n (testTime n k)))
theorem cutT {d : Data n} (C : Cut (Fin n)) (hm : e.mem = memory w d) (hg : e.grid = reply C) :
    Builds (fresh n) e w cutSum (cutTime n w) (WL.readE d.M C) := by
  apply doubleT (loopReady n) (d := d) hm
  intro t i j h f g _
  have z := zeroT h (d := d) hm
  have m := matrixT h (d := d) hm f g
  have a := plus t .i f.ok
  have b := (plus t .size (by decide)).seq ((bump t).seq (plus t .j g.ok))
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
    rw [List.getElem?_append_left (by simp)]
    simp
  have q := bitT h b right (by omega) (by unfold addCost; omega) m z
  have v := bitT h a left (by omega) (by unfold addCost; omega) q
    (z.mono (by unfold testTime; omega))
  cases h₁ : C.1 i <;> cases h₂ : C.2 j <;> simpa [inclusion,inside,h₁,h₂] using v
end GraphRegularity.Gate.Addr
