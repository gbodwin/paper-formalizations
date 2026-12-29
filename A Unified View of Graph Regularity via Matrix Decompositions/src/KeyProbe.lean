import KeyExact
namespace GraphRegularity.Gate.Key
open Addr Machine
variable {n r w k : ℕ} {a : Bank} {e : Env} {C : Fin r → Cut (Fin n)}
  {U X : Finset (Fin n)} {c : Cmd} {v : Expr}
def firstCmd (c : Cmd) := Cmd.add .i .ptr ⋉ .branch c zero
def nextCmd (c : Cmd) := (.add .size .ptr ⋉ .bump ⋉ .add .i .ptr) ⋉ .branch c zero
def incRow := Cmd.add .size .ptr ⋉ .bump
def jump := incRow ⋉ incRow ⋉ scale .p ⋉ .add .p .ptr ⋉ .add .i .ptr
def tagCmd (c : Cmd) := jump ⋉ .branch c zero
def jumpCost (n m : ℕ) :=
  let z := addCost n+1+1
  z+(z+(scaleTime n m+(addCost m+addCost n+1)+1)+1)+1
def tagTime (n r k : ℕ) :=
  let j := n+1+(n+1)+(r*2*(n+1)+n)
  jumpCost n (r*2)+(j+1+(j+1)+(k+1)+1)+1

theorem selector (h : Ready n a) (hg : e.grid = grid C U X)
    (i : Fin n) (hi : a .i = i.val) (z : Bool) (ha : Builds a e w c k v)
    (hb : Builds a e w zero k (.lit 0)) :
    Builds a e w (if z then nextCmd c else firstCmd c) (testTime n k)
      (if mark (if z then U else X) i then v else .lit 0) := by
  have t := plus a .i (by decide)
  rw [hi] at t
  cases z with
  | false =>
    have y := first C U X i
    rw [← hg] at y
    exact bitT h t y (by omega) (by unfold addCost; omega) ha hb
  | true =>
    have p := (plus a .size (by decide)).seq ((bump a).seq t)
    rw [h.hn,← add_assoc n 1 i.val] at p
    have y := second C U X i
    rw [← hg] at y
    exact bitT h p y (by omega) (by unfold addCost; omega) ha hb

theorem readTag (h : Ready n a) (hg : e.grid = grid C U X)
    (i : Fin n) (hi : a .i = i.val) (j : ℕ) (hj : j < (indices r).length) (hp : a .p = j)
    (ha : Builds a e w c k v) (hb : Builds a e w zero k (.lit 0)) :
    Builds a e w (tagCmd c) (tagTime n r k)
      (if tag C (indices r)[j] i then v else .lit 0) := by
  intro s
  have z := (plus a .size (by decide)).seq (bump a)
  have f := (z.seq (z.seq ((scaled a .p (by decide) (by decide) h.ht).seq
    ((plus a .p (by decide)).seq (plus a .i (by decide)))))) e s 0
  rw [h.hn,hp,hi,zero_add,show put a .ptr 0 = a by rw [← h.hp]; exact Function.update_eq_self _ _,
    show n+1+(n+1+(j*n+(j+i.val))) = (n+1)+(n+1)+(j*(n+1)+i.val) by ring] at f
  obtain ⟨l,t,m,u⟩ := (third C U X j hj i).prefix
  have y := branchT a e s h.hp (hg.trans m) c zero (k := k)
    (s' := Program.code w (if tag C (indices r)[j] i then v else .lit 0) ++ s)
    (by cases tag C (indices r)[j] i; exact hb s; exact ha s)
  rw [u] at y
  have hjr : j < r*2 := by simpa using hj
  apply (f.seq y).mono
  unfold tagTime jumpCost scaleTime loopTime addCost
  dsimp only
  gcongr <;> omega
end GraphRegularity.Gate.Key
