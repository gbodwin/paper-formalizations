import Strands
namespace ShortcutRAM.Components
variable {G : Net} {V : List ℕ} {f : Labels} {p q : Book} {x y z i j : ℕ} {xs ys : List ℕ}
variable {c : Config} {m t : Mem} {es ds : List Edge} {n k a b l : ℕ} {rev : Bool}
open Cmd E
variable {M : Pic} {u : State} {h k' : ℕ}

def insertBody (i : E) :=
  let j := i+1
  let u := fromAt j
  let v := toAt j
  store 3 j (atWord 4 u) >>ₛ store 4 u j >>ₛ
  store 5 j (atWord 6 v) >>ₛ store 6 v j

def install (M : Pic) (j x y : ℕ) :=
  {M with b3:=modifyAt M.b3 j (M.b4 x),b4:=modifyAt M.b4 x j,b5:=modifyAt M.b5 j (M.b6 y),b6:=modifyAt M.b6 y j}

theorem install_exact (U : pic m=M) (hi : i<c.n)
    (sx : M.b1 (2*(i+1)+1)=x) (sy : M.b1 (2*(i+1)+2)=y)
    (hx : x<c.n) (hy : y<c.n) (u : M.b4 x≤i) (v : M.b6 y≤i) :
    pic (act c (insertBody (r 9)) (wr c m 0 9 i))=install M (i+1) x y := by
  have a := small_word c (v:=i) (by omega)
  have b := small_word c (v:=i+1) (by omega)
  have d := small_word c (v:=2*(i+1)) (by omega)
  have e := small_word c (v:=2*(i+1)+1) (by omega)
  have f := small_word c (v:=2*(i+1)+2) (by omega)
  have g := small_word c (v:=x) (by omega)
  have h := small_word c (v:=y) (by omega)
  have l := small_word c (v:=M.b4 x) (by omega)
  have r0 := small_word c (v:=M.b6 y) (by omega)
  unfold insertBody fromAt toAt
  wire [U,a,b,d,e,f,g,h,l,r0,sx,sy,install]

end ShortcutRAM.Components
