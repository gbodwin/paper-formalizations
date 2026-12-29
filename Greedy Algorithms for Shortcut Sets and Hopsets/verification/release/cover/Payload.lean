import Snap
namespace ShortcutRAM.Components
variable {G : Net} {V : List ℕ} {f : Labels} {p q : Book} {x y z i j : ℕ} {xs ys : List ℕ}
variable {c : Config} {m t : Mem} {es ds : List Edge} {n k a b l : ℕ} {rev : Bool}
open Cmd E
variable {M : Pic} {u : State} {h k' : ℕ}

def Pic.emit (M : Pic) (a b : ℕ) :=
  {M with r8:=M.r8+1, b13:=modifyAt (modifyAt M.b13 (3+2*M.r8) a) (4+2*M.r8) b}

theorem emit_calc {A B : E} (U : pic m=M) (l : M.r8 ≤ 3*c.n)
    (x : A.eval c m=a) (y : B.eval c (wr c m 13 (3+2*M.r8) a)=b)
    (ha : a<c.n) (hb : b<c.n) :
    pic (act c (linkEdge A B) m)=M.emit a b := by
  have double : word c (2*M.r8)=2*M.r8 := small_word _ (by omega)
  have lo : word c (3+2*M.r8)=3+2*M.r8 := small_word _ (by omega)
  have hi : word c (4+2*M.r8)=4+2*M.r8 := small_word _ (by omega)
  have one : word c (M.r8+1)=M.r8+1 := small_word _ (by omega)
  have count : word c M.r8=M.r8 := small_word _ (by omega)
  have va : word c a=a := small_word _ (by omega)
  have vb : word c b=b := small_word _ (by omega)
  unfold linkEdge
  wire [U,x,y,double,lo,hi,one,count,va,vb,Pic.emit]

end ShortcutRAM.Components
