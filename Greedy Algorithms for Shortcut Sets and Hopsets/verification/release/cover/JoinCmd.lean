import BothTrees
namespace ShortcutRAM.Components
variable {G : Net} {V : List ℕ} {f : Labels} {p q : Book} {x y z i j : ℕ} {xs ys : List ℕ}
variable {c : Config} {m t : Mem} {es ds : List Edge} {n k a b l : ℕ} {rev : Bool}
open Cmd E
variable {M : Pic} {u : State} {h k' : ℕ}

def joinBody (i : E) :=
  let u := fromAt (i+1)
  let v := toAt (i+1)
  guard ((leader u =ₛ leader v) =ₛ 0) (linkEdge (lastOf u) (leader v))

theorem join_cmd (U : pic m=M) (hi : i<c.n)
    (sx : M.b1 (2*(i+1)+1)=x) (sy : M.b1 (2*(i+1)+2)=y)
    (hx : x<c.n) (hy : y<c.n)
    (lx : M.b10 x<c.n) (ly : M.b10 y<c.n) (endx : M.b11 (M.b10 x)<c.n)
    (out : M.r8 ≤ 3*c.n) :
    pic (act c (joinBody (r 9)) (wr c m 0 9 i)) =
      if M.b10 x=M.b10 y then M else M.emit (M.b11 (M.b10 x)) (M.b10 y) := by
  have a := small_word c (v:=i) (by omega)
  have b := small_word c (v:=i+1) (by omega)
  have d := small_word c (v:=2*(i+1)) (by omega)
  have e := small_word c (v:=2*(i+1)+1) (by omega)
  have f := small_word c (v:=2*(i+1)+2) (by omega)
  have g := small_word c (v:=x) (by omega)
  have h := small_word c (v:=y) (by omega)
  have u := small_word c (v:=M.b10 x) (by omega)
  have v := small_word c (v:=M.b10 y) (by omega)
  have zl := small_word c (v:=M.b11 (M.b10 x)) (by omega)
  let t := wr c m 0 9 i
  let A := leader (fromAt (r 9+1))
  let B := leader (toAt (r 9+1))
  have test : ((A =ₛ B) =ₛ 0).eval c t = if M.b10 x=M.b10 y then 0 else 1 := by
    by_cases eq : M.b10 x=M.b10 y <;> unfold A B t <;>
      wire [leader,fromAt,toAt,U,a,b,d,e,f,sx,sy,g,h,u,v,eq]
  unfold joinBody
  rw [guard_act,test];split
  · rw [ite_eq_left rfl,reg9,U]
  rw [ite_eq_right (by decide : ¬(1:ℕ)=0)]
  apply emit_calc ((reg9 c m i).trans U) out _ _ endx ly
  · wire [lastOf,leader,fromAt,U,a,b,d,e,sx,g,u,zl]
  wire [leader,toAt,U,a,b,d,f,sy,h,v]

theorem assembled_size (b : Bounds (flatList es) p) (le : ds.length≤es.length) :
    (assembled p ds).length ≤ 3*es.length := by
  have ct := b.count.trans (b.uniq.length_le_of_subset b.sub)
  rw [flat_length] at ct
  have growth (l : List Edge) : (l.flatMap (arcFor p)).length ≤ l.length := by
    induction l with
    | nil => rfl
    | cons e tail ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      have z : (arcFor p e).length ≤ 1 := by unfold arcFor;split <;> simp
      omega
  rw [assembled,List.length_append];have := growth ds;omega

end ShortcutRAM.Components
