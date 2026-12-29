import RetireCmd
namespace ShortcutRAM.Components
variable {G : Net} {V : List ℕ} {f : Labels} {p q : Book} {x y z i j : ℕ} {xs ys : List ℕ}
variable {c : Config} {m t : Mem} {es ds : List Edge} {n k a b l : ℕ} {rev : Bool}
open Cmd E
variable {M : Pic} {u : State} {h k' : ℕ}

def Pic.shift (M : Pic) (rev : Bool) (x j : ℕ) :=
  if rev then {M with b6:=modifyAt M.b6 x (M.b5 j)}
  else {M with b4:=modifyAt M.b4 x (M.b3 j)}

theorem Limits.shift (L : Limits c rev M) (x j : ℕ) : Limits c rev (M.shift rev x j) := by
  cases rev <;> exact ⟨L.depth,L.marks,L.count,L.last⟩

theorem advance_cmd (U : pic m=M) (L : Limits c rev M) (hx : x<c.n) (hy : y<c.n)
    (e7 : rd m 0 7=x) (e6 : rd m 0 6=j) (pos : 0<j) (hj : j≤c.n)
    (target : M.b1 (2*j+side rev)=y) (next : M.next rev j≤c.n) :
    pic (act c (decideArc rev) m)=(M.shift rev x j).visit rev y := by
  have wx := small_word c (v:=x) (by omega)
  have wy := small_word c (v:=y) (by omega)
  have wj := small_word c (v:=j) (by omega)
  have double := small_word c (v:=2*j) (by omega)
  have wa := small_word c (v:=2*j+1) (by omega)
  have wb := small_word c (v:=2*j+2) (by omega)
  have wn := small_word c (v:=M.next rev j) (by omega)
  have ne := Nat.ne_of_gt pos
  have eq : (r 6 =ₛ 0).eval c m=0 := by wire [e6,wj,ne]
  have ev : (r 6).eval c m=j := by wire [e6,wj]
  rw [decideArc,seq_act,guard_act c _ _ m,eq,ite_eq_left rfl,guard_act,ev,ite_eq_right ne,
    advance,seq_act]
  apply enter_exact _ (L.shift x j) _ hy
  · cases rev
    · change word c (M.b3 j)=M.b3 j at wn
      wire [U,e7,e6,wx,wj,wn,Pic.shift]
    change word c (M.b5 j)=M.b5 j at wn
    wire [U,e7,e6,wx,wj,wn,Pic.shift]
  cases rev
  · change M.b1 (2*j+2)=y at target
    wire [toAt,U,e6,wj,double,wb,target,wy]
  change M.b1 (2*j+1)=y at target
  wire [fromAt,U,e6,wj,double,wa,target,wy]

theorem Layout.shift (h : Layout rev k M u) (x : ℕ)
    (links : Links rev M.b1 (M.next rev) (modifyAt (M.front rev) x (M.next rev j)) k
      (modifyAt u.adj x ys)) :
    Layout rev k (M.shift rev x j) {u with adj:=modifyAt u.adj x ys} := by
  cases rev
  · exact ⟨h.number,h.height,h.stack,h.seen,links,h.forward,fun e => by contradiction⟩
  obtain ⟨a,b,v⟩ := h.backward rfl
  exact ⟨h.number,h.height,h.stack,h.seen,links,fun e => by contradiction,
    fun _ => ⟨a,b,⟨v.root,v.owner,v.tip,v.out⟩⟩⟩

end ShortcutRAM.Components
