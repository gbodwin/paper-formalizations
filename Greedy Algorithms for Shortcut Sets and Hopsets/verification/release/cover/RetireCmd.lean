import SeedCmd
namespace ShortcutRAM.Components
variable {G : Net} {V : List ℕ} {f : Labels} {p q : Book} {x y z i j : ℕ} {xs ys : List ℕ}
variable {c : Config} {m t : Mem} {es ds : List Edge} {n k a b l : ℕ} {rev : Bool}
open Cmd E
variable {M : Pic} {u : State} {h k' : ℕ}

def Pic.retire (M : Pic) (rev : Bool) (x : ℕ) :=
  if rev then {M with r2:=M.r2-1}
  else {M with r2:=M.r2-1,r4:=M.r4+1,b9:=modifyAt M.b9 (M.r4+1) x}

theorem retire_cmd (U : pic m=M) (L : Limits c rev M) (ne : M.r2≠0)
    (hx : x<c.n) (e7 : rd m 0 7=x) (e6 : rd m 0 6=0)
    (lo : rev=false → M.r4≤2*c.n) :
    pic (act c (decideArc rev) m) = M.retire rev x := by
  have dep := L.depth
  have a := small_word c (v:=M.r2) (by omega)
  have b := small_word c (v:=M.r2-1) (by omega)
  have vx := small_word c (v:=x) (by omega)
  cases rev
  · have h := lo rfl
    have d := small_word c (v:=M.r4) (by omega)
    have e := small_word c (v:=M.r4+1) (by omega)
    wire [decideArc,retire,U,Pic.retire,esub,e6,e7,a,b,vx,d,e]
  have lt := (L.last rfl ne).1
  have v := small_word c (v:=M.r10) (by omega)
  wire [decideArc,retire,U,Pic.retire,esub,e6,a,b,v]

theorem Layout.retire (h : Layout rev k M u) (eq : u.log.live=x::xs) :
    Layout rev k (M.retire rev x) (retireAt u x xs) := by
  have height := h.height
  rw [eq,List.length_cons] at height
  have stack := h.stack
  rw [eq] at stack
  have d : M.r2-1=xs.length := by omega
  have seen (y) : M.marks rev y = if y ∈ (u.log.pop x xs).seen then 1 else 0 := by
    simp only [(pop_perm eq).mem_iff,h.seen]
  cases rev
  · obtain ⟨a,b,l,t⟩ := h.forward rfl
    have g := t.snoc (x:=x)
    rw [←l] at g
    exact ⟨h.number,d,stack.view.2,seen,h.graph,fun _ => ⟨a,b,congrArg Nat.succ l,g⟩,
      fun e => by contradiction⟩
  obtain ⟨a,b,v⟩ := h.backward rfl
  exact ⟨h.number,d,stack.view.2,seen,h.graph,fun e => by contradiction,
    fun _ => ⟨a,b,⟨fun _ => v.root (by rw [eq];simp),v.owner,v.tip,v.out⟩⟩⟩

end ShortcutRAM.Components
