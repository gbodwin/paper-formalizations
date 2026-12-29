import Initial
namespace ShortcutRAM.Components
variable {G : Net} {V : List ℕ} {f : Labels} {p q : Book} {x y z i j : ℕ} {xs ys : List ℕ}
variable {c : Config} {m t : Mem} {es ds : List Edge} {n k a b l : ℕ} {rev : Bool}
open Cmd E
variable {M : Pic} {u : State} {h k' : ℕ}

def Pic.marks (M : Pic) (rev : Bool) := if rev then M.b12 else M.b7
def Pic.front (M : Pic) (rev : Bool) := if rev then M.b6 else M.b4
def Pic.next (M : Pic) (rev : Bool) := if rev then M.b5 else M.b3

structure ReverseView (M : Pic) (p : Book) : Prop where
  root : p.live≠[] → M.r10=p.cur
  owner : M.b10=p.owner
  tip : M.b11=p.tip
  out : Wrote M p.edges

structure Layout (rev : Bool) (k : ℕ) (M : Pic) (u : State) : Prop where
  number : M.b1 2=k
  height : M.r2=u.log.live.length
  stack : Stack M.b8 u.log.live
  seen : ∀ x, M.marks rev x = if x ∈ u.log.seen then 1 else 0
  graph : Links rev M.b1 (M.next rev) (M.front rev) k u.adj
  forward : rev=false → M.r3+u.seeds.length=2*k ∧ Span M.b1 (3+M.r3) u.seeds ∧
    M.r4=u.log.past.length ∧ Stack M.b9 u.log.past
  backward : rev=true → M.r4=u.seeds.length ∧ Stack M.b9 u.seeds ∧ ReverseView M u.log

def Pic.grow (M : Pic) (rev : Bool) (x : ℕ) :=
  let base := {M with r2:=M.r2+1,b8:=modifyAt M.b8 (M.r2+1) x}
  if rev then
    let a := if M.r2=0 then x else M.r10
    let out := if M.r2=0 then base else base.emit (M.b11 M.r10) x
    {out with r10:=a,b12:=modifyAt M.b12 x 1,b10:=modifyAt M.b10 x a,b11:=modifyAt M.b11 a x}
  else {base with r10:=0,b7:=modifyAt M.b7 x 1}

def Pic.visit (M : Pic) (rev : Bool) (x : ℕ) :=
  if M.marks rev x=0 then M.grow rev x else M

theorem ReverseView.grow (h : ReverseView M p) (eq : M.r2=p.live.length) (x : ℕ) :
    ReverseView (M.grow true x) (p.push x) := by
  have root : (if M.r2=0 then x else M.r10)=p.root x := by
    by_cases nil : p.live=[]
    · simp [Book.root,eq,nil]
    simp [Book.root,eq,nil,h.root nil]
  have vo := h.out.emit (a:=p.tip p.cur) (b:=x)
  by_cases nil : p.live=[]
  · have z : M.r2=0 := by rw [eq,nil];rfl
    simp only [Pic.grow,ite_true,z,Book.push,Book.root,nil,h.owner,h.tip]
    exact ⟨fun _ => rfl,rfl,rfl,h.out⟩
  have ne : M.r2≠0 := by simpa [eq]
  simp only [Pic.grow,ite_true,ite_eq_right ne,Book.push,Book.root,ite_eq_right nil,
    h.owner,h.tip,h.root nil]
  exact ⟨fun _ => rfl,rfl,rfl,vo⟩

theorem Layout.visit (h : Layout rev k M u) (x : ℕ) :
    Layout rev k (M.visit rev x) {u with log:=u.log.visit x} := by
  by_cases old : x∈u.log.seen
  · simpa [Pic.visit,h.seen,old,Book.visit] using h
  simp only [Pic.visit,h.seen,ite_eq_right old,ite_true,Book.visit]
  have seen (y) : modifyAt (M.marks rev) x 1 y =
      if y∈(u.log.push x).seen then 1 else 0 := by
    by_cases eq : x=y
    · subst y;simp [modifyAt]
    simp [modifyAt,eq,Ne.symm eq,h.seen]
  have stk := h.stack.snoc (x:=x)
  rw [←h.height] at stk
  cases rev with
  | false =>
    exact ⟨h.number,congrArg Nat.succ h.height,stk,seen,h.graph,fun _ => h.forward rfl,
      fun e => by contradiction⟩
  | true =>
    obtain ⟨a,b,v⟩ := h.backward rfl
    have g := v.grow h.height x
    refine ⟨?_,?_,?_,?_,?_,fun e => by contradiction,fun _ => ⟨?_,?_,g⟩⟩ <;>
      simp only [Pic.grow,ite_true] <;> split <;>
      first | exact h.number | exact congrArg Nat.succ h.height | exact stk | exact seen |
        exact h.graph | exact a | exact b

end ShortcutRAM.Components
