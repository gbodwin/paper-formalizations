import Picture
namespace ShortcutRAM.Components
variable {G : Net} {V : List ℕ} {f : Labels} {p q : Book} {x y z i j : ℕ} {xs ys : List ℕ}
variable {c : Config} {m t : Mem} {es ds : List Edge} {n k a b l : ℕ} {rev : Bool}
open Cmd E
variable {M : Pic} {u : State} {h k' : ℕ}

theorem bget1 (m : Mem) (i : ℕ) : rd m 1 i = (pic m).b1 i := rfl
theorem bget3 (m : Mem) (i : ℕ) : rd m 3 i = (pic m).b3 i := rfl
theorem bget4 (m : Mem) (i : ℕ) : rd m 4 i = (pic m).b4 i := rfl
theorem bget5 (m : Mem) (i : ℕ) : rd m 5 i = (pic m).b5 i := rfl
theorem bget6 (m : Mem) (i : ℕ) : rd m 6 i = (pic m).b6 i := rfl
theorem bget7 (m : Mem) (i : ℕ) : rd m 7 i = (pic m).b7 i := rfl
theorem bget8 (m : Mem) (i : ℕ) : rd m 8 i = (pic m).b8 i := rfl
theorem bget9 (m : Mem) (i : ℕ) : rd m 9 i = (pic m).b9 i := rfl
theorem bget10 (m : Mem) (i : ℕ) : rd m 10 i = (pic m).b10 i := rfl
theorem bget11 (m : Mem) (i : ℕ) : rd m 11 i = (pic m).b11 i := rfl
theorem bget12 (m : Mem) (i : ℕ) : rd m 12 i = (pic m).b12 i := rfl
theorem bget13 (m : Mem) (i : ℕ) : rd m 13 i = (pic m).b13 i := rfl
theorem rget2 (m : Mem) : rd m 0 2 = (pic m).r2 := rfl
theorem rget3 (m : Mem) : rd m 0 3 = (pic m).r3 := rfl
theorem rget4 (m : Mem) : rd m 0 4 = (pic m).r4 := rfl
theorem rget8 (m : Mem) : rd m 0 8 = (pic m).r8 := rfl
theorem rget10 (m : Mem) : rd m 0 10 = (pic m).r10 := rfl
theorem lit0 (c : Config) : word c 0 = 0 := rfl
theorem lit1 (c : Config) : word c 1 = 1 := rfl
theorem lit2 (c : Config) : word c 2 = 2 := rfl
theorem lit3 (c : Config) : word c 3 = 3 := rfl
theorem lit4 (c : Config) : word c 4 = 4 := rfl
theorem lit5 (c : Config) : word c 5 = 5 := rfl
theorem lit6 (c : Config) : word c 6 = 6 := rfl
theorem lit7 (c : Config) : word c 7 = 7 := rfl
theorem lit8 (c : Config) : word c 8 = 8 := rfl
theorem lit9 (c : Config) : word c 9 = 9 := rfl
theorem lit10 (c : Config) : word c 10 = 10 := rfl
theorem lit11 (c : Config) : word c 11 = 11 := rfl
theorem lit12 (c : Config) : word c 12 = 12 := rfl
theorem lit13 (c : Config) : word c 13 = 13 := rfl

macro "wire" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic|
      simp (config:={decide:=true}) only [seq_act,guard_act,store_act,put,up,r,E.eval,
        Op.apply,ite_true,ite_false,decide_true,decide_false,true_and,false_and,
        lit0,lit1,lit3,lit4,lit5,lit6,lit7,lit8,lit9,lit10,lit11,lit12,lit13,lit2,bget1,bget3,bget4,bget5,bget6,bget7,bget8,bget9,bget10,bget11,bget12,bget13,rget2,rget3,rget4,rget8,rget10,
        reg2,reg3,reg4,reg5,reg6,reg7,reg8,reg9,reg10,reg11,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,
        read_write,$hs,*])

theorem loopIn (reg f : ℕ) {e : E} (ev : e.eval c m=k) (ok : k ≤ f*(c.n+1)) (body : E → Cmd)
    (P : ℕ → Mem → Prop) (init : P 0 m)
    (next : ∀ i<k, ∀ t, P i t → P (i+1) (act c (body (r reg)) (wr c t 0 reg i))) :
    P k (act c (doFor reg f e body) m) := by
  let T := times c reg ((body (r reg)).run c) m
  have h (i) (hi : i≤k) : P i (T i).1 := by
    induction i with
    | zero => exact init
    | succ j ih => exact next j hi _ (ih (by omega))
  simp only [act,doFor,Cmd.run,ev,Nat.min_eq_right ok]
  exact h k le_rfl

end ShortcutRAM.Components
