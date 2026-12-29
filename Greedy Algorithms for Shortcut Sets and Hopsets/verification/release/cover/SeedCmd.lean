import Branches
namespace ShortcutRAM.Components
variable {G : Net} {V : List ℕ} {f : Labels} {p q : Book} {x y z i j : ℕ} {xs ys : List ℕ}
variable {c : Config} {m t : Mem} {es ds : List Edge} {n k a b l : ℕ} {rev : Bool}
open Cmd E
variable {M : Pic} {u : State} {h k' : ℕ}

theorem idle_cmd (U : pic m=M) (h : Layout rev k M u) (le : k≤c.n) (nil : u.seeds=[]) :
    pic (act c (nextSeed rev) m)=M := by
  cases rev with
  | false =>
    have a := h.forward rfl |>.1
    rw [nil,List.length_nil,add_zero] at a
    have d := small_word c (v:=k) (by omega)
    have v := small_word c (v:=2*k) (by omega)
    wire [nextSeed,number,U,h.number,a,d,v,Nat.lt_irrefl]
  | true =>
    have a := (h.backward rfl).1
    rw [nil,List.length_nil] at a
    wire [nextSeed,U,a]

theorem incr3 (e : pic m=M) (h : word c M.r3=M.r3) (k : word c (M.r3+1)=M.r3+1) :
    pic (act c (up 3) m)={M with r3:=M.r3+1} := by wire [e,h,k]

theorem esub (c : Config) (m : Mem) (a b : E) : (a-b).eval c m=word c (a.eval c m-b.eval c m) := rfl

theorem decr4 (e : pic m=M) (h : word c M.r4=M.r4) (k : word c (M.r4-1)=M.r4-1) :
    pic (act c (put 4 (r 4-1)) m)={M with r4:=M.r4-1} := by wire [e,h,k,esub]

theorem seed_cmd (U : pic m=M) (h : Layout rev k M u) (le : k≤c.n)
    (lim : Limits c rev M) (z : u.seeds=x::xs) (hx : x<c.n) (lo : u.seeds.length≤2*k) :
    Layout rev k (pic (act c (nextSeed rev) m)) (seedAt u x xs) := by
  have post := h.visit x
  have wx := small_word c (v:=x) (by omega)
  cases rev with
  | false =>
    obtain ⟨a,s,_⟩ := h.forward rfl
    rw [z,List.length_cons] at a
    rw [z] at s
    have head := s.split.1
    have kw := small_word c (v:=k) (by omega)
    have k2 := small_word c (v:=2*k) (by omega)
    have wa := small_word c (v:=M.r3) (by omega)
    have wh := small_word c (v:=3+M.r3) (by omega)
    have lt : M.r3 < 2*k := by omega
    have go : (r 3 <ₛ 2*number).eval c m=1 := by wire [U,wa,number,h.number,kw,k2,lt]
    have get : (atWord 1 (3+r 3)).eval c m=x := by wire [U,wa,wh,head,wx]
    have effect := enter_exact U lim get hx
    obtain ⟨eq,span,past,stack⟩ := post.forward rfl
    dsimp only at eq span
    rw [z,List.length_cons] at eq
    rw [z] at span
    have r3 := small_word c (v:=(M.visit false x).r3) (by omega)
    have suc := small_word c (v:=(M.visit false x).r3+1) (by omega)
    simp only [nextSeed,Bool.false_eq_true,ite_false]
    rw [guard_act,go,ite_eq_right (by decide : ¬(1:ℕ)=0),seq_act]
    rw [incr3 effect r3 suc]
    refine ⟨post.number,post.height,post.stack,post.seen,post.graph,
      fun _ => ⟨?_,?_,past,stack⟩,fun e => by contradiction⟩
    · dsimp only [seedAt];omega
    have tail := span.split.2
    rw [Nat.add_assoc] at tail;exact tail
  | true =>
    obtain ⟨a,s,_⟩ := h.backward rfl
    rw [z,List.length_cons] at a lo
    rw [z] at s
    have top := s.view.1
    have wa := small_word c (v:=M.r4) (by omega)
    have get : (atWord 9 (r 4)).eval c m=x := by
      change word c ((pic m).b9 (word c (pic m).r4))=x
      rw [U,wa,a,top,wx]
    have effect := enter_exact U lim get hx
    obtain ⟨eq,stk,rv⟩ := post.backward rfl
    dsimp only at eq stk
    rw [z,List.length_cons] at eq
    rw [z] at stk
    have r4 := small_word c (v:=(M.visit true x).r4) (by omega)
    have sub := small_word c (v:=(M.visit true x).r4-1) (by omega)
    have go : (r 4).eval c m≠0 := by change word c (pic m).r4≠0;rw [U,wa];omega
    simp only [nextSeed,ite_true]
    rw [guard_act,ite_eq_right go,seq_act,decr4 effect r4 sub]
    exact ⟨post.number,post.height,post.stack,post.seen,post.graph,fun e => by contradiction,
      fun _ => ⟨by dsimp only [seedAt];omega,stk.view.2,⟨rv.root,rv.owner,rv.tip,rv.out⟩⟩⟩

end ShortcutRAM.Components
