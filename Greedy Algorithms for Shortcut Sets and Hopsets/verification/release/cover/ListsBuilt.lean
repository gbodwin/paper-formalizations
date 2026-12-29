import Install
namespace ShortcutRAM.Components
variable {G : Net} {V : List ℕ} {f : Labels} {p q : Book} {x y z i j : ℕ} {xs ys : List ℕ}
variable {c : Config} {m t : Mem} {es ds : List Edge} {n k a b l : ℕ} {rev : Bool}
open Cmd E
variable {M : Pic} {u : State} {h k' : ℕ}

theorem byRecords (le : es.length≤c.n) (h : (pic m).b1 2=es.length)
    (body : E → Cmd) (P : List Edge → Pic → Prop) (init : P [] (pic m))
    (next : ∀ ds tail x y, es=ds++(x,y)::tail → ∀ t, P ds (pic t) →
      P (ds++[(x,y)]) (pic (act c (body (r 9)) (wr c t 0 9 ds.length)))) :
    P es (pic (act c (doFor 9 1 number body) m)) := by
  let I (i : ℕ) (t : Mem) := ∃ ds tail, es=ds++tail ∧ ds.length=i ∧ P ds (pic t)
  suffices I es.length (act c (doFor 9 1 number body) m) by
    obtain ⟨d,l,e,eq,a⟩ := this
    have lo := congrArg List.length e
    rw [List.length_append] at lo
    have z := List.eq_nil_of_length_eq_zero (show l.length=0 by omega)
    rw [z,List.append_nil] at e;exact e.symm ▸ a
  apply loopIn 9 1 (number_eval h le) (by omega) body I ⟨[],es,rfl,rfl,init⟩
  rintro i hi t ⟨d,l,e,eq,a⟩
  subst i
  cases l with
  | nil => simp [e] at hi
  | cons xy tail =>
    obtain ⟨x,y⟩ := xy
    exact ⟨_,tail,by rw [List.append_assoc];exact e,by simp,next _ _ x y e t a⟩

structure Blank (M : Pic) : Prop where
  stack : M.r2=0
  seed : M.r3=0
  done : M.r4=0
  count : M.r8=0
  mark : M.b7=(fun _ => 0)
  boss : M.b10=(fun _ => 0)
  tail : M.b11=(fun _ => 0)
  color : M.b12=(fun _ => 0)

structure Ready (n l : ℕ) (es ds : List Edge) (M : Pic) : Prop where
  input : Source n l es M.b1
  zero : Blank M
  forward : ∃ A, Links false M.b1 M.b3 M.b4 ds.length A ∧ Pool (flatList es) (Raw ds) ds.length A
  backward : ∃ A, Links true M.b1 M.b5 M.b6 ds.length A ∧ Pool (flatList es) (flipNet (Raw ds)) ds.length A

theorem build_exact (ok : Valid n es) (hn : n≤c.n) (le : es.length≤c.n)
    (init : Ready n l es [] (pic m)) : Ready n l es es (pic (act c build m)) := by
  apply byRecords le init.input.2.2.1 insertBody (Ready n l es) init
  intro ds tail x y eq t prev
  obtain ⟨A,L,U⟩ := prev.forward
  obtain ⟨B,R,D⟩ := prev.backward
  have xy : (x,y)∈es := by rw [eq];simp
  have z := ok _ xy
  have len : ds.length<c.n := by rw [eq,List.length_append,List.length_cons] at le;omega
  obtain ⟨sx,sy⟩ := prev.input.read eq
  have hx := (L x).bound
  have hy := (R y).bound
  rw [install_exact rfl len sx sy (Nat.lt_of_lt_of_le z.1 hn) (Nat.lt_of_lt_of_le z.2 hn) hx hy]
  have f : Raw (ds++[(x,y)])=extendGraph (Raw ds) x y := by
    funext i j;apply propext;simp [Raw,extendGraph]
  have b : flipNet (Raw (ds++[(x,y)]))=extendGraph (flipNet (Raw ds)) y x := by
    funext i j;apply propext;simp [Raw,extendGraph,flipNet,and_comm]
  have base := prev.zero
  obtain ⟨u,v⟩ := end_mem xy
  refine ⟨prev.input,⟨base.stack,base.seed,base.done,base.count,base.mark,base.boss,base.tail,base.color⟩,?_,?_⟩
  · rw [f,List.length_append,List.length_singleton]
    exact ⟨_,L.extend sy x,U.extend u y⟩
  rw [b,List.length_append,List.length_singleton]
  exact ⟨_,R.extend sx y,D.extend v x⟩

end ShortcutRAM.Components
