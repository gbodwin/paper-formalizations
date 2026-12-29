import NeighborCmd
namespace ShortcutRAM.Components
variable {G : Net} {V : List ℕ} {f : Labels} {p q : Book} {x y z i j : ℕ} {xs ys : List ℕ}
variable {c : Config} {m t : Mem} {es ds : List Edge} {n k a b l : ℕ} {rev : Bool}
open Cmd E
variable {M : Pic} {u : State} {h k' : ℕ}

structure Domain (c : Config) (V : List ℕ) (k : ℕ) : Prop where
  arity : k≤c.n
  cap : V.length≤2*k
  label : ∀ a ∈ V, a<c.n

def Drained (u : State) := u.log.live=[] ∧ u.seeds=[]

structure ActiveRun (rev : Bool) (k : ℕ) (G : Net) (V : List ℕ) (f : Labels) (M : Pic) (u : State) : Prop where
  good : Good V G f u
  lay : Layout rev k M u
  seed : u.seeds.length≤2*k

theorem ActiveRun.step_once (h : ActiveRun rev k G V f M u) (d : Domain c V k) (U : pic m=M) :
    ∃ v, ActiveRun rev k G V f (pic (act c (step rev) m)) v ∧
      ((u=v ∧ Drained u) ∨ (¬Drained u ∧ weight V v < weight V u)) := by
  have b := h.good.run.bounds
  have le : V.length ≤ 2*c.n := by have := d.cap;have := d.arity;omega
  have L := h.lay.limits b le d.label
  have ht := h.lay.height
  cases e : u.log.live with
  | nil =>
    rw [e,List.length_nil] at ht
    obtain ⟨t,u0,z⟩ := empty_step (c:=c) U ht rev
    rw [z]
    cases q : u.seeds with
    | nil =>
      rw [idle_cmd u0 h.lay d.arity q]
      exact ⟨u,h,Or.inl ⟨rfl,e,q⟩⟩
    | cons x xs =>
      obtain ⟨good,fee⟩ := h.good.seed e q
      have val := d.label x (h.good.sub (by rw [q];simp))
      have bound := h.seed
      rw [q,List.length_cons] at bound
      exact ⟨_,⟨good,seed_cmd u0 h.lay d.arity L q val h.seed,by dsimp [seedAt];omega⟩,Or.inr ⟨fun r => List.cons_ne_nil _ _ (q.symm.trans r.2),fee⟩⟩
  | cons x xs =>
    have stk := h.lay.stack
    rw [e] at stk
    rw [e,List.length_cons] at ht
    have ne : M.r2≠0 := by omega
    have top : M.b8 M.r2=x := by rw [ht];exact stk.view.1
    have val := d.label x (b.sub (List.mem_append_left _ (by rw [e];simp)))
    have ar := h.lay.graph x
    obtain ⟨t,u0,a7,a6,q⟩ := live_step (c:=c) U L.depth ne top val (rev:=rev) rfl
      (ar.bound.trans d.arity)
    rw [q]
    cases z : u.adj x with
    | nil =>
      obtain ⟨good,fee⟩ := h.good.retire e z
      rw [z] at ar
      rw [ar.endEq] at a6
      have low (a : rev=false) : M.r4 ≤ 2*c.n := by
        rw [(h.lay.forward a).2.2.1];exact (bounds_size b le).2.1
      rw [retire_cmd u0 L ne val a7 a6 low]
      exact ⟨_,⟨good,h.lay.retire e,h.seed⟩,Or.inr ⟨fun r => List.cons_ne_nil _ _ (e.symm.trans r.1),fee⟩⟩
    | cons y ys =>
      obtain ⟨good,fee⟩ := h.good.edge e z
      have yval := d.label _ (h.good.tgt x y (h.good.arcs x y (by rw [z];simp)))
      obtain ⟨pos,hi,target,tail,links⟩ := h.lay.graph.drop z
      rw [advance_cmd u0 L val yval a7 a6 pos (hi.trans d.arity) target (tail.trans d.arity)]
      exact ⟨_,⟨good,(h.lay.shift x links).visit y,h.seed⟩,Or.inr ⟨fun r => List.cons_ne_nil _ _ (e.symm.trans r.1),fee⟩⟩

theorem drain (h : ActiveRun rev k G V f (pic m) u) (d : Domain c V k)
    (fee : weight V u ≤ 5*k) :
    ∃ v, ActiveRun rev k G V f (pic (act c (walk rev) m)) v ∧ Drained v := by
  let I (i : ℕ) (t : Mem) := ∃ v, ActiveRun rev k G V f (pic t) v ∧
    (Drained v ∨ weight V v + i ≤ 5*k)
  have num := number_eval h.lay.number d.arity
  have ar := d.arity
  have ev : (5*number).eval c m=5*k := by
    change word c (5*number.eval c m)=_
    rw [num,small_word c (by omega)]
  have pf : I (5*k) (act c (walk rev) m) := by
    apply loopIn 9 5 ev (by omega) (fun _ => step rev) I ⟨u,h,Or.inr fee⟩
    rintro i hi t ⟨v,g,cost⟩
    obtain ⟨w,p,r⟩ := g.step_once d (reg9 c t i)
    refine ⟨w,p,?_⟩
    rcases r with ⟨rfl,done⟩|⟨notDone,lt⟩
    · exact Or.inl done
    rcases cost with done|ok
    · contradiction
    exact Or.inr (by omega)
  obtain ⟨v,g,cost⟩ := pf
  refine ⟨v,g,cost.elim id (fun h => ?_)⟩
  have le := g.good.run.bounds.uniq.length_le_of_subset g.good.run.bounds.sub
  rw [Book.seen,List.length_append] at le
  unfold weight at h
  exact ⟨List.eq_nil_of_length_eq_zero (by omega),List.eq_nil_of_length_eq_zero (by omega)⟩

end ShortcutRAM.Components
