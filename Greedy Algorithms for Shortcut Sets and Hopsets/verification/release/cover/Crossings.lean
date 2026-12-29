import JoinCmd
namespace ShortcutRAM.Components
variable {G : Net} {V : List ℕ} {f : Labels} {p q : Book} {x y z i j : ℕ} {xs ys : List ℕ}
variable {c : Config} {m t : Mem} {es ds : List Edge} {n k a b l : ℕ} {rev : Bool}
open Cmd E
variable {M : Pic} {u : State} {h k' : ℕ}

structure Written (n l : ℕ) (es ds : List Edge) (M : Pic) (p : Book) : Prop where
  src : Source n l es M.b1
  owner : M.b10=p.owner
  tip : M.b11=p.tip
  out : Wrote M (assembled p ds)

theorem joins (d : Domain c (flatList es) es.length) (h : LinesReady n l es (pic m) p) :
    Written n l es es (pic (act c joinLines m)) p := by
  apply byRecords d.arity h.input.2.2.1 joinBody (fun ds T => Written n l es ds T p)
    ⟨h.input,h.fields.owner,h.fields.tip,by simpa [assembled] using h.fields.out⟩
  intro ds tail x y eq t old
  have xy : (x,y)∈es := by rw [eq];simp
  obtain ⟨mx,my⟩ := end_mem xy
  have seen {v : ℕ} (a : v∈p.seen) := d.label _ (h.bounds.sub a)
  have lx : (pic t).b10 x<c.n := by rw [old.owner];exact seen (h.bounds.owner _ (h.all mx))
  have ly : (pic t).b10 y<c.n := by rw [old.owner];exact seen (h.bounds.owner _ (h.all my))
  have tx : (pic t).b11 ((pic t).b10 x)<c.n := by
    rw [old.owner,old.tip];exact seen (h.bounds.tip _ (h.all mx))
  have len : ds.length<es.length := by rw [eq,List.length_append,List.length_cons];omega
  have ar := d.arity
  have bound : (pic t).r8 ≤ 3*c.n := by
    rw [old.out.1];exact (assembled_size h.bounds len.le).trans (by omega)
  obtain ⟨sx,sy⟩ := old.src.read eq
  rw [join_cmd (M:=pic t) rfl (len.trans_le ar) sx sy (d.label _ mx) (d.label _ my) lx ly tx bound]
  by_cases e : p.owner x=p.owner y
  · rw [ite_eq_left (by rwa [old.owner])]
    exact ⟨old.src,old.owner,old.tip,by simpa [assembled,arcFor,e] using old.out⟩
  rw [ite_eq_right (by rwa [old.owner])]
  refine ⟨old.src,old.owner,old.tip,?_⟩
  have g := old.out.emit (a:=(pic t).b11 ((pic t).b10 x)) (b:=(pic t).b10 y)
  simpa [assembled,arcFor,e,List.append_assoc,old.tip,old.owner] using g

theorem assembled_valid (ok : Valid n es) (b : Bounds (flatList es) p)
    (all : flatList es ⊆ p.seen) : Valid n (assembled p es) := by
  rintro ⟨a,j⟩ h
  rcases join_mem.mp h with e|⟨u,v,g,_,rfl,rfl⟩
  · exact ⟨ok.bound (b.good _ e).1,ok.bound (b.good _ e).2⟩
  obtain ⟨i,k⟩ := end_mem g
  exact ⟨ok.bound (b.sub (b.tip _ (all i))),ok.bound (b.sub (b.owner _ (all k)))⟩

end ShortcutRAM.Components
