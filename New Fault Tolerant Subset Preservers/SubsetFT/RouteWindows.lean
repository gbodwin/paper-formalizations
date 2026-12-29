import SubsetFT.Sampled29
namespace SubsetFT.Draw
open Select Review Reduction
variable {n k : Nat} {s t u v : Fin n} {G : Rel n} {l S : Hit.V n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}

omit [LE A] [Scale A] in
theorem finalVertex {a} (r : route G w t s l a) : (s::l).getLast? = some t := by
  induction l generalizing s a with
  | nil => simp [r.1]
  | cons x l ih =>
    obtain ⟨_,b,q,_⟩ := r
    exact ih q

theorem endSplit (last : l.getLast? = some v) : ∃ m, l = m ++ [v] := by
  induction l with
  | nil => simp at last
  | cons x l ih =>
    cases l with
    | nil => simp at last;exact ⟨[],by simp [last]⟩
    | cons y l =>
      obtain ⟨m,a⟩ := ih last
      exact ⟨x::m,by rw [List.cons_append,← a]⟩

theorem firstPart (lim : k ≤ n) (nd : l.Nodup) (endIn : ∃ t, t ∈ S ∧ l.getLast? = some t) :
    ∃ X : Hit.V n, X.Nodup ∧ k ≤ X.length ∧
      ∀ x, x ∈ X → ∃ y m q, (y ∈ S ∨ y = x) ∧ l = (m ++ [y]) ++ q ∧ m.length < k := by
  by_cases short : l.length < k
  · obtain ⟨t,mem,last⟩ := endIn
    obtain ⟨m,eq⟩ := endSplit last
    rw [eq,List.length_append,List.length_cons,List.length_nil] at short
    exact ⟨List.finRange n,List.nodup_finRange _,by simpa,
      fun _ _ => ⟨t,m,[],.inl mem,by simpa using eq,by omega⟩⟩
  refine ⟨l.take k,nd.sublist (List.take_sublist _ _),by simp;omega,?_⟩
  intro x hx
  obtain ⟨m,q,eq⟩ := List.append_of_mem hx
  have len := congrArg List.length eq
  simp only [List.length_take,List.length_append,List.length_cons] at len
  refine ⟨x,m,q ++ l.drop k,.inr rfl,?_,by omega⟩
  conv => lhs;rw [← List.take_append_drop k l,eq]
  simp

theorem crossing {x y : Fin n} {a b c d : Hit.V n}
    (h : a ++ [u] = c ++ x::b) (g : v::d = l ++ [y] ++ S) :
    Arc x (b ++ l ++ [y]) u v := by
  have last : (x::b).getLast? = some u := by
    have eq := congrArg List.getLast? h
    cases b <;> simp [List.getLast?_append] at eq ⊢ <;> exact eq.symm
  obtain ⟨p,k⟩ := endSplit last
  obtain ⟨q,eq,_⟩ := (List.append_eq_cons_iff.mp g.symm).resolve_left (by simp)
  refine ⟨p,q,?_⟩
  rw [← List.cons_append,← List.cons_append,k,List.append_assoc,eq]
  simp

def Full (G : Rel n) (w : Cost n A) (S : Hit.V n) : Rel n :=
  fun i j => ∃ s t f l, s ∈ S ∧ t ∈ S ∧ single false true f ∧ Pick (cut G f) w s t l ∧ Arc s l i j

theorem bracket (pos : Positive G w) (lim : k ≤ n) (e : Full G w S u v) :
    ∃ X Y, Capture G w S k (u,v) X Y := by
  obtain ⟨s,t,f,l,hs,ht,hf,p,⟨a,d,eq⟩⟩ := e
  have nd := nodup (fun _ _ e => pos e.1) p
  have whole : s::l = (a ++ [u]) ++ (v::d) := by simp [eq]
  have endT : (v::d).getLast? = some t := by
    obtain ⟨_,r,_⟩ := p
    have z := finalVertex r
    rw [whole,List.getLast?_append] at z
    rw [List.getLast?_eq_some_getLast (show v::d ≠ [] by simp)] at z ⊢;exact z
  have endS : (a ++ [u]).reverse.getLast? = some s := by
    rcases List.append_eq_cons_iff.mp whole.symm with ⟨e,_⟩|⟨b,h,_⟩
    · simp at e
    rw [h,List.reverse_cons,List.getLast?_append];simp
  rw [whole,List.nodup_append] at nd
  obtain ⟨X,nx,lx,kx⟩ := firstPart (l:=(a ++ [u]).reverse) lim (by exact nd.1.perm (List.reverse_perm _).symm) ⟨s,hs,endS⟩
  obtain ⟨Y,ny,ly,ky⟩ := firstPart lim nd.2.1 ⟨t,ht,endT⟩
  refine ⟨X,Y,nx,lx,ny,ly,?_⟩
  rintro U D sub ⟨i,hi,hx⟩ ⟨j,hj,hy⟩ store
  obtain ⟨x,m,c,g,ex,ml⟩ := kx i hx
  obtain ⟨y,b,r,z,ey,bl⟩ := ky j hy
  have left : a ++ [u] = c.reverse ++ x::m.reverse := by
    simpa using congrArg List.reverse ex
  have px : x ∈ U := g.elim (fun h => sub h) (fun h => h.symm ▸ hi)
  have py : y ∈ U := z.elim (fun h => sub h) (fun h => h.symm ▸ hj)
  have seg : Segment s l x y (m.reverse ++ b ++ [y]) :=
    ⟨c.reverse,m.reverse ++ b,r,by rw [whole,left,ey];simp,rfl⟩
  have ed := crossing left ey
  rcases store x y px py f hf _ (subpath p seg) (by simp;omega) _ _ ed with h|h
  · exact List.mem_append_left _ h
  exact List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩)
end SubsetFT.Draw
