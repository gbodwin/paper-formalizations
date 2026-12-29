import SubsetFT.Disjoint
namespace SubsetFT.Suffix
open Std Scale Select Review Uniform Rect
variable {n L : Nat} {s x t : Fin n} {G : Rel n} {l k b q R : Hit.V n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}

theorem divide (p : Pick G w s t l) (eq : s::l = b ++ x::q) :
    ∃ a, s::a = b ++ [x] ∧ l = a ++ q ∧ Pick G w s x a ∧ Pick G w x t q ∧
      steps s l = steps s a ++ steps x q := by
  induction b generalizing s l with
  | nil =>
    simp only [List.nil_append,List.cons.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    obtain ⟨v,r,h⟩ := splitPick (l:=[]) (k:=l) p
    have : s = v := r.choose_spec.1.1
    subst v
    exact ⟨[],rfl,rfl,r,h,rfl⟩
  | cons y b ih =>
    cases l with
    | nil => have := congrArg List.length eq; simp at this
    | cons z l =>
      rw [List.cons_append,List.cons.injEq] at eq
      obtain ⟨a,e,rfl,u,v,d⟩ := ih (tailPick p).2 eq.2
      obtain ⟨r,j,_⟩ := splitPick (l:=z::a) (k:=q) p
      obtain ⟨_,h,_⟩ := u
      have g := Draw.finalVertex h
      have h' := j.choose_spec.1
      have g' := Draw.finalVertex h'
      have : r = x := Option.some.inj (g'.symm.trans g)
      subst r
      exact ⟨z::a,by rw [List.cons_append,eq.1,e],rfl,j,v,by rw [steps,steps,d,List.cons_append]⟩

theorem lastHit (h : ∃ x, x ∈ R ∧ x ∈ l) :
    ∃ a x c, x ∈ R ∧ l = a ++ x::c ∧ ∀ v, v ∈ c → v ∉ R := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    by_cases z : ∃ v, v ∈ R ∧ v ∈ l
    · obtain ⟨a,y,c,r,eq,g⟩ := ih z
      exact ⟨x::a,y,c,r,by rw [List.cons_append,eq],g⟩
    obtain ⟨y,r,t⟩ := h
    rcases List.mem_cons.mp t with rfl|k
    · exact ⟨[],y,l,r,rfl,fun v e u => z ⟨v,u,e⟩⟩
    exact False.elim (z ⟨_,r,k⟩)

/-- The last sample is taken on the replacement route itself. The terminal
is admissible and then the second piece is empty. -/
theorem lastMark (p : Pick G w s t l) (long : L < l.length)
    (hit : Spaced [s::l] L R) :
    ∃ x a c, x ∈ R ∧ (∀ v, v ∈ c → v ∉ R) ∧ c.length < L ∧
      l = a ++ c ∧ Pick G w s x a ∧ Pick G w x t c ∧
      steps s l = steps s a ++ steps x c := by
  let i := (s::l).length-L
  have h := Uniform.suffix hit (p:=s::l) List.mem_cons_self ((s::l).take i)
    ((s::l).drop i) (List.take_append_drop _ _).symm
    (by rw [List.length_drop]; unfold i;rw [List.length_cons];omega)
  obtain ⟨a,x,c,r,eq,m⟩ := lastHit h
  have len := congrArg List.length eq
  rw [List.length_drop,List.length_append,List.length_cons (a:=x)] at len
  have split : s::l = ((s::l).take i ++ a) ++ x::c := by
    rw [List.append_assoc,← eq,List.take_append_drop]
  obtain ⟨u,_,e,b,z,d⟩ := divide p split
  exact ⟨x,u,c,r,m,by unfold i at len;omega,e,b,z,d⟩

def tailEdges (s : Fin n) (l : Hit.V n) (L : Nat) := (steps s l).drop (l.length-L)

theorem tailBound (s : Fin n) (l : Hit.V n) (L : Nat) : (tailEdges s l L).length ≤ L := by
  rw [tailEdges,List.length_drop,stepsLen];omega

theorem tailSub (e : l = k ++ q) (small : q.length ≤ L)
    (eq : steps s l = steps s k ++ steps x q) :
    steps x q ⊆ tailEdges s l L := by
  rw [tailEdges,eq,List.drop_append_of_le_length (by rw [stepsLen,e,List.length_append];omega)]
  exact fun _ h => List.mem_append_right _ h
end SubsetFT.Suffix
