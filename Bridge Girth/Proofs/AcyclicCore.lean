import ChangePoint
set_option autoImplicit false
namespace Bridge.Clean.Hop.Core
open Time.Nest.Scale
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m d H : Nat} {r q a : P} {x y z u v w : V}
  {f : V → V} {l t b : List P} {c g h : List V}
open Cone
variable {X R : Type} {U : Units R}
variable {B : P × V → R} {C : P → V → V → R} {v₀ : P × V → Nat}
variable {M N : P → Prop} {rank : V → Nat}


theorem cutRun (a : Run E l x y) (m : r ∈ l) :
    ∃ i j u v, l=i++r::j ∧ Run E i x u ∧ E r u v ∧ Run E j v y := by
  induction a with
  | nil => contradiction
  | step e t ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨[],_,_,_,rfl,.nil,e,t⟩
    obtain ⟨i,j,u,v,rfl,a,b,c⟩ := ih m
    exact ⟨_::i,_,_,_,rfl,.step e a,b,c⟩

theorem latest (o : Strict A) (l : List P) (ne : l≠[]) :
    ∃ r ∈ l, ∀ q ∈ l, now A r q := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    by_cases z : t=[]
    · subst t; exact ⟨a,by simp,by simp [now]⟩
    obtain ⟨r,m,p⟩ := ih z
    by_cases e : now A r a
    · exact ⟨r,List.mem_cons_of_mem _ m,fun q h => (List.mem_cons.mp h).elim
        (fun u => u.symm ▸ e) (p q)⟩
    have h := (o.total _ _ (show r≠a from fun v => e (.inl v.symm))).resolve_right
      (fun g => e (.inr g))
    refine ⟨a,by simp,?_⟩
    intro q u
    rcases List.mem_cons.mp u with rfl|u
    · exact .inl rfl
    exact .inr ((p q u).elim (fun g => g.symm ▸ h) (fun g => o.trans _ _ _ g h))

variable {K : P → V → Prop}
theorem forget (a : Run (restrict E K) l x y) : Run E l x y := by
  induction a with
  | nil => exact .nil
  | step g _ ih => exact .step g.1 ih

theorem noCycle (D : Data E s ps vs) (o : Strict A) (sep : Separated E A)
    (inj : Distinguish vs rank)
    (a : Run (restrict E (stays E A vs rank)) l x x) (ne : l≠[]) : False := by
  obtain ⟨r,m,p⟩ := latest o l ne
  obtain ⟨i,j,u,v,rfl,b,e,t⟩ := cutRun a m
  apply keepOne D sep inj e.2.1 e.2.2 e.1
  refine ⟨⟨[r],.step e.1 .nil,by simp [now]⟩,⟨_,concatRun (forget t) (forget b),?_⟩⟩
  intro q h
  rcases List.mem_append.mp h with h|h
  · exact p q (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ h)))
  exact p q (List.mem_append.mpr (.inl h))

def DAG (E : Edge P V) :=
  ∃ f : V → Nat, ∀ ⦃r x y⦄, E r x y → f x < f y

theorem acyclic (D : Data E s ps vs) (o : Strict A) (sep : Separated E A)
    (inj : Distinguish vs rank) : DAG (restrict E (stays E A vs rank)) := by
  let F := restrict E (stays E A vs rank)
  let R := Seen F (fun _ => True)
  refine ⟨fun x => count vs (fun z => R z x),?_⟩
  intro q x y e
  have edge : R x y := ⟨[q],.step e .nil,by simp⟩
  refine strict (fun _ _ h => Seen.trans h edge)
    (D.col _ (D.sys.support e.1).2) ?_ (reflSame _ _ _).1
  rintro ⟨i,t,_⟩
  exact noCycle D o sep inj (.step e t) (by simp)

end Bridge.Clean.Hop.Core
