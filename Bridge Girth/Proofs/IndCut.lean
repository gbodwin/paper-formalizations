import IndChain
set_option autoImplicit false
namespace Bridge.Clean.Distance
open scoped Classical
variable {V R : Type} {G H D : List (V × V)} {x y z a b : V} {i j k n p T : Nat}
  {l m u v w : List (V × V)} {e d q : V × V}
variable {s : Scale R} {f : V × V → R} {o : V × V → V × V} {vs : List V}
variable {L : List (Piece V)} {t r : Piece V}
variable {C : Costs V}

theorem cut (pos : Positive C G) (b : Min C G x y l)
    (req : ∀ e∈l, o e=d → ∀ m, Min C G x y m → e∈m) :
    ∃ z u v L, l=u++v ∧ Path G x z u ∧ Chain C G z y v L ∧
      ∀ e, (∃ t∈L, t.key=e) ↔ e∈l ∧ o e=d := by
  induction l generalizing x with
  | nil =>
    cases b.1
    exact ⟨_,[],[],[],rfl,.nil _,.nil _,by simp⟩
  | cons e l ih =>
    cases b.1 with
    | @step x a y l i j =>
      have h := Path.step i (Path.nil a)
      have q : Min C G a y l := b.back h j
      have need : ∀ e∈l, o e=d → ∀ m, Min C G a y m → e∈m := by
        intro w g f m p
        have u := b.weaken (Path.step i p.1) (Costs.plus (C.refl [(x,a)]) (p.2 _ j))
        exact (List.mem_cons.mp (req w (List.mem_cons_of_mem _ g) f _ u)).resolve_left
          (fun eq => b.noLater pos w g (congrArg Prod.fst eq))
      obtain ⟨z,u,v,L,rfl,m,c,k⟩ := ih q need
      by_cases own : o (x,a)=d
      · let t : Piece V := ⟨(x,a),u,z⟩
        have first : ∀ w, Min C G x y w → ∃ v, w=(x,a)::v :=
          fun w p => p.firstArc pos (req _ (by simp) own w p)
        refine ⟨x,[],_,t::L,rfl,.nil _,Chain.cons (t:=t) (.step i m) b first c,?_⟩
        intro w
        constructor
        · rintro ⟨r,p,rfl⟩
          rcases List.mem_cons.mp p with rfl|s
          · exact ⟨by simp [t],own⟩
          obtain ⟨g,f⟩ := (k _).mp ⟨r,s,rfl⟩
          exact ⟨List.mem_cons_of_mem _ g,f⟩
        rintro ⟨p,f⟩
        rcases List.mem_cons.mp p with rfl|s
        · exact ⟨t,by simp,rfl⟩
        obtain ⟨r,h,a⟩ := (k _).mpr ⟨s,f⟩
        exact ⟨r,List.mem_cons_of_mem _ h,a⟩
      refine ⟨z,(x,a)::u,v,L,rfl,.step i m,c,fun w => ?_⟩
      rw [k]
      constructor
      · exact fun ⟨a,b⟩ => ⟨List.mem_cons_of_mem _ a,b⟩
      rintro ⟨a,g⟩
      exact ⟨(List.mem_cons.mp a).resolve_left (fun eq => own (eq ▸ g)),g⟩

structure Row (C : Costs V) (G : List (V × V)) (o : V × V → V × V) (d : V × V) where
  start : V
  walk : List (V × V)
  parts : List (Piece V)
  chain : Chain C G start d.2 walk parts
  keys : ∀ e, (∃ t∈parts, t.key=e) ↔ e∈G ∧ o e=d

theorem rows (pos : Positive C G) (a : Assigned C G D o) (d : V × V) :
    Nonempty (Row C G o d) := by
  by_cases m : ∃ l, Min C G d.1 d.2 l
  · obtain ⟨l,p⟩ := m
    have req : ∀ e∈G, o e=d → Required C G d e :=
      fun e i eq => eq ▸ (a _ i).2
    obtain ⟨x,_,v,L,_,_,c,k⟩ := cut pos p
      (fun e i eq => (req e (p.1.subset i) eq).2)
    refine ⟨⟨x,v,L,c,fun e => ?_⟩⟩
    rw [k]
    exact ⟨fun ⟨i,b⟩ => ⟨p.1.subset i,b⟩,fun ⟨i,b⟩ => ⟨(req _ i b).2 _ p,b⟩⟩
  refine ⟨⟨d.2,[],[],.nil _,fun e => ?_⟩⟩
  constructor
  · simp
  rintro ⟨i,rfl⟩
  exact False.elim (m (a _ i).2.1)

end Bridge.Clean.Distance
