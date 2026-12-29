import VFTEmulators.Reduction
namespace VFTEmulators
open Finset
noncomputable section
variable {V B : Type*} {x y z : B} {G : Graph B} {p q l r : List (Sym2 B)}
    {w : Sym2 B → ℕ} {e : Sym2 B} {k : ℕ} {π : B → V}

/-- Follow a stored edge word from its most recent end. -/
inductive Travel (G : Graph B) : B → List (Sym2 B) → B → Prop
  | nil {x : B} : Travel G x [] x
  | cons {x y z : B} {p : List (Sym2 B)} : Adj G x y → Travel G y p z → Travel G x (s(x,y) :: p) z

theorem from_alternating (h : Alternates G w k e x p) : ∃ y, Travel G x p y := by
  induction h with
  | @one u v edge =>
    exact ⟨u,Sym2.eq_swap ▸ Travel.cons edge.rev .nil⟩
  | @more j f last u v s path edge _ _ ih =>
    obtain ⟨y,t⟩ := ih
    exact ⟨y,Sym2.eq_swap ▸ Travel.cons edge.rev t⟩

theorem Travel.empty (h : Travel G x [] y) : x = y := by cases h; rfl

theorem Travel.front (h : Travel G x (e :: p) y) :
    ∃ z, e = s(x,z) ∧ Adj G x z ∧ Travel G z p y := by
  cases h with
  | cons a t => exact ⟨_,rfl,a,t⟩

theorem Travel.cut (h : Travel G x (l ++ r) y) :
    ∃ z, Travel G x l z ∧ Travel G z r y := by
  induction l generalizing x with
  | nil => exact ⟨x,.nil,h⟩
  | cons a l ih =>
    obtain ⟨z,rfl,g,t⟩ := h.front
    obtain ⟨b,f,s⟩ := ih t
    exact ⟨b,.cons g f,s⟩

theorem Travel.splitAt (h : Travel G x (l ++ e :: r) y) :
    ∃ u v, Travel G x l u ∧ e = s(u,v) ∧ Adj G u v ∧ Travel G v r y := by
  obtain ⟨u,t,f⟩ := h.cut
  obtain ⟨v,a,b,c⟩ := f.front
  exact ⟨u,v,t,a,b,c⟩

theorem Travel.infix (h : Travel G x p y) (sub : q <:+: p) :
    ∃ u v, Travel G u q v := by
  obtain ⟨l,r,rfl⟩ := sub
  rw [List.append_assoc] at h
  obtain ⟨u,_,a⟩ := h.cut
  obtain ⟨v,b,_⟩ := a.cut
  exact ⟨u,v,b⟩

theorem Travel.inside (h : Travel G x p y) : ∀ e ∈ p, e ∈ G := by
  induction h with
  | nil => simp
  | cons a _ ih => exact List.forall_mem_cons.mpr ⟨a.2,ih⟩

def endsAt (G : Graph B) (π : B → V) (p : List (Sym2 B)) (uv : V × V) :=
  ∃ x y, Travel G x p y ∧ (π x,π y) = uv

theorem ends_one {u v : V} (h : endsAt G π [e] (u,v)) : projectEdge π e = s(u,v) := by
  obtain ⟨x,y,t,eq⟩ := h
  obtain ⟨z,rfl,_,a⟩ := t.front
  rw [proj_pair,a.empty,(Prod.mk.inj eq).1,(Prod.mk.inj eq).2]

variable [DecidableEq B] [DecidableEq V]

theorem support_mono (π : B → V) (sub : p ⊆ q) : support π p ⊆ support π q := by
  intro v hv
  obtain ⟨a,ha,m⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨a,List.mem_toFinset.mpr (sub (List.mem_toFinset.mp ha)),m⟩

theorem Travel.bound (π : B → V) (h : Travel G x p y) :
    (insert (π x) (support π p)).card ≤ p.length+1 := by
  induction h with
  | nil => simp [support]
  | @cons x z y q edge tail ih =>
    have sub : insert (π x) (support π (s(x,z) :: q)) ⊆ insert (π x) (insert (π z) (support π q)) := by
      intro a ha
      rcases mem_insert.mp ha with rfl|m
      · exact mem_insert_self ..
      obtain ⟨e,he,mem⟩ := mem_biUnion.mp m
      rcases List.mem_cons.mp (List.mem_toFinset.mp he) with rfl|i
      · rw [parents_pair] at mem
        rcases mem_insert.mp mem with rfl|c
        · exact mem_insert_self ..
        rw [mem_singleton.mp c]
        exact mem_insert_of_mem (mem_insert_self ..)
      exact mem_insert_of_mem (mem_insert_of_mem
        (mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr i,mem⟩))
    exact (card_le_card sub).trans ((card_insert_le ..).trans (Nat.succ_le_succ ih))

theorem Travel.endpoints (π : B → V) (h : Travel G x (e :: p) y) :
    π x ∈ support π (e :: p) ∧ π y ∈ support π (e :: p) := by
  induction p generalizing x e with
  | nil =>
    obtain ⟨z,rfl,_,t⟩ := h.front
    simp [support,parents_pair,t.empty]
  | cons a p ih =>
    obtain ⟨z,rfl,_,t⟩ := h.front
    exact ⟨mem_biUnion.mpr ⟨s(x,z),by simp,by simp [parents_pair]⟩,
      support_mono π (List.subset_cons_of_subset _ (by intro b hb; exact hb)) (ih t).2⟩

end
end VFTEmulators
