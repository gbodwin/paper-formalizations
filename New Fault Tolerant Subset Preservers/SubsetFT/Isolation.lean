import SubsetFT.DistanceReview
import SubsetFT.OneLog
namespace SubsetFT.Select
open Review Std Scale
variable {n : Nat} {s t u v x y : Fin n} {G H : Rel n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {l k : Hit.V n} {a b : A}

def hits (e : Fin n × Fin n) (x y : Fin n) := e = (x,y) ∨ e = (y,x)

def uses (e : Fin n × Fin n) : Fin n → Hit.V n → Prop
  | _, [] => False
  | x, y::r => hits e x y ∨ uses e y r

def separates (w : Cost n A) (E : Edges n) :=
  ∀ ⦃H : Rel n⦄ ⦃s t l k a⦄, route H w t s l a → route H w t s k a →
    ∀ e, e ∈ E → uses e s l → uses e s k

def projects (G : Rel n) (w : Cost n A) {B : Type}
    [Zero B] [Add B] [LE B] (W : Cost n B) :=
  ∀ ⦃H : Rel n⦄, Sub H G → ∀ ⦃s t l a⦄, route H W t s l a → Best H W s t a →
    ∃ b, route H w t s l b ∧ Best H w s t b

open Classical in
noncomputable def tag (w : Cost n A) (e : Fin n × Fin n) : Cost n (Refined A) :=
  fun u v => ⟨w u v,if hits e u v then 1 else 0⟩

omit [Scale A] [LE A] in
theorem strip {e : Fin n × Fin n} {d : Refined A}
    (r : route H (tag w e) t s l d) :
    route H w t s l d.cost ∧ (uses e s l ↔ 0 < d.hops) := by
  classical
  induction l generalizing s d with
  | nil =>
    rw [route] at r
    obtain ⟨rfl,rfl⟩ := r
    exact ⟨by simp [route];rfl,by change False ↔ 0 < (0:Nat);simp⟩
  | cons y l ih =>
    rw [route] at r
    obtain ⟨h,b,q,rfl⟩ := r
    obtain ⟨p,z⟩ := ih q
    refine ⟨by rw [route];exact ⟨h,b.cost,p,rfl⟩,?_⟩
    rw [uses,z]
    change _ ↔ 0 < (if hits e s y then 1 else 0) + b.hops
    split <;> simp_all <;> omega

omit [Scale A] [LE A] in
theorem raise (e : Fin n × Fin n) (h : Walk H w s t a) :
    ∃ b, Walk H (tag w e) s t b ∧ b.cost = a := by
  induction h with
  | nil => exact ⟨_,.nil,rfl⟩
  | step _ h ih =>
    obtain ⟨_,r,rfl⟩ := ih
    exact ⟨_,.step r h,rfl⟩

theorem decorate (pos : Positive G w) (E : Edges n) :
    ∃ (B : Type) (_ : Zero B) (_ : Add B) (_ : LE B) (_ : Scale B) (W : Cost n B),
      Positive G W ∧ (MetricSymm G w → MetricSymm G W) ∧
      projects G w W ∧ separates W E := by
  induction E with
  | nil =>
    exact ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, w,pos,id,
      fun _ _ _ _ _ _ r h => ⟨_,r,h⟩,fun _ _ _ _ _ _ _ _ _ no => by cases no⟩
  | cons e E ih =>
    obtain ⟨B,z,ad,le,sc,W,p,sy,pr,sep⟩ := ih
    refine ⟨Refined B,inferInstance,inferInstance,inferInstance,inferInstance,tag W e,
      fun _ _ h k => p h k.1,?_,?_,?_⟩
    · intro sym
      refine ⟨sym.1,fun u v => ?_⟩
      have eq : hits e u v = hits e v u := propext or_comm
      simp [tag,(sy sym).2 u v]
      split <;> split <;> first | rfl | grind
    · intro H sub s t l a r opt
      apply pr sub (strip r).1
      refine ⟨list_to_walk (strip r).1,?_⟩
      intro c h
      obtain ⟨_,q,rfl⟩ := raise e h
      exact (opt.2 q).1
    intro H s t l k a r q f hf
    rcases List.mem_cons.mp hf with rfl|m
    · exact fun h => (strip q).2.mpr ((strip r).2.mp h)
    exact sep (strip r).1 (strip q).1 f m

def Unique (G : Rel n) (w : Cost n A) :=
  ∀ ⦃H : Rel n⦄, Sub H G → ∀ ⦃s t l k a⦄, Best H w s t a →
    route H w t s l a → route H w t s k a → l = k

theorem singleArc (h : H s u) : Walk H w s u (w s u) := by
  simpa [zero_add] using Walk.step (Walk.nil (G := H) (w := w) (s := s)) h

theorem arrival {e : Fin n × Fin n} (r : route H w t s l a)
    (m : uses e s l) (hx : x = e.1 ∨ x = e.2) :
    ∃ b c, Walk H w s x b ∧ Walk H w x t c ∧ a = b+c := by
  induction l generalizing s a with
  | nil => cases m
  | cons y l ih =>
    rw [route] at r
    obtain ⟨h,b,q,rfl⟩ := r
    rw [uses] at m
    rcases m with j|j
    · have z : x = s ∨ x = y := by
        rcases j with rfl|rfl
        · exact hx
        · exact hx.symm
      rcases z with rfl|rfl
      · exact ⟨_,_,.nil,(singleArc h).append (list_to_walk q),by rw [zero_add]⟩
      exact ⟨_,_,singleArc h,list_to_walk q,rfl⟩
    obtain ⟨i,d,p,b',eq⟩ := ih q j
    exact ⟨_,_,(singleArc h).append p,b',by rw [eq,assoc]⟩

theorem away (pos : Positive H w) (opt : Best H w s t (w s y + b))
    (h : H s y) (r : route H w t y l b) (u : Fin n) : ¬uses (s,u) y l := by
  intro bad
  obtain ⟨i,c,p,q,eq⟩ := arrival (x := s) r bad (.inl rfl)
  have le := opt.2 q
  rw [eq,← assoc] at le
  exact pos h (le_trans (grow (p.ge pos)) ((shift _ _ c).mp (by rwa [zero_add])))

theorem isolate (pos : Positive G w) (sep : separates w (cross (List.finRange n) (List.finRange n))) :
    Unique G w := by
  intro H sub s t l k a opt p q
  have ph : Positive H w := fun _ _ h => pos (sub h)
  have tr : ∀ x y : Fin n, (x,y) ∈ cross (List.finRange n) (List.finRange n) :=
    fun _ _ => cross_mem.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩
  induction l generalizing s k a with
  | nil =>
    cases k with
    | nil => rfl
    | cons y k => exact False.elim (sep q p _ (tr s y) (by rw [uses];exact .inl (.inl rfl)))
  | cons y l ih =>
    have h := sep p q _ (tr s y) (by rw [uses];exact .inl (.inl rfl))
    cases k with
    | nil => cases h
    | cons z k =>
      rw [route] at p q
      obtain ⟨f,b,r,rfl⟩ := p
      obtain ⟨g,c,j,e⟩ := q
      rw [uses] at h
      have z' : y = z := by
        rcases h with (h|h)|h
        · exact (Prod.mk.inj h).2
        · exact (Prod.mk.inj h).2.trans (Prod.mk.inj h).1
        exact False.elim (away ph (e ▸ opt) g j y h)
      subst z
      have bc : b = c := cancel (by rw [comm b,comm c];exact e : b+w s y = c+w s y)
      subst c
      exact congrArg (List.cons y) (ih (opt.right (singleArc f) (list_to_walk r)) r j)
end SubsetFT.Select
