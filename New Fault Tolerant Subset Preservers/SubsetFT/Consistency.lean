import SubsetFT.Isolation
namespace SubsetFT.Select
open Review Std Scale
variable {n : Nat} {s t u v x y : Fin n} {G H : Rel n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {l k : Hit.V n} {a b : A}

omit [Scale A] [LE A] in
theorem changeGraph (sub : Sub G H) (r : route G w t s l a) : route H w t s l a := by
  induction l generalizing s a with
  | nil => simpa [route] using r
  | cons y l ih =>
    rw [route] at r ⊢
    obtain ⟨h,b,q,rfl⟩ := r
    exact ⟨sub h,b,ih q,rfl⟩

def Pick (G : Rel n) (w : Cost n A) (s t : Fin n) (l : Hit.V n) :=
  ∃ a, route G w t s l a ∧ Best G w s t a

theorem existsPick (pos : Positive G w) (h : Walk G w s t a) : ∃ l, Pick G w s t l := by
  obtain ⟨d,m⟩ := shortest pos h
  obtain ⟨l,r⟩ := walk_to_list m.1
  exact ⟨l,d,r,m⟩

theorem only (un : Unique G w) (sub : Sub H G) (r : Pick H w s t l)
    (q : Pick H w s t k) : l = k := by
  obtain ⟨a,p,h⟩ := r
  obtain ⟨b,z,g⟩ := q
  exact un sub h p (g.unique h ▸ z)

theorem survive (sub : Sub H G) (r : Pick G w s t l) (q : route H w t s l a) :
    Pick H w s t l := by
  obtain ⟨b,p,h⟩ := r
  have eq : ∀ {l s a b}, route G w t s l a → route G w t s l b → a = b := by
    intro l s a b p q
    induction l generalizing s a b with
    | nil => simp [route] at p q; exact p.2.trans q.2.symm
    | cons x l ih =>
      rw [route] at p q
      obtain ⟨_,_,f,rfl⟩ := p
      obtain ⟨_,_,g,rfl⟩ := q
      rw [ih f g]
  rw [eq p (changeGraph sub q)] at h
  exact ⟨_,q,list_to_walk q,fun _ z => h.2 (z.mono sub)⟩

theorem join (p : route G w u s l a) (q : route G w t u k b) :
    route G w t s (l ++ k) (a+b) := by
  induction l generalizing s a with
  | nil =>
    rw [route] at p
    obtain ⟨rfl,rfl⟩ := p
    simpa [zero_add] using q
  | cons y l ih =>
    rw [route] at p
    obtain ⟨e,_,r,rfl⟩ := p
    rw [List.cons_append,route,assoc]
    exact ⟨e,_,ih r,rfl⟩

theorem tailPick (r : Pick G w s t (u::l)) : G s u ∧ Pick G w u t l := by
  obtain ⟨_,p,h⟩ := r
  rw [route] at p
  obtain ⟨e,_,q,rfl⟩ := p
  exact ⟨e,_,q,h.right (singleArc e) (list_to_walk q)⟩

theorem splitPick (r : Pick G w s t (l ++ k)) :
    ∃ u, Pick G w s u l ∧ Pick G w u t k := by
  obtain ⟨a,p,h⟩ := r
  suffices ∃ u b c, route G w u s l b ∧ route G w t u k c ∧ a = b+c by
    obtain ⟨u,b,c,y,z,rfl⟩ := this
    exact ⟨u,⟨b,y,h.left (list_to_walk y) (list_to_walk z)⟩,⟨c,z,h.right (list_to_walk y) (list_to_walk z)⟩⟩
  clear h
  induction l generalizing s a with
  | nil => exact ⟨s,0,a,by simp [route],by simpa using p,by rw [zero_add]⟩
  | cons y l ih =>
    rw [List.cons_append,route] at p
    obtain ⟨e,_,q,rfl⟩ := p
    obtain ⟨u,b,c,z,d,rfl⟩ := ih _ q
    exact ⟨u,w s y+b,c,by rw [route];exact ⟨e,_,z,rfl⟩,d,(assoc _ _ _).symm⟩

theorem last (p : Pick G w s t (l ++ [v])) : v = t := by
  obtain ⟨_,_,q⟩ := splitPick p
  obtain ⟨_,z,_⟩ := (tailPick q).2
  rw [route] at z
  exact z.1

def Segment (s : Fin n) (l : Hit.V n) (u v : Fin n) (m : Hit.V n) :=
  ∃ a b c, s::l = a ++ u :: (b ++ v::c) ∧ m = b ++ [v]

theorem subpath (p : Pick G w s t l) {m} (h : Segment s l u v m) : Pick G w u v m := by
  obtain ⟨a,b,c,e,rfl⟩ := h
  have q : Pick G w u t (b ++ v::c) := by
    induction a generalizing s l with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at e
      exact e.1 ▸ e.2 ▸ p
    | cons x a ih =>
      rw [List.cons_append,List.cons.injEq] at e
      cases l with
      | nil => simp at e
      | cons y l => exact ih (tailPick p).2 e.2
  obtain ⟨x,r,_⟩ := splitPick (l := b ++ [v]) (k := c) (by simpa using q : Pick G w u t ((b ++ [v]) ++ c))
  exact (last r).symm ▸ r

/-- Definition 11, for ordered occurrences of u before v. -/
def Consistent (P : Fin n → Fin n → Hit.V n → Prop) :=
  ∀ ⦃s t l x y k u v m r⦄, P s t l → P x y k →
    Segment s l u v m → Segment x k u v r → m = r

theorem consistent (un : Unique G w) (sub : Sub H G) : Consistent (Pick H w) :=
  fun _ _ _ _ _ _ _ _ _ _ p q l k => only un sub (subpath p l) (subpath q k)

theorem nodup (pos : Positive G w) (r : Pick G w s t l) : (s::l).Nodup := by
  induction l generalizing s with
  | nil => simp
  | cons y l ih =>
    obtain ⟨e,h⟩ := tailPick r
    refine List.nodup_cons.mpr ⟨?_,ih h⟩
    intro mem
    obtain ⟨a,b,eq⟩ := List.append_of_mem mem
    have p := subpath r (u := s) (v := s) (m := a ++ [s])
      ⟨[],a,b,by simp only [List.nil_append,eq],rfl⟩
    obtain ⟨d,f,o⟩ := p
    have h0 := o.2 .nil
    cases j : a ++ [s] with
    | nil => simp at j
    | cons z k =>
      rw [j,route] at f
      obtain ⟨g,c,q,rfl⟩ := f
      exact pos g (le_trans (grow ((list_to_walk q).ge pos)) h0)

theorem theorem11 (pos : Positive G w) :
    ∃ (B : Type) (_ : Zero B) (_ : Add B) (_ : LE B) (_ : Scale B) (W : Cost n B),
      Positive G W ∧ (MetricSymm G w → MetricSymm G W) ∧
      projects G w W ∧ Unique G W ∧ ∀ H, Sub H G → Consistent (Pick H W) := by
  obtain ⟨B,z,ad,le,sc,W,p,sy,pr,sp⟩ := decorate pos (cross (List.finRange n) (List.finRange n))
  have un := isolate p sp
  exact ⟨B,z,ad,le,sc,W,p,sy,pr,un,fun _ => consistent un⟩
end SubsetFT.Select
