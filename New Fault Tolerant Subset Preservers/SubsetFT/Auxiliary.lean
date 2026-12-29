import SubsetFT.Separator
namespace SubsetFT.Select
open Review Directed Std Scale
variable {n : Nat} {s t x y i j u v : Fin n} {G : Rel n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {p : Fin n → Fin n} {U O : Fin n → Prop} {a b : A}

def Entry (G : Rel n) (w : Cost n A) (s : Fin n) (U : Fin n → Prop) (i u : Fin n) (a : A) :=
  U u ∧ G u i ∧ ∃ d, Best G w s u d ∧ a = d + w u i

def Aux (G : Rel n) (w : Cost n A) (s : Fin n) (U O : Fin n → Prop) : Rel n :=
  fun i j => O j ∧ ((O i ∧ G i j) ∨ (i = s ∧ ∃ u a, Entry G w s U j u a))

def Prices (G : Rel n) (w : Cost n A) (s : Fin n) (U O : Fin n → Prop) (W : Cost n A) :=
  (∀ i j, O i → W i j = w i j) ∧
  ∀ j, (∃ u a, Entry G w s U j u a) →
    (∃ u, Entry G w s U j u (W s j)) ∧ ∀ u a, Entry G w s U j u a → W s j ≤ a

theorem prices (w : Cost n A) (s : Fin n) (U O : Fin n → Prop) (ns : ¬O s) :
    ∃ W, Prices G w s U O W := by
  classical
  have h : ∀ j, ∃ d, (∃ u a, Entry G w s U j u a) →
      (∃ u, Entry G w s U j u d) ∧ ∀ u a, Entry G w s U j u a → d ≤ a := by
    intro j
    by_cases ex : ∃ u a, Entry G w s U j u a
    · obtain ⟨u,a,k⟩ := ex
      have uniq : ∀ i, i ∈ List.finRange n → ∀ c, Entry G w s U j i c →
          ∃ d, Entry G w s U j i d ∧ ∀ e, Entry G w s U j i e → d ≤ e := by
        intro i _ c r
        refine ⟨c,r,?_⟩
        rintro e ⟨_,_,_,g,rfl⟩
        obtain ⟨_,_,_,f,rfl⟩ := r
        rw [f.unique g]
        exact le_refl _
      obtain ⟨v,_,d,r,le⟩ := minimum _ _ uniq ⟨u,List.mem_finRange _,a,k⟩
      exact ⟨d,fun _ => ⟨⟨v,r⟩,fun i => le i (List.mem_finRange _)⟩⟩
    exact ⟨0,fun e => False.elim (ex e)⟩
  refine ⟨fun i j => if i = s then Classical.choose (h j) else w i j,?_,?_⟩
  · intro i j oi
    have ne : i ≠ s := fun e => ns (e ▸ oi)
    simp [ne]
  intro j ex
  simpa using Classical.choose_spec (h j) ex

theorem entryWalk (out : Out G (tree G p) w s)
    (ux : ¬Below G w s p x u) (h : Best G w s u a) :
    Walk (inside G (fun i => ¬Below G w s p x i)) w s u a := by
  have q := out.2 h
  induction q with
  | nil => exact .nil
  | @step v u d q e ih =>
    have b : Best G w s v d :=
      ⟨q.mono out.1,fun _ r => (shift _ _ _).mp (h.2 (.step r e.1))⟩
    have vu : Below G w s p v u := ⟨_,_,b,singleArc e,h⟩
    have nv := fun a => ux (Below.trans a vu)
    exact .step (ih nv b) ⟨e.1,nv,ux⟩

def WithinTree (G : Rel n) (x : Fin n) (O : Fin n → Prop) (q : Fin n → Fin n) : Rel n :=
  fun a b => cut G (.vertex x) a b ∧ (O a → O b → q b = a)

theorem auxiliary19 (pos : Positive G w) (un : Unique G w)
    (out : Out G (tree G p) w s) (xt : Below G w s p x t)
    (off : ∀ i, O i → Below G w s p x i ∧ i ≠ x) (ns : s ≠ x) :
    let U := fun i => ¬Below G w s p x i
    let J := Aux G w s U O
    ∃ W q, Prices G w s U O W ∧ Out J (tree J q) W s ∧
      ∀ u i j a b (l : Hit.V n), U u → Best G w s u a → G u i → O i →
        route (inside G O) w j i l b → Best (cut G (.vertex x)) w s j (a+w u i+b) →
        ∀ v z, Arc i l v z → tree J q v z ∧ G v z := by
  intro U J
  have no : ¬O s := fun h => atRoot pos ns (off s h).1
  have apart : ∀ i, U i → ¬O i := fun i h k => h (off i k).1
  have safe : ∀ i, U i → i ≠ x := by
    rintro _ h rfl
    exact h xt.self
  obtain ⟨W,h⟩ := prices (G := G) w s U O no
  have pj : Positive J W := by
    rintro i j ⟨_,⟨oi,e⟩|⟨rfl,r⟩⟩
    · rw [h.1 _ _ oi];exact pos e
    obtain ⟨_,_,g,_,z,eq⟩ := (h.2 j r).1
    rw [eq,comm]
    exact fun k => pos g (le_trans (grow (z.1.ge pos)) k)
  obtain ⟨q,qo⟩ := makeTree pj s
  let K := WithinTree G x O q
  have expand : ∀ {j a}, Walk (tree J q) W s j a → Walk K w s j a := by
    intro j a r
    induction r with
    | nil => exact .nil
    | @step i j d r e ih =>
      obtain ⟨⟨oj,⟨oi,g⟩|⟨rfl,k⟩⟩,par⟩ := e
      · rw [h.1 _ _ oi]
        exact .step ih ⟨⟨g,(off _ oi).2,(off _ oj).2⟩,fun _ _ => par⟩
      · obtain ⟨u,hu,g,c,opt,eq⟩ := (h.2 j k).1
        have a := entryWalk out hu opt
        have b : Walk K w i u c := a.mono (fun _ _ f =>
          ⟨⟨f.1,safe _ f.2.1,safe _ f.2.2⟩,fun o => False.elim (apart _ f.2.1 o)⟩)
        rw [eq]
        exact ih.append (.step b ⟨⟨g,safe _ hu,(off _ oj).2⟩,fun o => False.elim (apart _ hu o)⟩)
  refine ⟨W,q,h,qo,?_⟩
  intro u i j a b l hu opt e oi r best v z arc
  have en : Entry G w s U i u (a+w u i) := ⟨hu,e,a,opt,rfl⟩
  have ex : ∃ u a, Entry G w s U i u a := ⟨_,_,en⟩
  have wi : Walk J W s i (W s i) := singleArc ⟨oi,.inr ⟨rfl,ex⟩⟩
  have mj : Walk J W i j b := by
    have a := list_to_walk r
    clear best r arc
    induction a with
    | nil => exact .nil
    | step _ f ih =>
      rw [← h.1 _ _ f.2.1]
      exact .step ih ⟨f.2.2,.inl ⟨f.2.1,f.1⟩⟩
  obtain ⟨d,m⟩ := shortest pj (wi.append mj)
  have low := le_trans (m.2 (wi.append mj)) ((shift _ _ b).mpr ((h.2 i ex).2 u _ en))
  have alt := expand (qo.2 m)
  have sub : Sub K (cut G (.vertex x)) := fun _ _ f => f.1
  obtain ⟨k,pref⟩ := walk_to_list (Walk.step ((entryWalk out hu opt).mono
    (G := cut G (.vertex x)) (fun _ _ f => ⟨f.1,safe _ f.2.1,safe _ f.2.2⟩))
    (v := i) ⟨e,safe _ hu,(off _ oi).2⟩)
  have r' := changeGraph (H := cut G (.vertex x))
    (fun _ _ f => ⟨f.1,(off _ f.2.1).2,(off _ f.2.2).2⟩) r
  obtain ⟨_,f,_⟩ := force un (cutSub _ _) sub ⟨_,join pref r',best⟩
    (by rintro _ ⟨_,a,k⟩;exact ⟨_,alt,le_trans low (le_trans (best.2 a) k)⟩)
  have whole : Arc s (k ++ l) v z := by
    obtain ⟨m,d,a⟩ := arc
    have gen : ∀ {s k c}, route (cut G (.vertex x)) w i s k c → Arc s (k ++ l) v z := by
      intro s k c g
      induction k generalizing s c with
      | nil =>
        rw [route] at g
        exact ⟨m,d,by rw [g.1];exact a⟩
      | cons j k ih =>
        rw [route] at g
        obtain ⟨_,_,g,_⟩ := g
        obtain ⟨m,d,h⟩ := ih g
        exact ⟨s::m,d,by simp only [List.cons_append,h]⟩
    exact gen pref
  obtain ⟨g,o,b⟩ := arcIn r arc
  exact ⟨⟨⟨b,.inl ⟨o,g⟩⟩,(arcIn f whole).2 o b⟩,g⟩
end SubsetFT.Select
