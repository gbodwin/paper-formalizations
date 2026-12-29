import SubsetFT.AuxCount
namespace SubsetFT.Select
open Review Std Scale
variable {n : Nat} {s t : Fin n} {G H : Rel n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {l : Hit.V n} {a : A}

def ContainsOn (H : Rel n) (s : Fin n) (l : Hit.V n) := ∀ u v, Arc s l u v → H u v

omit [Scale A] [LE A] in
theorem routeOn (r : route G w t s l a) (h : ContainsOn H s l) : route H w t s l a := by
  induction l generalizing s a with
  | nil => simpa [route] using r
  | cons x l ih =>
    rw [route] at r ⊢
    obtain ⟨_,b,z,rfl⟩ := r
    refine ⟨h _ _ ⟨[],l,rfl⟩,b,ih z ?_,rfl⟩
    rintro u v ⟨i,j,e⟩
    exact h _ _ ⟨s::i,j,by simp only [List.cons_append,e]⟩

def selectedGraph (G : Rel n) (w : Cost n A) (S : Hit.V n) : Rel n :=
  fun i j => Union G w S (fun _ => True) i j ∨ Union G w S (fun _ => True) j i

theorem selected14 (pos : Positive G w) (simple : ∀ a, ¬G a a) (sym : MetricSymm G w) :
    ∃ (B : Type) (_ : Zero B) (_ : Add B) (_ : LE B) (_ : Scale B) (W : Cost n B),
      projects G w W ∧ Unique G W ∧ (∀ H, Sub H G → Consistent (Pick H W)) ∧
      ∀ S : Hit.V n, S.Nodup →
        let H := selectedGraph G W S
        Symm H ∧ AtMost false H (320*n*S.length*(5+height n)) ∧
        Preserves G H w (productPairs S S) (General false) := by
  obtain ⟨B,z,ad,le,sc,W,p,_,proj,un,c,bound⟩ := allSelected pos simple sym
  refine ⟨B,z,ad,le,sc,W,proj,un,c,?_⟩
  intro S nd H
  have sub : Sub (Union G W S (fun _ => True)) G := by
    rintro u v ⟨_,_,_,_,_,_,_,⟨_,r,_⟩,_,e⟩
    exact (arcIn r e).1
  obtain ⟨E,cov,k⟩ := bound S nd (fun _ => True)
  refine ⟨fun _ _ h => h.symm,⟨E,?_,k⟩,preserves_of_route
    (fun _ _ h => h.elim (fun j => sub j) (fun j => sym.1 (sub j))) ?_⟩
  · rintro u v (h|h)
    · exact cov h
    rcases cov h with h|⟨_,h⟩
    · exact .inr ⟨rfl,h⟩
    exact .inl h
  rintro f hf s t ⟨hs,ht⟩ b ⟨d,r,le⟩
  obtain ⟨k,rk⟩ := walk_to_list r
  have feasible : ∀ {s k d}, route (cut G f) w t s k d → ∃ a, route (cut G f) W t s k a := by
    intro s k d y
    induction k generalizing s d with
    | nil =>
      rw [route] at y
      exact ⟨0,by simp [route,y.1]⟩
    | cons i k ih =>
      rw [route] at y
      obtain ⟨e,_,q,_⟩ := y
      obtain ⟨_,m⟩ := ih q
      exact ⟨_,by rw [route];exact ⟨e,_,m,rfl⟩⟩
  obtain ⟨_,q⟩ := feasible rk
  obtain ⟨l,a,g,h⟩ := existsPick (G := cut G f) (fun _ _ e => p e.1) (list_to_walk q)
  obtain ⟨_,j,opt⟩ := proj (cutSub _ _) g h
  refine ⟨_,list_to_walk (routeOn j ?_),le_trans (opt.2 r) le⟩
  exact fun _ _ e => ⟨.inl ⟨s,t,f,l,hs,ht,hf,⟨a,g,h⟩,trivial,e⟩,(arcIn g e).2⟩
end SubsetFT.Select
