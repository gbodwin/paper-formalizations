import SubsetFT.Assembly15
namespace SubsetFT.Draw
open Select Review Std Scale
variable {n : Nat} {s t : Fin n} {G H : Rel n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {l : Hit.V n} {a : A}

def preserved (G : Rel n) (w : Cost n A) (S : Hit.V n) : Rel n :=
  fun i j => Full G w S i j ∨ Full G w S j i

/-- The proof by auxiliary shortest trees, leftovers, and a single
Bernoulli enlargement. No full-union theorem is an input. -/
theorem paper14 (pos : Positive G w) (sym : MetricSymm G w) :
    ∃ (B : Type) (_ : Zero B) (_ : Add B) (_ : LE B) (_ : Scale B) (W : Cost n B),
      projects G w W ∧ Unique G W ∧ (∀ H, Sub H G → Consistent (Pick H W)) ∧
      ∀ S : Hit.V n,
        let H := preserved G W S
        Symm H ∧ AtMost false H ((23548*(3+8*height n)+14)*n*S.length) ∧
        Preserves G H w (productPairs S S) (single false true) := by
  obtain ⟨B,z,ad,le,sc,W,p,sy,proj,un,c⟩ := theorem11 pos
  refine ⟨B,z,ad,le,sc,W,proj,un,c,?_⟩
  intro S H
  have sub : Sub (Full G W S) G := by
    rintro u v ⟨_,_,_,_,_,_,_,⟨_,r,_⟩,e⟩
    exact (arcIn r e).1
  obtain ⟨E,cov,k⟩ := random16 p _ (assemble15 p (sy sym) un) S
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
  exact fun _ _ e => ⟨.inl ⟨s,t,f,l,hs,ht,hf,⟨a,g,h⟩,e⟩,(arcIn g e).2⟩
end SubsetFT.Draw
