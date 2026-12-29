import SubsetFT.Spine
namespace SubsetFT.Path
open Directed Sharp Rect Scale Std
variable {n : Nat} {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {s t x y u v : Fin n} {G : Rel n} {p : Fin n → Fin n}
variable {a b c : A} {w : Cost n A} {H : Edges n} {X S W : Hit.V n}

theorem pinBoth {P : Fin n → Prop} {W : Hit.V n} (q : Walk (fun i j => G i j ∧ P i ∧ P j) w s t a)
    (visits : ∀ y, Through (fun i j => G i j ∧ P i ∧ P j) w s t a y → P y → y ∈ W) :
    Walk (inside (fun i j => G i j ∧ P i ∧ P j) W) w s t a := by
  induction q with
  | nil => exact .nil
  | @step i j c q e ih =>
    have p := ih (fun y h => by
      obtain ⟨a,b,l,r,eq⟩ := h
      exact visits y ⟨_,_,l,.step r e,by rw [eq,assoc]⟩)
    exact .step p ⟨e,visits i ⟨_,_,q,.step .nil e,by rw [zero_add]⟩ e.2.1,
      visits j ⟨_,0,.step q e,.nil,(add_zero _).symm⟩ e.2.2⟩

namespace Plan
variable {F : Plan n A} {Z : Edges n}
abbrev hardPart (F : Plan n A) (x t : Fin n) :=
  fun i j => F.J t i j ∧ F.anc x i ∧ F.anc x j

theorem shorten (xt : F.anc x t)
    (l : Walk (F.store x Z) F.w F.s u a) (m : Walk (F.J t) F.w u v b) :
    ∃ e i j y, Walk (F.store x (e::Z)) F.w F.s y i ∧
      Walk (F.hardPart x t) F.w y v j ∧ i+j ≤ a+b := by
  induction m with
  | nil => exact ⟨(u,u),_,_,_,l.mono (growStore (fun _ h => List.mem_cons_of_mem _ h)),.nil,le_refl _⟩
  | @step i j d q e ih =>
    have reach := (l.mono forget).append (q.mono (avoids xt))
    rw [← assoc]
    by_cases hj : F.anc x j
    · by_cases hi : F.anc x i
      · obtain ⟨g,a',b',y,h,r,k⟩ := ih
        exact ⟨g,_,_,y,h,.step r ⟨e,hi,hj⟩,by rw [← assoc];exact (shift _ _ _).mpr k⟩
      obtain ⟨_,h,k⟩ := easy (Z := (i,j)::Z) hi reach
      exact ⟨(i,j),_,_,j,.step h ⟨⟨e.1,List.mem_append_left _ List.mem_cons_self⟩,
        (avoids xt e).2⟩,.nil,by rw [add_zero];exact (shift _ _ _).mpr k⟩
    obtain ⟨_,h,k⟩ := easy (Z := (i,j)::Z) hj (.step reach (avoids xt e))
    exact ⟨(i,j),_,_,j,h,.nil,by rwa [add_zero]⟩

def ReadyAt (F : Plan n A) (W : Hit.V n) (x t : Fin n) (goal' : Edges n → Prop) :=
  ∃ Z, Z.length ≤ 3 ∧ (goal' Z ∨ (F.anc x t ∧
    ∃ u v b, Walk (inside (F.hardPart x t) W) F.w u v b ∧
      Best (F.C x) F.w u v b ∧
      ∀ U, Walk (keep (F.C x) U) F.w u v b → goal' (Z ++ U)))

theorem ready {P : A → A → Prop} (xt : F.anc x t) (trip : F.Trip x t P Z)
    (lz : Z.length ≤ 2)
    (loc : ∀ a b, P a b → ∀ y i, F.anc x y → Walk F.G F.w F.s y i → i ≤ a+b → y ∈ W) :
    F.ReadyAt W x t (F.goal x t) := by
  obtain ⟨u,v,a,b,c,l,m,r,h,cap⟩ := trip
  obtain ⟨e,i,j,y,lc,q,le⟩ := shorten xt l m
  have sub : Sub (F.hardPart x t) (F.C x) := fun _ _ f => avoids xt f.1
  have q' := q.mono sub
  have left := lc.mono forget
  have best : Best (F.C x) F.w F.s t (i+j+c) :=
    ⟨(left.append q').append (r.mono forget),fun _ p => le_trans ((shift _ _ _).mpr le) (h.2 p)⟩
  refine ⟨e::Z,by simp;omega,.inr ⟨xt,y,v,j,?_,(best.left (left.append q')
    (r.mono forget)).right left q',?_⟩⟩
  · apply pinBoth q
    rintro z ⟨d,g,w,w',eq⟩ hz
    apply loc a b cap z (i+d) hz ((left.append (w.mono sub)).mono (cutSub _ _))
    rw [eq,← assoc] at le
    exact le_trans (grow ((w'.mono sub).ge (fun _ _ f => F.pos f.1))) le
  intro U p
  refine complete (lc.mono (growStore (fun _ h => List.mem_append_left _ h)))
    (r.mono (growStore (fun _ h => List.mem_append_left _ (List.mem_cons_of_mem _ h)))) best ?_
  exact p.mono (fun _ _ f => ⟨⟨f.1.1,List.mem_append_left _ (List.mem_append_right _ f.2)⟩,f.1.2⟩)
end Plan
end SubsetFT.Path
