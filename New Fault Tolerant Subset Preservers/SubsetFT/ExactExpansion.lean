import SubsetFT.ArcIdentity
namespace SubsetFT.Intersection
open Scale Review Select Std
variable {n : Nat} {r s x y z u v : Fin n} {G H : Rel n} {p q : Fin n → Fin n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w W : Cost n A}
variable {U O : Fin n → Prop}

variable {i j t : Fin n} {a b d : A} {l : Hit.V n}
abbrev above (B : Rel n) (x v : Fin n) := ¬B x v

omit [LE A] [Scale A] in
theorem insideList (h : route (inside G U) w t s l a) (hs : U s) :
    ∀ v ∈ s::l, U v := by
  induction l generalizing s a with
  | nil => simpa
  | cons i l ih =>
    obtain ⟨e,_,r,_⟩ := h
    intro v hv
    rcases List.mem_cons.mp hv with rfl|mem
    · exact hs
    exact ih r e.2.2 v mem

omit [Scale A] in
theorem suffix (price : Prices G w s U O W) (ns : ¬ O s)
    (oi : O i) (h : route (Aux G w s U O) W t i l a) :
    route (inside G O) w t i l a := by
  induction l generalizing i a with
  | nil => exact h
  | cons j l ih =>
    obtain ⟨⟨oj,k⟩,b,r,rfl⟩ := h
    have g := (k.resolve_right (fun e => ns (e.1 ▸ oi))).2
    exact ⟨⟨g,oi,oj⟩,b,ih oj r,by rw [price.1 _ _ oi]⟩

/-- Lines 500–504. Expand *any* auxiliary path with its exact cost.
The upper prefix and offshoot suffix are disjoint, preserving simplicity. -/
theorem expansion (pos : Positive G w) (out : Out G (tree G p) w s)
    (price : Prices G w s (above (Below G w s p) x) O W)
    (off : ∀ v, O v → Below G w s p x v) (ns : ¬ O s)
    (h : route (Aux G w s (above (Below G w s p) x) O) W t s (i::l) a) :
    ∃ m : Hit.V n, (∀ v ∈ s::m, ¬Below G w s p x v) ∧
      (∀ v ∈ i::l, O v) ∧
      route (inside G (fun v => ¬Below G w s p x v ∨ O v)) w t s (m ++ i::l) a ∧
      ((i::l).Nodup → (s::(m ++ i::l)).Nodup) := by
  obtain ⟨⟨oi,k⟩,d,h,rfl⟩ := h
  have tail := suffix price ns oi h
  obtain ⟨u,hu,e,b,opt,eq⟩ := (price.2 i (k.resolve_left (fun h => ns h.1)).2).1
  obtain ⟨m,up⟩ := walk_to_list (entryWalk out hu opt)
  have us : ¬Below G w s p x s := fun h => hu (h.trans
    ⟨0,b,⟨.nil,fun _ f => f.ge pos⟩,out.2 opt,by rw [zero_add]; exact opt⟩)
  have left := insideList up us
  have right := insideList tail oi
  have pick : Pick G w s u m :=
    ⟨_,changeGraph (fun _ _ g => g.1) up,opt⟩
  let V := inside G (fun v => ¬Below G w s p x v ∨ O v)
  have head : route V w u s m b :=
    changeGraph (fun _ _ g => ⟨g.1,.inl g.2.1,.inl g.2.2⟩) up
  have rest : route V w t u (i::l) (w u i + d) :=
    ⟨⟨e,.inl hu,.inr oi⟩,d,changeGraph (fun _ _ g => ⟨g.1,.inr g.2.1,.inr g.2.2⟩) tail,rfl⟩
  refine ⟨m,left,right,?_,?_⟩
  · rw [eq,assoc]
    exact join head rest
  intro nd
  rw [← List.cons_append]
  apply List.pairwise_append.mpr
  refine ⟨nodup pos pick,nd,?_⟩
  rintro v hv _ hj rfl
  exact left v hv (off v (right v hj))

end SubsetFT.Intersection
