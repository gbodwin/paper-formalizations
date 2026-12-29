import SubsetFT.SuffixUnion
namespace SubsetFT.Suffix
open Std Scale Select Review Uniform Rect
variable {n : Nat} {s t i j : Fin n} {G : Rel n} {l W : Hit.V n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A} {dir : Bool}

/-- Choose the W × W core in the consistent metric and include the
intact shortest paths from W to all vertices. -/
def H₁ (G : Rel n) (w : Cost n A) (W : Hit.V n) : Rel n :=
  fun i j => Used G w W W i j ∨ ∃ s t l, s ∈ W ∧ Pick G w s t l ∧ Arc s l i j

omit [Scale A] in
theorem treePart (hs : s ∈ W) (p : Pick G w s t l) (e : (i,j) ∈ steps s l) :
    H₁ G w W i j := .inr ⟨s,t,l,hs,p,arc e⟩

omit [Scale A] in
theorem prefixPart (hs : s ∈ W) (ht : t ∈ W) {x : Fin n}
    (p : Pick (cut G (.vertex x)) w s t l) (e : (i,j) ∈ steps s l) :
    H₁ G w W i j := .inl ⟨s,t,.vertex x,l,hs,ht,rfl,p,arc e⟩

theorem baseIncludes (pos : Positive G w) (un : Unique G w) {B : Edges n}
    (hub : Uniform.Hubs G w W B) :
    Sub (H₁ G w W) (keep G B) := by
  rintro i j (⟨s,t,f,l,h,k,hf,p,e⟩|⟨s,t,l,h,p,e⟩)
  · have sub : Sub (cut (keep G B) f) (cut G f) := fun _ _ g => ⟨g.1.1,g.2⟩
    have go : ∀ d, Within (cut G f) w s t d → Within (cut (keep G B) f) w s t d := by
      rintro d ⟨b,q,le⟩
      obtain ⟨a,r,rfl⟩ := q.lift
      obtain ⟨_,m,z⟩ := hub.2 s t h k f hf a ⟨_,r,le_refl _⟩
      exact ⟨_,m.drop,le_trans z.1 le⟩
    obtain ⟨_,r,_⟩ := force un (cutSub _ _) sub p go
    exact (arcIn r e).1
  obtain ⟨T,out,cov⟩ := (hub.1 s h).1
  have go : ∀ d, Within G w s t d → Within T w s t d := by
    rintro d ⟨_,q,le⟩
    obtain ⟨a,r,rfl⟩ := q.lift
    obtain ⟨b,m⟩ := shortest (positiveRef pos) r
    exact ⟨_,(out.2 m).drop,le_trans (m.2 r).1 le⟩
  obtain ⟨_,r,_⟩ := force un (fun _ _ g => g) out.1 p go
  have g := arcIn r e
  exact ⟨out.1 g,cov _ _ g⟩

theorem coreCount (pos : Positive G w) (un : Unique G w) (mode : Regime dir G w)
    (W : Hit.V n) :
    ∃ D : Edges n, D.length ≤ n*W.length*(2*price dir n+2) ∧
      ∀ i j, (i,j) ∈ D ↔ H₁ G w W i j := by
  classical
  obtain ⟨B,len,h⟩ := Uniform.hubs pos mode W
  let ok := fun e : Fin n × Fin n => decide (H₁ G w W e.1 e.2)
  refine ⟨B.filter ok,Nat.le_trans (List.length_filter_le _ _) len,?_⟩
  intro i j
  rw [List.mem_filter]
  exact ⟨fun e => of_decide_eq_true e.2,fun e =>
    ⟨(baseIncludes pos un h e).2,decide_eq_true e⟩⟩

omit [Scale A] in
theorem subCore : Sub (H₁ G w W) G := by
  rintro i j (⟨_,_,_,_,_,_,_,⟨_,r,_⟩,e⟩|⟨_,_,_,_,⟨_,r,_⟩,e⟩)
  · exact (arcIn r e).1
  exact arcIn r e

theorem corePreserves (pos : Positive G w) (pr : projects G (unit n) w) (W : Hit.V n) :
    Preserves G (H₁ G w W) (unit n) (productPairs W W) (single true true) := by
  refine preserves_of_route subCore ?_
  rintro f hf s t ⟨hs,ht⟩ b ⟨d,r,le⟩
  have switch : ∀ {v c}, Walk (cut G f) (unit n) s v c → ∃ a, Walk (cut G f) w s v a := by
    intro v c p
    induction p with
    | nil => exact ⟨_,.nil⟩
    | step _ e ih => obtain ⟨_,q⟩ := ih; exact ⟨_,.step q e⟩
  obtain ⟨_,p⟩ := switch r
  obtain ⟨l,a,g,h⟩ := existsPick (fun _ _ e => pos e.1) p
  obtain ⟨_,j,opt⟩ := pr (cutSub _ _) g h
  refine ⟨_,list_to_walk (routeOn j ?_),Nat.le_trans (opt.2 r) le⟩
  exact fun _ _ e => ⟨.inl ⟨s,t,f,l,hs,ht,hf,⟨a,g,h⟩,e⟩,(arcIn g e).2⟩
end SubsetFT.Suffix
