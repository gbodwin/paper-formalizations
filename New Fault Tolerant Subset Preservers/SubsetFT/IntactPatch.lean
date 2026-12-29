import SubsetFT.IntactUnion
namespace SubsetFT.OnPath
open Scale Review Select Uniform Rect
variable {n : Nat} {s t x u v a b : Fin n} {G H : Rel n} {d : Bool}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {l S T : Hit.V n}

variable {B : Type} [Zero B] [Add B] [LE B] [Scale B] {W : Cost n B}

/-- Use a single consistent refinement W. The patched union keeps
the original distances, even in the presence of ties in w. -/
theorem restore (pos : Positive G W) (un : Unique G W) (pr : projects G w W)
    (sym : d = false → Symm G) (S T : Hit.V n) :
    Preserves G (close d (patched G W S T)) w (productPairs S T) (single d true) := by
  rw [rectangles pos un]
  have sub : Sub (Used G W S T) G := by
    rintro i j ⟨_,_,_,_,_,_,_,⟨_,q,_⟩,e⟩
    exact (arcIn q e).1
  apply preserves_of_route (fun _ _ h => h.elim (fun e => sub e) (fun e => sym e.1 (sub e.2)))
  rintro f hf i j ⟨hi,hj⟩ b ⟨c,q,le⟩
  have change : ∀ {v k}, Walk (cut G f) w i v k → ∃ a, Walk (cut G f) W i v a := by
    intro v k z
    induction z with
    | nil => exact ⟨_,.nil⟩
    | step _ e ih => obtain ⟨_,r⟩ := ih;exact ⟨_,.step r e⟩
  obtain ⟨_,p⟩ := change q
  obtain ⟨m,a,r,h⟩ := existsPick (G := cut G f) (w := W) (fun _ _ e => pos e.1) p
  obtain ⟨_,g,best⟩ := pr (cutSub _ _) r h
  have vertex : single true true f := by cases f <;> simp [single] at hf ⊢
  refine ⟨_,list_to_walk (routeOn g ?_),Std.le_trans (best.2 q) le⟩
  exact fun _ _ e => ⟨.inl ⟨i,j,f,m,hi,hj,vertex,⟨a,r,h⟩,e⟩,(arcIn r e).2⟩

/-- The patch uses exactly the already counted union in 14. -/
theorem size14 (pos : Positive G w) (un : Unique G w) (sym : MetricSymm G w)
    (S : Hit.V n) :
    AtMost false (close false (patched G w S S)) ((23548*(3+8*height n)+14)*n*S.length) := by
  rw [subsets pos un]
  obtain ⟨D,cov,len⟩ := Draw.random16 pos _ (Draw.assemble15 pos sym un) S
  refine ⟨D,?_,len⟩
  rintro i j (h|h)
  · exact cov h
  rcases cov h with h|⟨_,h⟩
  · exact .inr ⟨rfl,h⟩
  · exact .inl h

theorem size23and34 (pos : Positive G w) (un : Unique G w)
    (mode : Regime d G w) (pr : projects G (unit n) w)
    (ndS : S.Nodup) (ndT : T.Nodup) :
    ∃ D, Covers d (close d (patched G w S T)) D ∧
      D.length^3 ≤ Suffix.cap d n 1 (S.length*T.length) := by
  rw [rectangles pos un]
  exact Suffix.viaSuffix pos mode pr un ndS ndT

end SubsetFT.OnPath
