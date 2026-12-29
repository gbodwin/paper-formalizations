import SubsetFT.Consistency
namespace SubsetFT.Select
open Review Std Scale
variable {n : Nat} {s t u v : Fin n} {G H : Rel n} {f : Fault n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {l : Hit.V n} {a : A}

def Arc (s : Fin n) (l : Hit.V n) (u v : Fin n) :=
  ∃ i j, s::l = i ++ u::v::j

omit [Scale A] [LE A] in
theorem arcIn (r : route H w t s l a) (e : Arc s l u v) : H u v := by
  obtain ⟨i,j,h⟩ := e
  induction i generalizing s l a with
  | nil =>
    simp only [List.nil_append,List.cons.injEq] at h
    rw [h.1,h.2,route] at r
    exact r.1
  | cons y i ih =>
    rw [List.cons_append,List.cons.injEq] at h
    cases l with
    | nil => simp at h
    | cons z l =>
      rw [route] at r
      obtain ⟨_,_,q,_⟩ := r
      exact ih q h.2

/-- Transfer from a distance certificate to containment of the actual selected route. -/
theorem force (un : Unique G w) (sub : Sub H G) {J : Rel n} (small : Sub J H)
    (r : Pick H w s t l) (go : ∀ d, Within H w s t d → Within J w s t d) :
    Pick J w s t l := by
  obtain ⟨a,q,opt⟩ := r
  obtain ⟨b,h,le⟩ := go a ⟨_,opt.1,le_refl _⟩
  obtain ⟨k,z⟩ := walk_to_list h
  have eq := le_antisymm le (opt.2 (h.mono small))
  subst b
  have same := un sub opt q (changeGraph small z)
  exact survive small ⟨_,q,opt⟩ (same.symm ▸ z)

/-- Union of the actual selected paths. Bound their arcs even without a hop cutoff,
including the no-failure case and single-edge failures. -/
def Union (G : Rel n) (w : Cost n A) (S : Hit.V n) (P : Hit.V n → Prop) : Rel n :=
  fun u v => ∃ s t f l, s ∈ S ∧ t ∈ S ∧ General false f ∧
    Pick (cut G f) w s t l ∧ P l ∧ Arc s l u v

theorem unionBound (pos : Positive G w) (simple : ∀ a, ¬G a a) (sym : MetricSymm G w)
    (un : Unique G w) (S : Hit.V n) (nd : S.Nodup) (P : Hit.V n → Prop) :
    AtMost false (Union G w S P) (320*n*S.length*(5+height n)) := by
  obtain ⟨H,_,⟨E,cover,len⟩,pr⟩ := Windows.theorem14 (G := G) (w := w) (fun _ _ h => nonneg pos h) simple sym S nd
  refine ⟨E,?_,len⟩
  rintro u v ⟨s,t,f,l,hs,ht,hf,r,_,e⟩
  have small : Sub (cut H f) (cut G f) := fun _ _ h => ⟨pr.1 h.1,h.2⟩
  obtain ⟨_,q,_⟩ := force un (cutSub _ _) small r
    (fun d => (pr.2 _ hf _ _ ⟨hs,ht⟩ d).mp)
  exact cover (arcIn q e).1

theorem lemma15 (pos : Positive G w) (simple : ∀ a, ¬G a a) (sym : MetricSymm G w)
    (un : Unique G w) (S : Hit.V n) (nd : S.Nodup) :
    AtMost false (Union G w S (fun l => l.length ≤ n/S.length)) (320*n*S.length*(5+height n)) :=
  unionBound pos simple sym un S nd _

/-- The whole path union for a consistent tie-breaking of the given metric.
The bound on short paths is a restriction of the same statement. -/
theorem allSelected (pos : Positive G w) (simple : ∀ a, ¬G a a) (sym : MetricSymm G w) :
    ∃ (B : Type) (_ : Zero B) (_ : Add B) (_ : LE B) (_ : Scale B) (W : Cost n B),
      Positive G W ∧ MetricSymm G W ∧ projects G w W ∧ Unique G W ∧
      (∀ H, Sub H G → Consistent (Pick H W)) ∧
      ∀ S : Hit.V n, S.Nodup → ∀ P, AtMost false (Union G W S P) (320*n*S.length*(5+height n)) := by
  obtain ⟨B,z,ad,le,sc,W,p,sy,pr,un,c⟩ := theorem11 pos
  exact ⟨B,z,ad,le,sc,W,p,sy sym,pr,un,c,unionBound p simple (sy sym) un⟩
end SubsetFT.Select
