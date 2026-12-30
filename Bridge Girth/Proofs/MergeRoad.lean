import LinkRoad
set_option autoImplicit false
namespace Bridge.Clean.Hop.Core
open Time.Nest.Scale
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m d H : Nat} {r q a : P} {x y z u v w : V}
  {f : V → V} {l t b : List P} {c g h : List V}


open scoped Classical
variable {owner : P → V}
noncomputable def squash (g : List V) (w x : V) := if x ∈ g then w else x

theorem merge (link : Linked E f b owner) (span : Span E f l g)
    (unused : ∀ q ∈ l, q ∉ b) (mw : w ∈ g) :
    Linked E (squash g w ∘ f) (l++b)
      (fun r => if r ∈ l then w else squash g w (owner r)) := by
  intro x y eq
  simp only [Function.comp_apply] at eq ⊢
  by_cases mx : f x ∈ g
  · have my : f y ∈ g := by
      by_cases e : f y ∈ g
      · exact e
      simp [squash,mx,e] at eq; exact eq ▸ mw
    obtain ⟨i,d,s,p,t,nd,n⟩ := span mx my
    obtain ⟨j,run,no,m⟩ := expand link t nd n (fun q h => unused q (s h))
    refine ⟨j,run,no,?_⟩
    intro q h
    rcases m _ h with a|⟨a,e⟩
    · exact ⟨List.mem_append.mpr (.inl (s a)),by simp [s a,squash,mx]⟩
    have o : owner q ∈ g := by
      rcases List.mem_append.mp e with m|m
      · exact p m
      rw [List.mem_singleton.mp m]; exact my
    exact ⟨List.mem_append.mpr (.inr a),by simp [squash,mx,o]⟩
  have same : f x=f y := by
    by_cases my : f y ∈ g
    · simp [squash,mx,my] at eq; exact False.elim (mx (eq.symm ▸ mw))
    simpa [squash,mx,my] using eq
  obtain ⟨i,path,nd,m⟩ := link same
  refine ⟨_,path,nd,?_⟩
  intro q h
  have off : q ∉ l := fun a => unused _ a (m _ h).1
  exact ⟨List.mem_append.mpr (.inr (m _ h).1),by simp [off,(m _ h).2]⟩

def Covering (f : V → V) (vs c : List V) := ∀ x ∈ vs, f x ∈ c

theorem Road.covered (D : Data E s ps vs) (cov : Covering f vs g)
    (a : Road E f l c x y) : c ⊆ g := by
  induction a with
  | stay => exact by simp
  | go eq e _ ih =>
    exact List.cons_subset.mpr ⟨eq.symm ▸ cov _ (D.col _ (D.sys.support e).1),ih⟩

theorem contract (D : Data E s ps vs) (link : Linked E f b owner)
    (cov : Covering f vs g) (a : Road E f l c x y)
    (unused : ∀ q ∈ l, q ∉ b) (fold : Fold E f l c) :
    ∃ f' d i U, Covering f' vs d ∧ Linked E f' (i++b) U ∧
      i ⊆ l ∧ d.length+i.length ≤ g.length ∧ d.length < g.length := by
  obtain ⟨i,h,subi,subh,nd,hi,len,span⟩ := fold
  obtain ⟨w,mw⟩ := List.exists_mem_of_ne_nil h (show h ≠ [] by intro eq; simp [eq] at len)
  let d := select g (fun x => x ∉ h)
  have card : h.length ≤ count g (fun x => x ∈ h) :=
    nd.length_le_of_subset (fun _ m => sel.mpr ⟨a.covered D cov (subh m),m⟩)
  have size : count g (fun x => x ∈ h) + d.length=g.length := part g _
  refine ⟨_,w::d,i,_,?_,merge link span (fun _ h => unused _ (subi h)) mw,
    subi,by simp;omega,by simp;omega⟩
  intro x m
  by_cases u : f x ∈ h
  · simp [squash,u]
  exact List.mem_cons_of_mem _ (by simp [d,squash,u,cov x m])

end Bridge.Clean.Hop.Core
