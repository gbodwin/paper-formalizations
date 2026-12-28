import RestorableShortestPaths.CoreAnchors
import RestorableShortestPaths.CoreOverlay

/-! Source-prefix cutoffs with one further undirected fault. The entry
index is both the cost of the prefix and the first cutoff allowing it. -/
namespace RestorableShortestPaths.Cutoff

structure Frame (V : Type*) where
  J : Graph V
  t : V
  entry : Nat → V → Prop
  proper : ∀ i u, entry i u → u ≠ t

variable {V : Type*} {D : Frame V} {J : Graph V} {s t x y u v : V}
  {p q a b r : Route V} {h i j k : Nat} {e f : Arc V} {A B : Finset V}

def Fits (D : Frame V) (j h : Nat) (p : Route V) :=
  ∃ k ≤ j, ∃ s, D.entry k s ∧ Walk D.J s D.t p ∧ k+p.length ≤ h

def Possible (D : Frame V) (j h : Nat) (e : Arc V) :=
  ∃ p, Fits D j h p ∧ Avoids p e

def Saved (D : Frame V) (A : Finset V) (j h : Nat) (e : Arc V) :=
  ∃ p, Fits D j h p ∧ Avoids p e ∧ ∃ y ∈ A, Ends p y D.t

def Hard (D : Frame V) (A : Finset V) (j h : Nat) (e : Arc V) :=
  Possible D j h e ∧ ¬ Saved D A j h e

def Earlier (D : Frame V) (A : Finset V) (h : Nat) :=
  ∀ i e d, d < h → Possible D i d e → Saved D A i d e

theorem Fits.mono (hp : Fits D i h p) (hij : i ≤ j) (hh : h ≤ k) : Fits D j k p := by
  obtain ⟨m,hm,s,hs,w,l⟩ := hp
  exact ⟨m,hm.trans hij,s,hs,w,l.trans hh⟩

theorem Saved.mono (hp : Saved D A i h e) (sub : A ⊆ B) (hij : i ≤ j) (hh : h ≤ k) :
    Saved D B j k e := by
  obtain ⟨p,hp,av,x,hx,last⟩ := hp
  exact ⟨p,hp.mono hij hh,av,x,sub hx,last⟩

theorem Hard.swap (hp : Hard D A j h e) : Hard D A j h e.swap := by
  simpa only [Hard,Possible,Saved,avoids_swap] using hp

theorem final_arc (hw : Walk J s t p) (hne : p ≠ []) : ∃ x, Ends p x t := by
  induction hw with
  | nil => exact (hne rfl).elim
  | @cons a b t p _ hw ih =>
    by_cases h : p = []
    · subst p
      obtain rfl := hw.nil_eq
      exact ⟨a,[],rfl⟩
    obtain ⟨x,q,hq⟩ := ih h
    exact ⟨x,_::q,by rw [hq];rfl⟩

theorem Fits.last (hp : Fits D i h p) : ∃ x, Ends p x D.t := by
  obtain ⟨k,_,s,hs,w,_⟩ := hp
  exact final_arc w (fun he => D.proper k s hs (Walk.nil_eq (he ▸ w : Walk D.J s D.t [])))

theorem suffix_last (he : Ends (p ++ q) x t) (hne : q ≠ []) : Ends q x t := by
  unfold Ends at he ⊢
  rw [← List.getLast?_eq_some_iff] at he ⊢
  rwa [List.getLast?_append_of_ne_nil _ hne] at he

theorem append_last (p : Route V) (he : Ends q x t) : Ends (p ++ q) x t := by
  obtain ⟨a,rfl⟩ := he
  exact ⟨p++a,by simp⟩

theorem first_arc (P : Arc V → Prop) (hit : ∃ e ∈ p, P e) :
    ∃ a g b, p=a++g::b ∧ P g ∧ ∀ f ∈ a, ¬ P f := by
  induction p with
  | nil => simp at hit
  | cons e p ih =>
    by_cases he : P e
    · exact ⟨[],e,p,rfl,he,by simp⟩
    obtain ⟨d,hd,hP⟩ := hit
    have hm : d ∈ p := (List.mem_cons.mp hd).resolve_left (fun eq => he (eq ▸ hP))
    obtain ⟨a,g,b,rfl,hg,ha⟩ := ih ⟨d,hm,hP⟩
    exact ⟨e::a,g,b,rfl,hg,by simpa using And.intro he (show ∀ f ∈ a, ¬ P f from ha)⟩

/-- Stop on the first vertex of a specified terminal path. The prefix
contains no traversal in either direction of any edge of that path. -/
theorem first_touch (hw : Walk J s t p) (q : Route V) :
    ∃ u a b, p=a++b ∧ Walk J s u a ∧ Walk J u t b ∧ u ∈ vertices t q ∧
      ∀ e ∈ a, e.1 ∉ vertices t q := by
  induction hw with
  | nil t => exact ⟨t,[],[],rfl,.nil _,.nil _,by simp [vertices],by simp⟩
  | @cons s x t p ha w ih =>
    by_cases h : s ∈ vertices t q
    · exact ⟨s,[],_,rfl,.nil _,.cons ha w,h,by simp⟩
    obtain ⟨u,a,b,rfl,l,r,hu,hout⟩ := ih
    exact ⟨u,(s,x)::a,b,rfl,.cons ha l,r,hu,by simpa using And.intro h hout⟩

theorem clean (hw : Walk J s t q) (ha : ∀ e ∈ a, e.1 ∉ vertices t q)
    (hf : f ∈ q) : Avoids a f :=
  ⟨fun h => ha _ h (hw.arc_ends hf).1,fun h => ha _ h (hw.arc_ends hf).2⟩

theorem cut_shortest (hr : Shortest J s t (a ++ e :: q)) :
    Shortest J e.2 t q ∧ Avoids q e ∧ e.1 ≠ t := by
  obtain ⟨u,l,r⟩ := hr.walk.split
  obtain ⟨rfl,ha,hw⟩ := r.uncons
  have hs := hr.right l r
  have hsimple := hs.simple
  simp only [Simple,vertices,List.map_cons,List.cons_append,List.nodup_cons] at hsimple
  have hx : e.1 ∉ vertices t q := hsimple.1
  have he : e.1 ≠ t := by
    intro eq
    apply hx
    simp [vertices,eq]
  exact ⟨hs.right (Walk.single ha) hw,⟨fun h => hx (hw.arc_ends h).1,
    fun h => hx (hw.arc_ends h).2⟩,he⟩

/-- A hard query cannot reach a point from which it can finish by
the retained shortest suffix without meeting its failed edge. -/
theorem no_switch (bad : Hard D A i h e) (hp : Fits D i h p) (av : Avoids p e)
    (hu : u ∈ vertices D.t p) (hs : Shortest D.J u D.t q) (aq : Avoids q e)
    (he : Ends q y D.t) (hy : y ∈ A) : False := by
  obtain ⟨k,hk,s,hentry,w,len⟩ := hp
  obtain ⟨a,b,rfl,wa,wb⟩ := w.cutVertex hu
  have le := hs.min _ wb
  apply bad.2
  refine ⟨a++q,⟨k,hk,s,hentry,wa.append hs.walk,?_⟩,
    avoids_append.mpr ⟨(avoids_append.mp av).1,aq⟩,y,hy,append_last _ he⟩
  simp only [List.length_append] at len ⊢
  omega

end RestorableShortestPaths.Cutoff
