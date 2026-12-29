import SubsetFT.Tree
namespace SubsetFT
open Std Scale
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {n : Nat}
variable {G T R : Rel n} {w : Cost n A} {s t u v : Fin n} {f : Fault n} {a b : A}

def Via (G T : Rel n) (w : Cost n A) (s t : Fin n) (f : Fault n) :=
  ∃ d, Best G w s t d ∧ Walk (cut T f) w s t d

def Relevant (G T : Rel n) (w : Cost n A) (s t : Fin n) (f : Fault n) :=
  (∃ d, Walk (cut G f) w s t d) ∧ ¬Via G T w s t f

def Hard (G T R : Rel n) (w : Cost n A) (s t : Fin n) (f : Fault n) (v : Fin n) :=
  Relevant G T w s t f ∧ (∃ d, Walk (cut G f) w s v d) ∧
  (∃ d, Walk (cut G f) w v t d) ∧ ¬Via G T w s v f ∧ ¬Via G R w v t f

def keep (G : Rel n) (L : Edges n) : Rel n := fun u v => G u v ∧ (u,v) ∈ L
theorem cutSub (H : Rel n) (f : Fault n) : Sub (cut H f) H := fun _ _ e => e.1

omit [Scale A] in
theorem Via.route {L : Edges n} (h : Via G T w s t f) (p : Walk (cut G f) w s t a)
    (sub : Sub T G) (cover : ∀ x y, T x y → (x,y) ∈ L) :
    Within (cut (keep G L) f) w s t a := by
  obtain ⟨d,k,r⟩ := h
  exact ⟨d,r.mono (fun _ _ e => ⟨⟨sub e.1,cover _ _ e.1⟩,e.2⟩),k.2 (p.mono (cutSub _ _))⟩

/-- One extra bridge suffices after storing the replacement parent of
each vertex for which neither original tree works. -/
theorem bridge {p : Fin n → Fin n} {L : Edges n}
    (out : Out G T w s) (back : InTree G R w t)
    (covT : ∀ x y, T x y → (x,y) ∈ L) (covR : ∀ x y, R x y → (x,y) ∈ L)
    (rel : Relevant G T w s t f) (patch : ∀ x, Hard G T R w s t f x → (p x,x) ∈ L)
    (q : Walk (tree (cut G f) p) w s v a) (r : Walk (cut G f) w v t b) :
    (∃ e, Within (cut (keep G (e :: L)) f) w s t (a+b)) ∨
    (Within (cut (keep G L) f) w s v a ∧ ¬Via G R w v t f) := by
  induction q generalizing b with
  | nil =>
    by_cases h : Via G R w s t f
    · obtain ⟨d,z,hz⟩ := h.route r back.1 covR
      rw [zero_add]
      exact .inl ⟨(s,s),d,z.mono (fun _ _ e =>
        ⟨⟨e.1.1,List.mem_cons_of_mem _ e.1.2⟩,e.2⟩),hz⟩
    · exact .inr ⟨⟨0,.nil,le_refl _⟩,h⟩
  | @step u v a q e ih =>
    have one : Walk (cut G f) w u v (w u v) := by
      simpa [zero_add] using (Walk.step (Walk.nil (G := cut G f) (w := w) (s := u)) e.1)
    rcases ih (one.append r) with done|⟨⟨d,z,hz⟩, _⟩
    · rw [assoc]; exact .inl done
    have pre := (Walk.step q e).mono (G := cut G f) (fun _ _ h => h.1)
    by_cases hv : Via G R w v t f
    · obtain ⟨c,z',hc⟩ := hv.route r back.1 covR
      have sub : Sub (cut (keep G L) f) (cut (keep G ((u,v)::L)) f) :=
        fun _ _ h => ⟨⟨h.1.1,List.mem_cons_of_mem _ h.1.2⟩,h.2⟩
      have add := Walk.step (z.mono sub) (v := v) ⟨⟨e.1.1,List.mem_cons_self⟩,e.1.2⟩
      exact .inl ⟨_,_,add.append (z'.mono sub),le_trans ((shift _ _ _).mpr
        ((shift _ _ _).mpr hz)) (leftShift.mpr hc)⟩
    refine .inr ⟨?_,hv⟩
    by_cases ht : Via G T w s v f
    · exact ht.route pre out.1 covT
    have mem := patch v ⟨rel,⟨_,pre⟩,⟨_,r⟩,ht,hv⟩
    rw [e.2] at mem
    exact ⟨_,.step z ⟨⟨e.1.1,mem⟩,e.1.2⟩,(shift _ _ _).mpr hz⟩

def Supports (G : Rel n) (w : Cost n A) (s t : Fin n) (f : Fault n) (L : Edges n) :=
  ∀ b, Within (cut G f) w s t b → Within (cut (keep G L) f) w s t b

omit [Scale A] in
theorem Supports.more {L M : Edges n} (h : Supports G w s t f L) (sub : L ⊆ M) :
    Supports G w s t f M := by
  intro b q
  obtain ⟨d,p,k⟩ := h b q
  exact ⟨d,p.mono (fun _ _ e => ⟨⟨e.1.1,sub e.1.2⟩,e.2⟩),k⟩

theorem repair {p : Fin n → Fin n} {L : Edges n}
    (out : Out G T w s) (back : InTree G R w t) (pos : Positive G w)
    (covT : ∀ x y, T x y → (x,y) ∈ L) (covR : ∀ x y, R x y → (x,y) ∈ L)
    (rel : Relevant G T w s t f) (patch : ∀ x, Hard G T R w s t f x → (p x,x) ∈ L)
    (repl : Out (cut G f) (tree (cut G f) p) w s) :
    ∃ e, Supports G w s t f (e :: L) := by
  obtain ⟨_,q⟩ := rel.1
  obtain ⟨a,h⟩ := shortest (fun _ _ e => pos e.1) q
  rcases bridge out back covT covR rel patch (repl.2 h) .nil with ⟨e,k⟩|⟨_,bad⟩
  · rw [add_zero] at k
    obtain ⟨c,z,hz⟩ := k
    refine ⟨e,?_⟩
    rintro b ⟨d,r,le⟩
    exact ⟨_,z,le_trans hz (le_trans (h.2 r) le)⟩
  · exact False.elim (bad ⟨0,⟨.nil,fun _ r => r.ge pos⟩,.nil⟩)

def UniqueHard (G T R : Rel n) (w : Cost n A) (s t : Fin n) (F : Fault n → Prop) :=
  ∀ ⦃f g v⦄, F f → F g → Hard G T R w s t f v → Hard G T R w s t g v → f = g

theorem assemble {F : Fault n → Prop} {fs : List (Fault n)} {B : Edges n}
    (out : Out G T w s) (back : InTree G R w t) (pos : Positive G w)
    (covT : ∀ x y, T x y → (x,y) ∈ B) (covR : ∀ x y, R x y → (x,y) ∈ B)
    (list : ∀ f, F f → Relevant G T w s t f → f ∈ fs)
    (unique : UniqueHard G T R w s t F) :
    ∃ L : Edges n, L.length ≤ B.length + n + fs.length ∧ ∀ f, F f → Supports G w s t f L := by
  classical
  have trees := fun f => makeTree (G := cut G f) (w := w) (fun _ _ e => pos e.1) s
  let p := fun f => Classical.choose (trees f)
  have choices : ∀ v, ∃ u, ∀ f, F f → Hard G T R w s t f v → p f v = u := by
    intro v
    by_cases h : ∃ f, F f ∧ Hard G T R w s t f v
    · obtain ⟨f,hf,k⟩ := h
      exact ⟨p f v,fun g hg l => by rw [unique hg hf l k]⟩
    · exact ⟨s,fun f hf k => False.elim (h ⟨f,hf,k⟩)⟩
  let L := B ++ (List.finRange n).map fun v => (Classical.choose (choices v),v)
  have ct : ∀ x y, T x y → (x,y) ∈ L := fun x y e => List.mem_append_left _ (covT x y e)
  have cr : ∀ x y, R x y → (x,y) ∈ L := fun x y e => List.mem_append_left _ (covR x y e)
  have add : ∀ f, ∃ e, F f → Relevant G T w s t f → Supports G w s t f (e::L) := by
    intro f
    by_cases h : F f ∧ Relevant G T w s t f
    · have hp : ∀ x, Hard G T R w s t f x → (p f x,x) ∈ L := by
        intro x k
        rw [Classical.choose_spec (choices x) f h.1 k]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩)
      obtain ⟨e,he⟩ := repair out back pos ct cr h.2 hp (Classical.choose_spec (trees f))
      exact ⟨e,fun _ _ => he⟩
    · exact ⟨(s,s),fun hf k => False.elim (h ⟨hf,k⟩)⟩
  let M := L ++ fs.map (fun f => Classical.choose (add f))
  refine ⟨M,by simp [M,L,Nat.add_assoc],?_⟩
  intro f hf
  by_cases h : Relevant G T w s t f
  · apply (Classical.choose_spec (add f) hf h).more
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨f,list f hf h,rfl⟩)
    · exact List.mem_append_left _ he
  · suffices Supports G w s t f L from this.more (fun _ he => List.mem_append_left _ he)
    rintro b ⟨d,q,k⟩
    have via : Via G T w s t f := Classical.byContradiction (fun hn => h ⟨⟨_,q⟩,hn⟩)
    obtain ⟨c,z,hz⟩ := via.route q out.1 ct
    exact ⟨_,z,le_trans hz k⟩
end SubsetFT
