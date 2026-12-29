import SubsetFT.Service
namespace SubsetFT.Directed
open Std Scale
variable {n : Nat} {G T R J : Rel n} {s t : Fin n} {f : Fault n} {L : Edges n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {a : A}

def avoid (G : Rel n) (P : Fin n → Prop) : Rel n :=
  fun i j => G i j ∧ ¬P i ∧ ¬P j

/-- Last vertex admitting an inexpensive prefix. The next arc is a connector. -/
theorem trim (P : Fin n → Prop) (H : Rel n)
    (easy : ∀ y d, P y → Walk G w s y d → Within H w s y d)
    (p : Walk G w s t a) :
    ∃ (u : Fin n) (b c : A) (i j : Fin n),
      Walk (fun x y => H x y ∨ (G x y ∧ x = i ∧ y = j)) w s u b ∧
      Walk (avoid G P) w u t c ∧ b+c ≤ a := by
  induction p with
  | nil => exact ⟨s,0,0,s,s,.nil,.nil,by rw [add_zero]; exact le_refl _⟩
  | @step x y d q e ih =>
    by_cases hy : P y
    · obtain ⟨b,hb,le⟩ := easy y _ hy (.step q e)
      exact ⟨y,b,0,y,y,hb.mono (fun _ _ h => .inl h),.nil,by rwa [add_zero]⟩
    by_cases hx : P x
    · obtain ⟨b,hb,le⟩ := easy x d hx q
      exact ⟨y,_,0,x,y,.step (hb.mono (fun _ _ h => .inl h)) (.inr ⟨e,rfl,rfl⟩),
        .nil,by rw [add_zero]; exact (shift _ _ _).mpr le⟩
    obtain ⟨u,b,c,i,j,l,r,le⟩ := ih
    exact ⟨u,b,_,i,j,l,.step r ⟨e,hx,hy⟩,by rw [← assoc];exact (shift _ _ _).mpr le⟩

def job (G : Rel n) (w : Cost n A) (s t : Fin n) (f : Fault n) (L B : Edges n) :=
  Supports G w s t f (B ++ L)

theorem trivialJob (pos : Positive G w) (sub : Sub J G) (out : Out G T w s)
    (ct : ∀ x y, T x y → (x,y) ∈ L) (h : ¬Relevant G T w s t f) :
    Service J w (job G w s t f L) := by
  refine ⟨[],s,s,0,by simp,⟨.nil,fun _ p => p.ge (fun _ _ e => pos (sub e))⟩,?_⟩
  rintro U _ b ⟨d,q,le⟩
  have k : Via G T w s t f := Classical.byContradiction (fun no => h ⟨⟨d,q⟩,no⟩)
  obtain ⟨c,r,lc⟩ := k.route q out.1 (L := ([] ++ U) ++ L)
    (fun _ _ e => List.mem_append_right _ (ct _ _ e))
  exact ⟨_,r,le_trans lc le⟩

/-- Two connectors and an optimum in a graph that can depend on a class
of faults. No reachability assumption is made on other queries. -/
theorem detour (pos : Positive G w) (out : Out G T w s) (back : InTree G R w t)
    (ct : ∀ x y, T x y → (x,y) ∈ L) (cr : ∀ x y, R x y → (x,y) ∈ L)
    (rel : Relevant G T w s t f) (sub : Sub J (cut G f))
    (inc : ∀ x y, G x y → Hard G T R w s t f x → Hard G T R w s t f y → J x y) :
    Service J w (job G w s t f L) := by
  let C := cut G f
  let H := cut (keep G L) f
  let P := fun v => (∃ d, Walk C w s v d) → Via G T w s v f
  let Q := fun v => (∃ d, Walk C w v t d) → Via G R w v t f
  have hard : ∀ v, ¬P v → ¬Q v → Hard G T R w s t f v := by
    intro v hp hq
    exact ⟨rel,Classical.byContradiction (fun h => hp (fun k => False.elim (h k))),
      Classical.byContradiction (fun h => hq (fun k => False.elim (h k))),
      fun h => hp (fun _ => h),fun h => hq (fun _ => h)⟩
  obtain ⟨_,z⟩ := rel.1
  obtain ⟨a,h⟩ := shortest (fun _ _ e => pos e.1) z
  obtain ⟨u,b,c,i,j,l,r,le⟩ := trim P
    H (fun _ _ k p => (k ⟨_,p⟩).route p out.1 ct) h.1
  have easy : ∀ y d, Q y → Walk (rev (avoid C P)) (rev w) t y d →
      Within (rev H) (rev w) t y d := by
    intro y d k p
    have w' : Walk C w y t d := p.flip.mono (fun _ _ e => e.1)
    obtain ⟨b,p',hb⟩ := (k ⟨_,w'⟩).route w' back.1 cr
    exact ⟨_,p'.flip,hb⟩
  obtain ⟨v,d,m,g,k,l',r',le'⟩ := trim Q
    (rev H) easy r.flip
  have mid : Walk J w u v m :=
    r'.flip.mono (fun x y e => inc x y e.1.1.1
      (hard x e.1.2.1 e.2.2) (hard y e.1.2.2 e.2.1))
  let B : Edges n := [(i,j),(k,g)]
  have assemble : ∀ U a', Walk (keep J U) w u v a' →
      Walk (cut (keep G ((B ++ U) ++ L)) f) w s t (b+(a'+d)) := by
    intro U a' p
    have base : Sub H (cut (keep G ((B ++ U) ++ L)) f) :=
      fun _ _ e => ⟨⟨e.1.1,List.mem_append_right _ e.1.2⟩,e.2⟩
    apply Walk.append (t := u)
    · apply l.mono
      rintro x y (e|⟨e,rfl,rfl⟩)
      · exact base e
      · exact ⟨⟨e.1,by simp [B]⟩,e.2⟩
    apply Walk.append (t := v)
    · exact p.mono (fun _ _ e => ⟨⟨(sub e.1).1,
        List.mem_append_left _ (List.mem_append_right _ e.2)⟩,(sub e.1).2⟩)
    · apply l'.flip.mono
      rintro x y (e|⟨e,rfl,rfl⟩)
      · exact base e
      · exact ⟨⟨e.1.1,by simp [B]⟩,e.1.2⟩
  have cost : b+(m+d) ≤ a := by rw [comm m d];exact le_trans (leftShift.mpr le') le
  refine ⟨B,u,v,m,Nat.le_refl _,⟨mid,?_⟩,?_⟩
  · intro e p
    have h' := h.2 ((assemble (cross (List.finRange n) (List.finRange n)) e
      (p.mono (fun _ _ j => ⟨j,cross_mem.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩⟩))).mono
      (fun _ _ j => ⟨j.1.1,j.2⟩))
    exact (shift _ _ _).mp (leftShift.mp (le_trans cost h'))
  · rintro U p b' ⟨_,q,k'⟩
    exact ⟨_,assemble U _ p,le_trans cost (le_trans (h.2 q) k')⟩
end SubsetFT.Directed
