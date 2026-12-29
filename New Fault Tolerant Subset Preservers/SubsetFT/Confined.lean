import SubsetFT.Outer
namespace SubsetFT.Directed
open Std Scale
variable {n : Nat} {G T R J : Rel n} {s t : Fin n} {f : Fault n} {L : Edges n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {a : A}

open Sharp Rect
def Local (G : Rel n) (w : Cost n A) (W : Hit.V n) (F : Edges n → Prop) :=
  ∃ (B : Edges n) (u v : Fin n) (a : A), B.length ≤ 2 ∧ Best G w u v a ∧
    Walk (inside G W) w u v a ∧ ∀ U, Walk (keep G U) w u v a → F (B ++ U)

theorem pin {P : Fin n → Prop} {W : Hit.V n} (q : Walk (fun i j => G i j ∧ P i ∧ P j) w s t a)
    (visits : ∀ y, Through (fun i j => G i j ∧ P i ∧ P j) w s t a y → P y → y ∈ W) :
    Walk (inside G W) w s t a := by
  induction q with
  | nil => exact .nil
  | @step i j c q e ih =>
    have p := ih (fun y h => by
      obtain ⟨a,b,l,r,eq⟩ := h
      exact visits y ⟨_,_,l,.step r e,by rw [eq,assoc]⟩)
    exact .step p ⟨e.1,visits i ⟨_,_,q,.step .nil e,by rw [zero_add]⟩ e.2.1,
      visits j ⟨_,0,.step q e,.nil,(add_zero _).symm⟩ e.2.2⟩

theorem confined {W : Hit.V n} (pos : Positive G w) (out : Out G T w s) (back : InTree G R w t)
    (ct : ∀ x y, T x y → (x,y) ∈ L) (cr : ∀ x y, R x y → (x,y) ∈ L)
    (rel : Relevant G T w s t f) (sub : Sub J (cut G f))
    (inc : ∀ x y, G x y → Hard G T R w s t f x → Hard G T R w s t f y → J x y)
    (locality : ∀ y i j a, Hard G T R w s t f y → Walk (cut G f) w s y i →
      Walk (cut G f) w y t j → Best (cut G f) w s t a → i+j ≤ a → y ∈ W) :
    Local J w W (job G w s t f L) := by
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
  let M : Rel n := fun x y => J x y ∧ Hard G T R w s t f x ∧ Hard G T R w s t f y
  have raw : Walk M w u v m := by
    apply r'.flip.mono
    intro x y e
    have hx := hard x e.1.2.1 e.2.2
    have hy := hard y e.1.2.2 e.2.1
    exact ⟨inc x y e.1.1.1 hx hy,hx,hy⟩
  have mid : Walk J w u v m := raw.mono (fun _ _ e => e.1)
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
  have lc : Walk C w s u b := l.mono (fun _ _ e => e.elim (fun i => ⟨i.1.1,i.2⟩) (fun j => j.1))
  have rc : Walk C w v t d := l'.flip.mono (fun _ _ e => e.elim (fun i => ⟨i.1.1,i.2⟩) (fun j => j.1.1))
  have saved : Walk (inside J W) w u v m := by
    apply pin raw
    rintro y ⟨i,j,p,q,eq⟩ hy
    apply locality _ _ _ _ hy (lc.append (p.mono (fun _ _ e => sub e.1)))
      ((q.mono (fun _ _ e => sub e.1)).append rc) h
    rw [assoc,← assoc i j d,← eq]
    exact cost
  refine ⟨B,u,v,m,Nat.le_refl _,⟨mid,?_⟩,saved,?_⟩
  · intro e p
    have h' := h.2 ((assemble (cross (List.finRange n) (List.finRange n)) e
      (p.mono (fun _ _ j => ⟨j,cross_mem.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩⟩))).mono
      (fun _ _ j => ⟨j.1.1,j.2⟩))
    exact (shift _ _ _).mp (leftShift.mp (le_trans cost h'))
  · rintro U p b' ⟨_,q,k'⟩
    exact ⟨_,assemble U _ p,le_trans cost (le_trans (h.2 q) k')⟩
end SubsetFT.Directed
