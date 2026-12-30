import Hierarchy.Shortcut
import Hierarchy.Padding

set_option autoImplicit false
namespace Hierarchy.Shortcut
open Fintype
open scoped Classical
noncomputable section
variable {V W : Type} [Nonempty V] (ι : V ↪ W)

def extend (R : Digraph V) : Digraph W := fun x y =>
  ι (Pad.back ι x) = x ∧ ι (Pad.back ι y) = y ∧ R (Pad.back ι x) (Pad.back ι y)

def project (R : Digraph W) : Digraph V := fun x y =>
  ∃ a b, R a b ∧ Pad.back ι a = x ∧ Pad.back ι b = y

theorem extend_size [Fintype V] [Fintype W] (R : Digraph V) : size (extend ι R) ≤ size R := by
  let f : Arcs (extend ι R) → Arcs R := fun e =>
    ⟨(Pad.back ι e.val.1,Pad.back ι e.val.2),e.property.2.2⟩
  apply card_le_of_injective f
  intro e g h
  have h' := congrArg (fun a : Arcs R => (ι a.val.1,ι a.val.2)) h
  apply Subtype.ext
  simpa only [f,e.property.1,e.property.2.1,g.property.1,g.property.2.1, Prod.mk.eta] using h'

theorem project_size [Fintype V] [Fintype W] (R : Digraph W) : size (project ι R) ≤ size R := by
  let f : Arcs R → Arcs (project ι R) := fun e =>
    ⟨(Pad.back ι e.val.1,Pad.back ι e.val.2),e.val.1,e.val.2,e.property,rfl,rfl⟩
  apply card_le_of_surjective f
  rintro ⟨⟨x,y⟩,h⟩
  obtain ⟨a,b,e,ha,hb⟩ := h
  exact ⟨⟨(a,b),e⟩,Subtype.ext (Prod.ext ha hb)⟩

theorem extend_walk {R : Digraph V} {x y n} (w : Walk R x y n) :
    Walk (extend ι R) (ι x) (ι y) n :=
  w.map ι fun a b e => by simp [extend,e]

theorem back_walk {R : Digraph V} {x y n} (w : Walk (extend ι R) x y n) :
    Walk R (Pad.back ι x) (Pad.back ι y) n :=
  w.map _ fun _ _ e => e.2.2

theorem project_walk {R : Digraph W} {x y n} (w : Walk R x y n) :
    Walk (project ι R) (Pad.back ι x) (Pad.back ι y) n :=
  w.map _ fun a b e => ⟨a,b,e,rfl,rfl⟩

theorem reduce {R : Digraph V} {H : Digraph W} {D : ℕ}
    (same : TC H = TC (extend ι R)) (hd : AtMost H D) :
    TC (project ι H) = TC R ∧ AtMost (project ι H) D := by
  have a : ∀ x y, TC (project ι H) x y → TC R x y := by
    rintro x y ⟨n,w⟩
    induction w with
    | nil => exact ⟨_,.nil _⟩
    | step e =>
      obtain ⟨a,b,h,rfl,rfl⟩ := e
      have ht : TC (extend ι R) a b := by rw [← same]; exact ⟨_, .step h⟩
      obtain ⟨_,v⟩ := ht
      exact ⟨_,back_walk ι v⟩
    | join _ _ ih jh =>
      obtain ⟨_,p⟩ := ih
      obtain ⟨_,q⟩ := jh
      exact ⟨_,p.join q⟩
  have b : ∀ x y, TC R x y → ∃ n, n ≤ D ∧ Walk (project ι H) x y n := by
    rintro x y ⟨_,w⟩
    have ht : TC H (ι x) (ι y) := by rw [same]; exact ⟨_,extend_walk ι w⟩
    obtain ⟨n,hn,p⟩ := hd _ _ ht
    exact ⟨n,hn,by simpa using project_walk ι p⟩
  refine ⟨?_,fun x y h => b x y (a x y h)⟩
  funext x y
  apply propext
  refine ⟨a x y,?_⟩
  intro h
  obtain ⟨n,_,p⟩ := b x y h
  exact ⟨n,p⟩

theorem padded {P S X : Type} {b L : ℕ} (hb : 0 < b)
    (F : Frame P S X L) [Nonempty (Vertex X b L)] (i : Vertex X b L ↪ W)
    (q : Request S P b) : Diameter (extend i (edge hb F)) L := by
  constructor
  · rintro x y ⟨n,w⟩
    have h := rank hb F (back_walk i w)
    exact ⟨n,by omega,w⟩
  · refine ⟨_,_,⟨_,extend_walk i (chain hb F q)⟩,?_⟩
    intro n w
    have h := rank hb F (back_walk i w)
    simpa [track] using h.le
end
end Hierarchy.Shortcut
