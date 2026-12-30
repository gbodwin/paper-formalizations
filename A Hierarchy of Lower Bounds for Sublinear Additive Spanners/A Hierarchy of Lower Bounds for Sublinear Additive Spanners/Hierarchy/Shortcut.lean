import Hierarchy.Directed
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/-! The proof only requires that shortcuts expand to walks and that each
designated pair can be reached quickly. It permits deletion of input arcs. -/
set_option autoImplicit false
namespace Hierarchy.Shortcut
open Fintype
open scoped Classical
variable {V : Type} {b L : ℕ} {P S X : Type}

abbrev Digraph (V : Type) := V → V → Prop
def TC (R : Digraph V) (x y : V) := ∃ n, Walk R x y n
def AtMost (R : Digraph V) (D : ℕ) :=
  ∀ x y, TC R x y → ∃ n, n ≤ D ∧ Walk R x y n
def Diameter (R : Digraph V) (D : ℕ) :=
  AtMost R D ∧ ∃ x y, TC R x y ∧ ∀ n, Walk R x y n → D ≤ n

abbrev Arcs (R : Digraph V) := {e : V × V // R e.1 e.2}
noncomputable def size [Fintype V] (R : Digraph V) := card (Arcs R)

variable (hb : 0 < b) (F : Frame P S X L)

theorem diameter (q : Request S P b) : Diameter (edge hb F) L := by
  constructor
  · rintro x y ⟨n,w⟩
    have := rank hb F w
    exact ⟨n,by omega,w⟩
  · refine ⟨_,_,⟨_,chain hb F q⟩,?_⟩
    intro n w
    have := rank hb F w
    simpa [track] using this.le

theorem sparse [Fintype X] [Fintype P] :
    size (edge hb F) ≤ card (Vertex X b L) * card P := by
  have step (e : Arcs (edge hb F)) : ∃ a, e.val.2.2 = move hb F e.val.1 a := by
    obtain ⟨a,_,h⟩ := e.property.2
    exact ⟨_,h⟩
  choose label hl using step
  let f (e : Arcs (edge hb F)) := (e.val.1, label e)
  rw [← card_prod]
  apply card_le_of_injective f
  intro e e' eq
  have ex : e.val.1 = e'.val.1 := (Prod.mk.inj eq).1
  have el : label e = label e' := congrArg Prod.snd eq
  apply Subtype.ext
  apply Prod.ext ex
  apply Prod.ext
  · apply Fin.ext
    rw [e.property.1, e'.property.1,ex]
  · rw [hl, hl e', ex, el]

def owns (q : Request S P b) (u v : Vertex X b L) :=
  u.1.val + 2*b ≤ v.1.val ∧ onPath F q u ∧ onPath F q v

theorem short_only {R : Digraph (Vertex X b L)} (q : Request S P b)
    (h : ∀ x y, R x y → Good F q x y) (avoid : ∀ u v, R u v → ¬owns F q u v)
    {x y : Vertex X b L} {n : ℕ} (w : Walk R x y n) (hx : onPath F q x) (hy : onPath F q y) :
    y.1.val ≤ x.1.val + n*(2*b-1) := by
  induction w with
  | nil => simp
  | @step x y e =>
    have hm : ¬x.1.val + 2*b ≤ y.1.val := fun p => avoid _ _ e ⟨p,hx,hy⟩
    rw [Nat.one_mul]; omega
  | @join x y z i j u v ih jh =>
    have a := good_walk F q h u
    have e := good_walk F q h v
    have ht : onPath F q y := by
      apply a.tight _ hx
      intro c
      have := a.down c
      have := e.down c
      have := zero_score F hx c
      have := zero_score F hy c
      omega
    have := ih hx ht
    have := jh ht hy
    rw [Nat.add_mul]; omega

theorem shortcut_bound [Fintype X] [Fintype S] [Fintype P]
    {R : Digraph (Vertex X b L)} {D : ℕ}
    (same : TC R = TC (edge hb F)) (diam : AtMost R D) (small : D*(2*b-1) < L) :
    card (Request S P b) ≤ size R := by
  have h (q : Request S P b) (x y : Vertex X b L) (e : R x y) : Good F q x y := by
    have hxy : TC (edge hb F) x y := by rw [← same]; exact ⟨_,.step e⟩
    obtain ⟨_,w⟩ := hxy
    exact good_walk F q (fun _ _ a => step_good hb F q a) w
  have witness (q : Request S P b) : ∃ e : Arcs R, owns F q e.val.1 e.val.2 := by
    by_contra! none
    have hxy : TC R (track F q 0) (track F q L) := by rw [same]; exact ⟨_,chain hb F q⟩
    obtain ⟨n,hn,w⟩ := diam _ _ hxy
    have hu := short_only F q (h q) (fun x y e => none ⟨(x,y),e⟩) w
      (designated F q (Nat.zero_le L)) (designated F q le_rfl)
    have hm : L ≤ n*(2*b-1) := by simpa [track] using hu
    exact small.not_ge (hm.trans (Nat.mul_le_mul_right _ hn))
  choose g hg using witness
  apply card_le_of_injective g
  intro q q' e
  have h1 := hg q
  rw [e] at h1
  exact location_unique F h1.1 h1.2.1 (hg q').2.1 h1.2.2 (hg q').2.2

end Hierarchy.Shortcut
