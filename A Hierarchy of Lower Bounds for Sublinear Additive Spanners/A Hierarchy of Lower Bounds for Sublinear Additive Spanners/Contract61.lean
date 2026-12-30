import Strip
set_option autoImplicit false
open Modular21 Periodic61 Hierarchy Hierarchy.Shortcut Fintype
open scoped Classical
noncomputable section
namespace Cyl
variable {l h m k t n : ℕ} (F : Alphabet l)


variable {V : Type} {R : V → V → Prop} {x y : V}
theorem readWay (w : Walk R x y n) : Way R x y n := by
  induction w with
  | nil => exact .nil _
  | step e => exact .arc e
  | join _ _ a b => exact .join a b
theorem readWalk (w : Way R x y n) : Walk R x y n := by
  induction w with
  | nil => exact .nil _
  | arc e => exact .step e
  | join _ _ a b => exact .join a b

variable (v : Periodic61.Vertex F k)
def fold : Nodes F k m → Periodic61.Vertex F k
  | .inl x => x
  | .inr _ => v

include v in
theorem contract {a b : Nodes F k m} (w : Walk (road F) a b n) :
    reach (Periodic61.edge F) (fold F v a) (fold F v b) := by
  induction w with
  | nil => exact ⟨_,.nil _⟩
  | @step x y e =>
    cases x <;> cases y
    · exact ⟨_,.arc e⟩
    · exact False.elim e
    · exact False.elim e
    exact ⟨_,.nil _⟩
  | join _ _ a b =>
    obtain ⟨_,p⟩ := a
    obtain ⟨_,q⟩ := b
    exact ⟨_,p.join q⟩

include v in
theorem preserve (hl : 2≤l) (ι : Nodes F k m ↪ Fin n) (H : Digraph (Fin n))
    (same : TC H=TC (extend ι (road F))) (hd : AtMost H t) (bound : t*(k-1)<k*l) :
    (F.modulus*card (Label F))^k ≤ size H := by
  let R := Hierarchy.Shortcut.project ι H
  obtain ⟨s,p⟩ := reduce ι same hd
  let f : Arcs R → Periodic61.Vertex F k × Periodic61.Vertex F k :=
    fun e => (fold F v e.val.1,fold F v e.val.2)
  let D := Finset.univ.image f
  refine (lemma61 F (D:=D) hl bound ?_ ?_).trans
    (Finset.card_image_le.trans (by rw [Finset.card_univ];exact project_size ι H))
  · intro x y e
    obtain ⟨z,_,j⟩ := Finset.mem_image.mp e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj j
    have g : TC (road F) z.val.1 z.val.2 := by rw [← s];exact ⟨_,.step z.property⟩
    obtain ⟨_,w⟩ := g
    exact contract F v w
  rintro x y ⟨j,w⟩
  have u : TC (road F (m:=m)) (.inl x) (.inl y) :=
    ⟨j,(readWalk w).map Sum.inl (fun _ _ e => e)⟩
  rw [← s] at u
  obtain ⟨i,h,g⟩ := p _ _ u
  refine ⟨i,h,readWay ?_⟩
  have a (x y : Nodes F k m) (e : R x y) : (fold F v x,fold F v y) ∈ D :=
    Finset.mem_image.mpr ⟨⟨(x,y),e⟩,Finset.mem_univ _,rfl⟩
  exact g.map (fold F v) (U:=fun x y => (x,y)∈D) a
end Cyl
end
