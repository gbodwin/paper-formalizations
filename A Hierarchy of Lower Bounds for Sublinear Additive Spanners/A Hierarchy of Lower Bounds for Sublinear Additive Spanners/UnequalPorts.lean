import UnequalPath
set_option autoImplicit false
open Modular21 Periodic61
open scoped Classical
noncomputable section
namespace Unequal
variable {l t γ : ℕ} {S T V : Type} (F J : Alphabet l)

theorem distinguish (hl : 0<l) (x : Fin F.modulus) {a b : Label F}
    (e : atTime F x a l = atTime F x b l) : a=b := by
  have m : x.val+l*a.val.val ≡ x.val+l*b.val.val [MOD F.modulus] := congrArg Fin.val e
  have g := Alphabet.noWrap (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) m)
    (Nat.mul_pos hl (F.positive _ a.property)) (Nat.mul_pos hl (F.positive _ b.property))
    (F.bound _ a.property) (F.bound _ b.property)
  exact Subtype.ext (Fin.ext (Nat.eq_of_mul_eq_mul_left hl g))

variable {X Y : Finset V} (d : Disjoint X Y)
  (p : Label F ≃ ↥X) (s : Label J ≃ ↥Y)

include d in
def connect : Ports F J V where
  left := ⟨fun a => (p a).val,fun _ _ e => p.injective (Subtype.ext e)⟩
  right := ⟨fun b => (s b).val,fun _ _ e => s.injective (Subtype.ext e)⟩
  separate a b e := Finset.disjoint_left.mp d (p a).property (by change (p a).val=(s b).val at e;rw [e];exact (s b).property)

variable (A : Finset (↥X × ↥Y))
abbrev Demand := Site F J × Retained22.Good A p s

def endpoints (q : Demand F J p s A) :=
  (q.1,finish F J q.1 q.2.val.1 q.2.val.2 l)

theorem distinct (hl : 2≤l) : Function.Injective (endpoints F J p s A) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ e
  obtain ⟨rfl,v⟩ := Prod.mk.inj e
  exact Prod.ext rfl (Subtype.ext (Prod.ext (distinguish F (by omega) _ (Prod.mk.inj v).1)
    (distinguish J (by omega) _ (Prod.mk.inj v).2)))

theorem number : Fintype.card (Demand F J p s A) = F.modulus*J.modulus*A.card :=
  Retained22.all_outcomes A p s _ _

include d in
theorem paths (E : V → V → Prop) (hl : 2 ≤ l) (hg : 0<γ)
    (routes : ∀ z ∈ A, Way (fun u v => E u v ∨ E v u) z.1.val z.2.val γ)
    (q : Demand F J p s A) :
    Way (edge F J (connect F J d p s) E (γ*(2*l-1))) (.inl (false,(endpoints F J p s A q).1))
      (.inl (true,(endpoints F J p s A q).2)) (γ*(2*l+1)*(2*l-1)) :=
  full F J (connect F J d p s) E q.1 q.2.val.1 q.2.val.2 hl hg (routes _ q.2.property)
end Unequal
end
