import SubsetFT.FitBands
namespace SubsetFT.Costs
open Directed Sharp Rect Scale Std Path Path.Plan
variable {n L K k q N : Nat}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {F : Plan n A} {W X S : Hit.V n} {P : Fin n → Fin n → Prop}

open Select Review
structure Hops (w : Cost n A) (h : A → Nat) : Prop where
  mono : ∀ {a b}, a ≤ b → h a ≤ h b
  zero : h 0 = 0
  add : ∀ a b, h (a+b) = h a+h b
  one : ∀ u v, h (w u v) = 1

/-- Isolation for units, retaining an order-preserving hop projection even
when the two costs being compared have different endpoints. -/
theorem tags (G : Rel n) (E : Edges n) :
    ∃ (B : Type) (_ : Zero B) (_ : Add B) (_ : LE B) (_ : Scale B)
      (w : Cost n B) (h : B → Nat), Positive G w ∧ Hops w h ∧ separates w E := by
  induction E with
  | nil =>
    exact ⟨Nat,inferInstance,inferInstance,inferInstance,inferInstance,unit n,id,positive G,
      ⟨fun l => l,rfl,fun _ _ => rfl,fun _ _ => rfl⟩,fun _ _ _ _ _ _ _ _ _ no => by cases no⟩
  | cons e E ih =>
    obtain ⟨B,z,ad,le,sc,w,h,p,r,sep⟩ := ih
    refine ⟨Refined B,inferInstance,inferInstance,inferInstance,inferInstance,tag w e,
      fun b => h b.cost,fun _ _ g l => p g l.1,
      ⟨fun l => r.mono l.1,r.zero,fun _ _ => r.add _ _,fun _ _ => r.one _ _⟩,?_⟩
    intro H s t l k a u v f hf
    rcases List.mem_cons.mp hf with rfl|m
    · exact fun q => (Select.strip v).2.mpr ((Select.strip u).2.mp q)
    exact sep (Select.strip u).1 (Select.strip v).1 f m

variable {h : A → Nat} {G : Rel n} {w : Cost n A} {s t x : Fin n} {a : A}
omit [Scale A] in
theorem Hops.lower (r : Hops w h) (q : Walk G w s t a) : Walk G (unit n) s t (h a) := by
  induction q with
  | nil => rw [r.zero];exact .nil
  | step _ e ih => rw [r.add,r.one];exact .step ih e

omit [Scale A] in
theorem Hops.lift (r : Hops w h) {d} (q : Walk G (unit n) s t d) :
    ∃ b, Walk G w s t b ∧ h b = d := by
  induction q with
  | nil => exact ⟨_,.nil,r.zero⟩
  | step _ e ih =>
    obtain ⟨_,p,rfl⟩ := ih
    exact ⟨_,.step p e,by rw [r.add,r.one]⟩

omit [Scale A] in
theorem Hops.opt (r : Hops w h) (b : Best G w s t a) : Best G (unit n) s t (h a) := by
  refine ⟨r.lower b.1,?_⟩
  intro _ q
  obtain ⟨_,p,rfl⟩ := r.lift q
  exact r.mono (b.2 p)

theorem Hops.up (r : Hops F.w h) (b : F.anc x t) :
    level F.G F.s x ≤ level F.G F.s t := by
  obtain ⟨_,_,l,_,k⟩ := b
  rw [rank (r.opt l),rank (r.opt k),r.add];omega

omit [Scale A] in
theorem Hops.len (r : Hops w h) {l} (q : route G w t s l a) : h a = l.length := by
  induction l generalizing s a with
  | nil => obtain ⟨_,rfl⟩ := q;exact r.zero
  | cons i l ih =>
    obtain ⟨_,b,k,rfl⟩ := q
    rw [r.add,r.one,ih k,List.length_cons,Nat.add_comm]
end SubsetFT.Costs
