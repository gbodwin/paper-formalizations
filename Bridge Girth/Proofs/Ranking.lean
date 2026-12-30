import Padding
set_option autoImplicit false
namespace Bridge.Thick
open Clean Example
variable {X Y : Type} {d : Nat}

def lex (A : X → X → Prop) (B : Y → Y → Prop) (p q : X × Y) :=
  A p.1 q.1 ∨ (p.1 = q.1 ∧ B p.2 q.2)

theorem lexStrict {A : X → X → Prop} {B : Y → Y → Prop} (a : Strict A) (b : Strict B) :
    Strict (lex A B) := by
  constructor
  · intro p h; exact h.elim (a.irr _) (fun z => b.irr _ z.2)
  · intro p q r pq qr
    rcases pq with x|⟨e,y⟩ <;> rcases qr with z|⟨f,w⟩
    · exact .inl (a.trans _ _ _ x z)
    · left; rw [← f]; exact x
    · left; rw [e]; exact z
    · exact .inr ⟨e.trans f,b.trans _ _ _ y w⟩
  · intro p q ne
    by_cases eq : p.1 = q.1
    · have diff : p.2 ≠ q.2 := fun e => ne (Prod.ext eq e)
      exact (b.total _ _ diff).imp (fun z => .inr ⟨eq,z⟩) (fun z => .inr ⟨eq.symm,z⟩)
    · exact (a.total _ _ eq).imp Or.inl Or.inl

def combined (A : X → X → Prop) (B : Y → Y → Prop) : X ⊕ Y → X ⊕ Y → Prop
  | .inl x, .inl y => A x y
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr x, .inr y => B x y

theorem sumStrict {A : X → X → Prop} {B : Y → Y → Prop} (a : Strict A) (b : Strict B) :
    Strict (combined A B) := by
  constructor
  · intro x; cases x
    · exact a.irr _
    · exact b.irr _
  · intro x y z h g
    cases x <;> cases y <;> cases z <;> simp [combined] at *
    · exact a.trans _ _ _ h g
    · exact b.trans _ _ _ h g
  · intro x y ne
    cases x <;> cases y <;> simp [combined] at *
    · exact a.total _ _ ne
    · exact b.total _ _ ne

theorem natStrict : Strict (fun x y : Nat => x < y) :=
  ⟨Nat.lt_irrefl,fun _ _ _ => Nat.lt_trans,fun _ _ => Nat.lt_or_gt_of_ne⟩

theorem vecOrder (d : Nat) : ∃ R : Vec d → Vec d → Prop, Strict R := by
  have aux : ∀ n, n ≤ d → ∃ R : Vec d → Vec d → Prop,
      (∀ p, ¬ R p p) ∧ (∀ p q r, R p q → R q r → R p r) ∧
      ∀ p q, ¬R p q → ¬R q p → ∀ i : Fin d, i.val < n → p i = q i := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨fun _ _ => False,fun _ h => h,fun _ _ _ h _ => h,by intros; omega⟩
    | succ n ih =>
      intro le
      obtain ⟨R,irr,tr,eq⟩ := ih (by omega)
      let i : Fin d := ⟨n,le⟩
      refine ⟨fun p q => (p i).val < (q i).val ∨ (p i = q i ∧ R p q),?_,?_,?_⟩
      · intro p h; exact h.elim (Nat.lt_irrefl _) (fun a => irr p a.2)
      · intro p q r h g
        rcases h with a|⟨e,b⟩ <;> rcases g with c|⟨f,t⟩
        · exact .inl (Nat.lt_trans a c)
        · left; rw [← f]; exact a
        · left; rw [e]; exact c
        · exact .inr ⟨e.trans f,tr _ _ _ b t⟩
      · intro p q a b j hj
        have e : p i = q i := Fin.ext (Nat.le_antisymm
          (Nat.le_of_not_lt (fun z => b (.inl z))) (Nat.le_of_not_lt (fun z => a (.inl z))))
        by_cases last : j.val = n
        · rw [show j = i from Fin.ext last]; exact e
        · exact eq p q (fun z => a (.inr ⟨e,z⟩)) (fun z => b (.inr ⟨e.symm,z⟩)) j (by omega)
  obtain ⟨R,irr,tr,eq⟩ := aux d (Nat.le_refl _)
  refine ⟨R,irr,tr,?_⟩
  intro p q ne
  by_cases a : R p q
  · exact .inl a
  by_cases b : R q p
  · exact .inr b
  exact False.elim (ne (funext (fun i => eq p q a b i i.isLt)))

theorem axisOrder (d : Nat) : ∃ R : Axis Pad d → Axis Pad d → Prop, Strict R := by
  obtain ⟨R,h⟩ := vecOrder d
  have fin : Strict (fun x y : Fin d => x.val < y.val) :=
    ⟨fun _ => Nat.lt_irrefl _,fun _ _ _ => Nat.lt_trans,
      fun _ _ ne => Nat.lt_or_gt_of_ne (fun e => ne (Fin.ext e))⟩
  exact ⟨_,lexStrict (lexStrict natStrict natStrict) (lexStrict fin h)⟩
end Bridge.Thick
