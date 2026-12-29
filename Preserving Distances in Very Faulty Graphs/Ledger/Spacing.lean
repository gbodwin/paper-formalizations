import Ledger.Identify

namespace VeryFaulty.Unit.Identify
open Finset
variable {A I : Type} {P : Edges A} {u : I → A} {r : A} {i : I} {a g : ℕ}

/-- These are distances within the surviving selector only. -/
structure Selected (P : Edges A) (r : A) (u : I → A) (i : I) (a g : ℕ) : Prop where
  route : Walk P one r (u i) a
  first : Far P r (u i) a
  others : ∀ x, x ≠ i → Far P r (u x) (a+g)
  spread : ∀ x y, x ≠ y → Far P (u x) (u y) g

/-- Lipschitz extension from the root and the named leaves. -/
theorem extend (s : Selected P r u i a g) (m : I → ℕ) (hi : m i = 0)
    (bound : ∀ x, m x ≤ g) :
    ∃ φ, Feasible P one φ ∧ φ r = 0 ∧ ∀ x, φ (u x) = a + m x := by
  classical
  let R := fun z d => d = a+g ∨ Walk P one r z d ∨
    ∃ x b, Walk P one (u x) z b ∧ a+m x+b = d
  have ex (z) : ∃ d, R z d := ⟨a+g,.inl rfl⟩
  let φ := fun z => Nat.find (ex z)
  have spec (z) : R z (φ z) := Nat.find_spec (ex z)
  have least (z d) (h : R z d) : φ z ≤ d := Nat.find_min' (ex z) h
  have cap (z) : φ z ≤ a+g := least _ _ (.inl rfl)
  refine ⟨φ,?_,Nat.eq_zero_of_le_zero (least r 0 (.inr (.inl .nil))),?_⟩
  · intro x y he
    constructor
    · rcases spec x with h|p|⟨t,b,p,h⟩
      · have := cap y; unfold one; omega
      · exact least _ _ (.inr (.inl (p.forward he)))
      · exact least _ _ (.inr (.inr ⟨t,_,p.forward he,by rw [← add_assoc,h]⟩))
    · rcases spec y with h|p|⟨t,b,p,h⟩
      · have := cap x; unfold one; omega
      · exact least _ _ (.inr (.inl (p.backward he)))
      · exact least _ _ (.inr (.inr ⟨t,_,p.backward he,by rw [← add_assoc,h]⟩))
  intro x
  apply Nat.le_antisymm (least _ _ (.inr (.inr ⟨x,0,.nil,rfl⟩)))
  have := bound x
  rcases spec (u x) with h|p|⟨t,b,p,h⟩
  · omega
  · by_cases e : x = i
    · subst x; rw [hi,add_zero]; exact s.first _ p
    · exact (Nat.add_le_add_left this _).trans (s.others _ e _ p)
  · by_cases e : t = x
    · subst t; omega
    · have := s.spread _ _ e _ p; omega

variable {V J B : Type} {K : Edges V} {X : I → V} {Y : J → V}
  {Q : Edges B} {v : J → B} {t : B} {j : J} {b L : ℕ}
  (D : Layout X Y u v) [DecidableEq V]

/-- The selector endpoints and core endpoints coincide, without connector arcs. -/
theorem shield (hon : On K D.Z) (sep : Separated K X Y L)
    (left : Selected P r u i a g) (right : Selected Q t v j b g)
    (far : Far K (X i) (Y j) (L+g)) :
    Far (unionGraph D P K Q) (D.left r) (D.right t) (a+L+b+g) := by
  obtain ⟨μ,hμ,hx,hy,hl,hr,hmax⟩ := core_potential sep i j far
  obtain ⟨α,ha,h0,hu⟩ := extend left (fun x => μ (X x)) hx hl
  obtain ⟨β,hb,h1,hv⟩ := extend right (fun y => L+g-μ (Y y))
    (by simp [hy]) (fun y => by have := hr y; omega)
  let M := fun z => a+μ z
  let N := fun y => a+L+b+g-β y
  have hm : Feasible K one M := by
    intro x y he
    have := hμ he
    simp only [M,one] at this ⊢; omega
  have hn : Feasible Q one N := by
    intro x y he
    have := hb he
    simp only [N,one] at this ⊢; omega
  obtain ⟨φ,hφ,_,hl',hr'⟩ := assemble D hon ha hm hn hu
    (fun y => by have := hmax (Y y); simp only [M,N,hv]; omega)
  intro d p
  have h := potential hφ p
  simp only [hl',hr',N,h0,h1,Nat.sub_zero,zero_add] at h
  exact h

theorem short (p : Walk P one r (u i) a) (q : Walk Q one t (v j) b)
    (k : Walk K one (X i) (Y j) L) :
    Walk (unionGraph D P K Q) one (D.left r) (D.right t) (a+L+b) := by
  have l := walk_map (I := unionGraph D P K Q) p D.left
    (fun _ _ h => mem_union_left _ (mem_union_left _ (lift_mem _ h)))
  have w := walk_map (I := unionGraph D P K Q) q D.right
    (fun _ _ h => mem_union_right _ (lift_mem _ h))
  rw [D.lx] at l
  rw [D.ry] at w
  exact (l.append (k.mono (fun _ h => mem_union_left _ (mem_union_right _ h)))).append w.reverse

end VeryFaulty.Unit.Identify
