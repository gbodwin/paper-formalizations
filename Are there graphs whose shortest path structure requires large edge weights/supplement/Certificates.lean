import Unique
noncomputable section
set_option autoImplicit false
namespace BBW.Cert
variable {V : Type} {E : V → V → Prop} {w : Weight V} {x y : V} {d : V → ℕ}
structure Label (E : V → V → Prop) (w : Weight V) (y : V) (d : V → ℕ) where
  ok : V → Prop
  final : ok y
  zero : d y = 0
  back : ∀ ⦃a b⦄, E a b → ok b → ok a
  bound : ∀ ⦃a b⦄, E a b → ok b → (d a : ℝ) ≤ w a b + d b
  step : ∀ a, ok a → a ≠ y → ∃ b, E a b ∧ ok b ∧ (d a : ℝ) = w a b + d b

theorem lower (c : Label E w y d) (p : Walk E x y) :
    c.ok x ∧ (d x : ℝ) ≤ p.cost w := by
  induction p with
  | nil => exact ⟨c.final,by simp [c.zero,Walk.cost]⟩
  | cons e _ ih =>
    obtain ⟨h,l⟩ := ih c
    exact ⟨c.back e h,(c.bound e h).trans (add_le_add (le_refl _) l)⟩

theorem attain (c : Label E w y d) (pos : Positive E w) (a : V) (ha : c.ok a) :
    ∃ p : Path E a y, p.val.cost w = d a ∧ ∀ z ∈ p.val.nodes, d z ≤ d a := by
  by_cases eq : a = y
  · subst a
    exact ⟨⟨.nil y,by simp [Walk.nodes]⟩,by simp [Walk.cost,c.zero],by simp [Walk.nodes]⟩
  obtain ⟨b,e,hb,t⟩ := c.step a ha eq
  have lt : d b < d a := by
    have : (d b : ℝ) < d a := by rw [t]; exact lt_add_of_pos_left _ (pos e)
    exact_mod_cast this
  obtain ⟨p,hp,l⟩ := attain c pos b hb
  have nd : a ∉ p.val.nodes := fun h => lt.not_ge (l a h)
  refine ⟨⟨.cons e p.val, List.nodup_cons.mpr ⟨nd,p.property⟩⟩,?_,?_⟩
  · exact (congrArg (w a b + ·) hp).trans t.symm
  intro z hz
  rcases List.mem_cons.mp hz with rfl | h
  · exact le_rfl
  exact (l z h).trans lt.le
termination_by d a

theorem transfer {g : Weight V} {f : V → ℕ} (c : Label E w y d) (k : Label E g y f)
    (pos : Positive E w)
    (tight : ∀ ⦃a b⦄, E a b → c.ok b → (d a : ℝ) = w a b + d b →
      (f a : ℝ) = g a b + f b) (p : Path E x y) (s : Shortest w p) : Shortest g p := by
  have aux {u : V} (r : Walk E u y) (h : r.cost w ≤ (d u : ℝ)) :
      r.cost g ≤ (f u : ℝ) := by
    induction r with
    | nil => simp [Walk.cost]
    | @cons a b y e q ih =>
      obtain ⟨ok,lo⟩ := lower c q
      have le := c.bound e ok
      rw [Walk.cost] at h
      have eq := le.antisymm ((add_le_add (le_refl _) lo).trans h)
      rw [Walk.cost,tight e ok eq]
      exact add_le_add (le_refl _) (ih c k tight p s (by linarith))
  obtain ⟨q,hq,_⟩ := attain c pos x (lower c p.val).1
  exact fun r => (aux p.val ((s q).trans_eq hq)).trans (lower k r.val).2
end BBW.Cert

