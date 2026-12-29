import ShortcutComm.Chance

/-! Composition after a public transcript. A new independent draw may
be analysed conditionally for each first draw that succeeded. -/

namespace ShortcutComm
noncomputable section
open Protocol

namespace Public
variable {A B Y Ω R X Z C : Type}

def after (p : Public A B Y Ω R) (q : Protocol X Z C) (a : C → X → A)
    (b : C → Z → B) (g : C → Ω → R → R) : Public X Z (C × Y) Ω R where
  pre := q.bind fun c => (p.pre.localize (a c) (b c)).map (Prod.mk c)
  space := fun w => p.space w.2
  nonempty := fun w => p.nonempty w.2
  post := fun w ω => ((p.post w.2 ω).localize (a w.1) (b w.1)).map (g w.1 ω)

theorem after_eval (p : Public A B Y Ω R) (q : Protocol X Z C) (a : C → X → A)
    (b : C → Z → B) (g : C → Ω → R → R) (x : X) (z : Z) :
    let c := q.out x z
    let r := p.after q a b g
    r.coins x z = p.coins (a c x) (b c z) ∧
    (∀ ω, (r.run ω).out x z = g c ω ((p.run ω).out (a c x) (b c z))) ∧
    (∀ ω, (r.run ω).cost x z = q.cost x z + (p.run ω).cost (a c x) (b c z)) := by
  simp [coins,after,run_out,run_cost,Nat.add_assoc]

def fresh (p : Public A B Y Ω R) (t : Finset C) (ht : t.Nonempty) (f : C → R → R) :
    Public A B Y (Ω × C) R where
  pre := p.pre
  space := fun y => p.space y ×ˢ t
  nonempty := fun y => by
    obtain ⟨u,hu⟩ := p.nonempty y
    obtain ⟨v,hv⟩ := ht
    exact ⟨(u,v),Finset.mem_product.mpr ⟨hu,hv⟩⟩
  post := fun y ω => (p.post y ω.1).map (f ω.2)

theorem fresh_eval (p : Public A B Y Ω R) (t : Finset C) (ht : t.Nonempty)
    (f : C → R → R) (a : A) (b : B) :
    let r := p.fresh t ht f
    r.coins a b = p.coins a b ×ˢ t ∧
    (∀ ω, (r.run ω).out a b = f ω.2 ((p.run ω.1).out a b)) ∧
    (∀ ω, (r.run ω).cost a b = (p.run ω.1).cost a b) := by
  simp [coins,fresh,run_out,run_cost]

end Public

namespace Chance
variable {α β : Type} {s : Finset α} {t : Finset β} {a b d : ℕ}

theorem conditional {q : α × β → Prop}
    (h : ∀ x ∈ s, Bound t (fun y => q (x,y)) a d) :
    Bound (s ×ˢ t) q a d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Bound,bad]
  | @insert x s hx ih =>
    have he : bad (insert x s ×ˢ t) q ⊆
        ({x} ×ˢ bad t (fun y => q (x,y))) ∪ bad (s ×ˢ t) q := by
      rintro ⟨u,v⟩ huv
      obtain ⟨hu,hn⟩ := mem_bad.mp huv
      obtain ⟨hm,hv⟩ := Finset.mem_product.mp hu
      rcases Finset.mem_insert.mp hm with he | hu
      · change u = x at he
        subst u
        exact Finset.mem_union_left _ (Finset.mem_product.mpr
          ⟨Finset.mem_singleton_self _,mem_bad.mpr ⟨hv,hn⟩⟩)
      · exact Finset.mem_union_right _ (mem_bad.mpr ⟨Finset.mem_product.mpr ⟨hu,hv⟩,hn⟩)
    refine le_trans (Nat.mul_le_mul_left _ (le_trans (Finset.card_le_card he)
      (Finset.card_union_le _ _))) ?_
    have hi := ih (fun u hu => h u (Finset.mem_insert_of_mem hu))
    have ha := h x (Finset.mem_insert_self _ _)
    unfold Bound at hi ha
    rw [Finset.card_product] at hi
    rw [Finset.card_product,Finset.card_singleton,Nat.one_mul,Finset.card_product,
      Finset.card_insert_of_notMem hx,Nat.succ_mul s.card, Nat.add_comm (s.card * t.card),
      Nat.mul_add,Nat.mul_add a]
    exact Nat.add_le_add ha hi

theorem Bound.mix {p : α → Prop} {q : α × β → Prop} (hp : Bound s p a d)
    (hq : ∀ x ∈ s, p x → Bound t (fun y => q (x,y)) b d) :
    Bound (s ×ˢ t) q (a+b) d := by
  have hf : Bound (s ×ˢ t) (fun u => p u.1 → q u) b d := by
    apply conditional
    intro x hx
    by_cases h : p x
    · exact (hq x hx h).mono (fun _ _ h' _ => h')
    · exact sure (fun _ _ h' => (h h').elim) _ _
  exact ((hp.left t).and hf).mono (fun _ _ h => h.2 h.1)

end Chance
end
end ShortcutComm
