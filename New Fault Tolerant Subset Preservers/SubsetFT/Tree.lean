import SubsetFT.Metric
namespace SubsetFT
open Std Scale
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {n : Nat}
variable {G H : Rel n} {w : Cost n A} {s t u v x : Fin n} {a b : A}

def tree (G : Rel n) (p : Fin n → Fin n) : Rel n :=
  fun u v => G u v ∧ p v = u

def Out (G T : Rel n) (w : Cost n A) (s : Fin n) :=
  Sub T G ∧ ∀ ⦃v b⦄, Best G w s v b → Walk T w s v b

def InTree (G T : Rel n) (w : Cost n A) (t : Fin n) :=
  Sub T G ∧ ∀ ⦃v b⦄, Best G w v t b → Walk T w v t b

theorem step_best (h : Best G w s v b) (ne : s ≠ v) :
    ∃ u a, Best G w s u a ∧ G u v ∧ b = a+w u v := by
  have p := h.1
  cases p with
  | nil => exact False.elim (ne rfl)
  | step q e => exact ⟨_,_,⟨q,fun _ r => (shift _ _ _).mp (h.2 (.step r e))⟩,e,rfl⟩

theorem makeTree (pos : Positive G w) (s : Fin n) :
    ∃ p, Out G (tree G p) w s := by
  classical
  have pick : ∀ v, ∃ u, ∀ b, Best G w s v b → s ≠ v →
      ∃ a, Best G w s u a ∧ G u v ∧ b = a+w u v := by
    intro v
    by_cases ok : ∃ b, Best G w s v b ∧ s ≠ v
    · obtain ⟨b,h,ne⟩ := ok
      obtain ⟨u,a,h',e,eq⟩ := step_best h ne
      exact ⟨u,fun _ k _ => ⟨a,h',e,(k.unique h).trans eq⟩⟩
    · exact ⟨s,fun b h ne => False.elim (ok ⟨b,h,ne⟩)⟩
  let p := fun v => Classical.choose (pick v)
  refine ⟨p,fun _ _ e => e.1,?_⟩
  intro v b h
  by_cases existsWalk : Walk (tree G p) w s v b
  · exact existsWalk
  let bad := fun x c => Best G w s x c ∧ ¬Walk (tree G p) w s x c
  obtain ⟨x,_,c,⟨hx,no⟩,minimal⟩ := minimum (List.finRange n) bad
    (fun _ _ d h => ⟨d,h,fun _ k => h.1.2 k.1.1⟩) ⟨v,List.mem_finRange _,b,h,existsWalk⟩
  have ne : s ≠ x := by
    intro eq; subst x
    have z := le_antisymm (hx.2 .nil) (hx.1.ge pos)
    subst c; exact no .nil
  obtain ⟨a,ha,e,eq⟩ := Classical.choose_spec (pick x) c hx ne
  have prev : Walk (tree G p) w s (p x) a := by
    apply Classical.byContradiction
    intro hn
    have small := minimal (p x) (List.mem_finRange _) a ⟨ha,hn⟩
    rw [eq, ← add_zero a] at small
    simp only [add_zero] at small
    exact pos e (leftShift.mp (show a + w (p x) x ≤ a + 0 by rwa [add_zero]))
  exact False.elim (no (eq.symm ▸ Walk.step prev (v := x) ⟨e,rfl⟩))

theorem makeReverse (pos : Positive G w) (t : Fin n) :
    ∃ p, InTree G (rev (tree (rev G) p)) w t := by
  obtain ⟨p,_,h⟩ := makeTree (G := rev G) (w := rev w) (fun _ _ e => pos e) t
  exact ⟨p,fun _ _ e => e.1,fun _ _ b => (h b.flip).flip⟩

theorem split_walk (p : Walk G w s t a)
    (safe : ∀ u v, G u v → ¬H u v → u = x ∨ v = x)
    (bad : ¬ Walk H w s t a) :
    ∃ b c, Walk G w s x b ∧ Walk G w x t c ∧ a = b+c := by
  induction p with
  | nil => exact False.elim (bad .nil)
  | @step u v d q e ih =>
    by_cases survives : H u v
    · obtain ⟨b,c,l,r,eq⟩ := ih (fun h => bad (.step h survives))
      exact ⟨b,_,l,.step r e,by rw [eq,assoc]⟩
    · rcases safe u v e survives with rfl|rfl
      · exact ⟨d,_,q,.step .nil e,by rw [zero_add]⟩
      · exact ⟨_,0,.step q e,.nil,(add_zero _).symm⟩

theorem split_best {T : Rel n} (sub : Sub T G) (h : Best G w s t a)
    (p : Walk T w s t a) (safe : ∀ u v, T u v → ¬H u v → u = x ∨ v = x)
    (bad : ¬ Walk H w s t a) :
    ∃ b c, Best G w s x b ∧ Best G w x t c ∧ Walk T w s x b ∧ Walk T w x t c ∧ a = b+c := by
  obtain ⟨b,c,l,r,rfl⟩ := split_walk p safe bad
  exact ⟨b,c,h.left (l.mono sub) (r.mono sub),h.right (l.mono sub) (r.mono sub),l,r,rfl⟩
end SubsetFT
