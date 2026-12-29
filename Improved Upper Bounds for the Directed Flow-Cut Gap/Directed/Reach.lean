import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Powerset

/-! Internal-vertex reachability. The endpoints are unrestricted. -/
namespace Directed

variable {V : Type} {G : V → V → Prop} {S T : Finset V} {a b v : V}

inductive Can (G : V → V → Prop) (S : Finset V) : V → V → Prop
  | refl (a : V) : Can G S a a
  | edge {a b : V} (h : G a b) : Can G S a b
  | step {a v b : V} (h : G a v) (hv : v ∈ S) (tail : Can G S v b) : Can G S a b

theorem Can.mono (h : Can G S a b) (hs : S ⊆ T) : Can G T a b := by
  induction h with
  | refl => exact .refl _
  | edge he => exact .edge he
  | step he hv _ ih => exact .step he (hs hv) ih

theorem Can.join (h : Can G S a v) (hv : v ∈ S) (k : Can G S v b) : Can G S a b := by
  induction h with
  | refl => exact k
  | edge he => exact .step he hv k
  | step he hx _ ih => exact .step he hx (ih hv k)

variable [DecidableEq V]

theorem Can.first (h : Can G S a b) (v : V) : Can G (S.erase v) a b ∨
    Can G (S.erase v) a v ∧ Can G S v b := by
  induction h with
  | refl => exact .inl (.refl _)
  | edge he => exact .inl (.edge he)
  | @step a x b he hx tail ih =>
    by_cases e : x = v
    · subst x
      exact .inr ⟨.edge he, tail⟩
    have hx' := Finset.mem_erase.mpr ⟨e, hx⟩
    rcases ih with h' | ⟨h', k⟩
    · exact .inl (.step he hx' h')
    · exact .inr ⟨.step he hx' h', k⟩

theorem Can.last (h : Can G S a b) (v : V) : Can G (S.erase v) a b ∨ Can G (S.erase v) v b := by
  induction h with
  | refl => exact .inl (.refl _)
  | edge he => exact .inl (.edge he)
  | @step a x b he hx _ ih =>
    rcases ih with k | k
    · by_cases e : x = v
      · subst x
        exact .inr k
      exact .inl (.step he (Finset.mem_erase.mpr ⟨e, hx⟩) k)
    · exact .inr k

theorem Can.split (h : Can G S a b) (v : V) : Can G (S.erase v) a b ∨
    Can G (S.erase v) a v ∧ Can G (S.erase v) v b := by
  rcases h.first v with k | ⟨ha, hb⟩
  · exact .inl k
  · exact .inr ⟨ha, (hb.last v).elim id id⟩

/-- Cutting endpoints alone is ineffective, even if walks may revisit them. -/
theorem Can.trim (h : Can G S a b) : Can G ((S.erase a).erase b) a b := by
  have k : Can G (S.erase a) a b := (h.last a).elim id id
  exact (k.first b).elim id And.left

/-- Add all shortcuts through low vertices, retaining the original endpoint labels. -/
def close (G : V → V → Prop) (low : Finset V) : V → V → Prop := Can G low

theorem Can.expand {low : Finset V} (h : Can (close G low) S a b) : Can G (S ∪ low) a b := by
  induction h with
  | refl => exact .refl _
  | edge he => exact Can.mono he Finset.subset_union_right
  | step he hv _ ih =>
    exact (Can.mono he Finset.subset_union_right).join (Finset.mem_union_left _ hv) ih

theorem Can.compress (h : Can G S a b) (low : Finset V) :
    Can (close G low) (S \ low) a b := by
  suffices ∀ x, Can G low x a → (x = a ∨ a ∈ low) → Can (close G low) (S \ low) x b from
    this a (.refl _) (.inl rfl)
  induction h with
  | refl => exact fun _ h _ => .edge h
  | edge he =>
    intro x p hx
    rcases hx with rfl | hl
    · exact .edge (.edge he)
    · exact .edge (p.join hl (.edge he))
  | @step a v b he hv _ ih =>
    intro x p hx
    have k : Can G low x v := by
      rcases hx with rfl | hl
      · exact .edge he
      · exact p.join hl (.edge he)
    by_cases e : v ∈ low
    · exact ih x k (.inr e)
    · exact .step k (Finset.mem_sdiff.mpr ⟨hv, e⟩) (ih v (.refl _) (.inl rfl))

/-- Executable recursion over the list of permitted pivots. -/
def check (G : V → V → Prop) [DecidableRel G] : List V → V → V → Bool
  | [], a, b => decide (a = b ∨ G a b)
  | v :: vs, a, b => check G vs a b || (check G vs a v && check G vs v b)

theorem check_iff [DecidableRel G] (vs : List V) (a b : V) :
    check G vs a b = true ↔ Can G vs.toFinset a b := by
  induction vs generalizing a b with
  | nil =>
    simp only [check, decide_eq_true_eq, List.toFinset_nil]
    constructor
    · rintro (rfl | h)
      · exact .refl _
      · exact .edge h
    · intro h
      cases h with
      | refl => exact .inl rfl
      | edge he => exact .inr he
      | step _ h _ => simp at h
  | cons v vs ih =>
    simp only [check, Bool.or_eq_true, Bool.and_eq_true, ih, List.toFinset_cons]
    constructor
    · rintro (h | ⟨h, k⟩)
      · exact h.mono (Finset.subset_insert _ _)
      · exact (h.mono (Finset.subset_insert _ _)).join (Finset.mem_insert_self _ _)
          (k.mono (Finset.subset_insert _ _))
    · intro h
      have sub : (insert v vs.toFinset).erase v ⊆ vs.toFinset := by
        intro x hx
        exact (Finset.mem_insert.mp (Finset.mem_erase.mp hx).2).resolve_left
          (Finset.mem_erase.mp hx).1
      rcases h.split v with h' | ⟨h', k⟩
      · exact .inl (h'.mono sub)
      · exact .inr ⟨h'.mono sub, k.mono sub⟩

end Directed
