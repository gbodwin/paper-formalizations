import Directed.Flow

namespace Directed
open Finset
variable {V : Type} {G : V → V → Prop} {a b : V} {l : List V} {S : Finset V}

/-- The list contains just the internal vertices, in traversal order. -/
inductive Trace (G : V → V → Prop) : V → V → List V → Prop
  | stay (a : V) : Trace G a a []
  | edge {a b : V} (e : G a b) : Trace G a b []
  | step {a b x : V} {l : List V} (e : G a x) (h : Trace G x b l) : Trace G a b (x :: l)

def Simple (G : V → V → Prop) (a b : V) (l : List V) :=
  Trace G a b l ∧ l.Nodup ∧ a ∉ l ∧ b ∉ l ∧ (a = b → l = [])

theorem Trace.can (h : Trace G a b l) (hs : ∀ x ∈ l, x ∈ S) : Can G S a b := by
  induction h with
  | stay => exact .refl _
  | edge e => exact .edge e
  | step e _ ih =>
    exact .step e (hs _ List.mem_cons_self) (ih fun x hx => hs x (List.mem_cons_of_mem _ hx))

theorem Can.simple {S : Finset V} {a b : V} (h : Can G S a b) : ∃ l, Simple G a b l ∧ ∀ x ∈ l, x ∈ S := by
  classical
  by_cases e : a = b
  · subst b
    exact ⟨[],⟨.stay a,by simp⟩,by simp⟩
  have ht := h.trim
  cases ht with
  | refl => contradiction
  | edge he => exact ⟨[],⟨.edge he,by simp⟩,by simp⟩
  | step he hv tail =>
    rename_i v
    let U := (S.erase a).erase b
    have hsub : U ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have hsm : (U.erase v).card < S.card :=
      lt_of_lt_of_le (card_erase_lt_of_mem hv) (card_le_card hsub)
    have ht' : Can G (U.erase v) v b := (tail.last v).elim id id
    obtain ⟨l,⟨hl,hn,_,_,_⟩,hs⟩ := Can.simple ht'
    have sub : ∀ x ∈ v :: l, x ∈ U := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h'
      · exact hv
      · exact (mem_erase.mp (hs x h')).2
    refine ⟨v :: l, ⟨.step he hl, List.nodup_cons.mpr
      ⟨fun h' => (mem_erase.mp (hs v h')).1 rfl, hn⟩, ?_, ?_, fun h' => (e h').elim⟩,
      fun x hx => hsub (sub x hx)⟩
    · exact fun hx => (mem_erase.mp (mem_erase.mp (sub a hx)).2).1 rfl
    · exact fun hx => (mem_erase.mp (sub b hx)).1 rfl
termination_by S.card

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {w c : V → K}

theorem far_simple [DecidableEq V] (hw : ∀ x, 0 ≤ w x) :
    Far G w a b ↔ ∀ l, Simple G a b l → 1 ≤ ∑ x ∈ l.toFinset, w x := by
  constructor
  · exact fun h l hs => h _ (hs.1.can fun _ hx => List.mem_toFinset.mpr hx)
  · intro h S hs
    obtain ⟨l,hl,hsub⟩ := hs.simple
    exact (h l hl).trans (sum_le_sum_of_subset_of_nonneg
      (fun x hx => hsub x (List.mem_toFinset.mp hx)) (fun x _ _ => hw x))

omit [IsStrictOrderedRing K] in
theorem cuts_simple {X : Finset V} :
    Cuts G w X ↔ ∀ a b, Far G w a b → ∀ l, Simple G a b l → ∃ x ∈ l, x ∈ X := by
  classical
  constructor
  · intro h a b hf l hl
    obtain ⟨x,hx,hx'⟩ := h _ _ hf l.toFinset (hl.1.can fun _ hx => List.mem_toFinset.mpr hx)
    exact ⟨x,List.mem_toFinset.mp hx,hx'⟩
  · intro h a b hf S hs
    obtain ⟨l,hl,hsub⟩ := hs.simple
    obtain ⟨x,hx,hx'⟩ := h a b hf l hl
    exact ⟨x,hsub x hx,hx'⟩

end Directed
