import VFTEmulators.Travel
import VFTEmulators.Zig

namespace VFTEmulators
open Finset
open scoped ENNReal
noncomputable section
variable {V B : Type*} [DecidableEq V] [DecidableEq B] {G : Graph V} {J : Graph B}
    {W : Sym2 V → ℝ≥0∞} {k d f τ : ℕ} {π : B → V}
    {ρ : Sym2 B → ℕ} {F : Sym2 B → Finset V}
    {H : Sym2 B → Graph V} {p l r : List (Sym2 B)} {e : Sym2 B}

def Candidate (J : Graph B) (π : B → V) (ρ : Sym2 B → ℕ)
    (F : Sym2 B → Finset V) (k : ℕ) (p : List (Sym2 B)) :=
  ∃ q, SALA J π ρ F k q ∧ Piece ρ q p

theorem Candidate.children (h : Candidate J π ρ F k (l ++ e :: r))
    (top : ∀ a ∈ l ++ e :: r, ρ a ≤ ρ e) :
    Candidate J π ρ F k l ∧ Candidate J π ρ F k r := by
  obtain ⟨q,hq,pc⟩ := h
  exact ⟨⟨q,hq,.left pc top⟩,⟨q,hq,.right pc top⟩⟩

theorem Candidate.info (h : Candidate J π ρ F k p) :
    p.length ≤ k ∧ p.Nodup ∧ Zig ρ p ∧
    (∃ x y, Travel J x p y) ∧ (∀ a ∈ p, a ∈ J) ∧
    ∀ a ∈ p, Disjoint (support π p) (F a) := by
  obtain ⟨q,⟨⟨e,x,t⟩,_,avoid⟩,pc⟩ := h
  obtain ⟨len,nd,_,inside,_⟩ := alternating_info t
  obtain ⟨y,u⟩ := from_alternating t
  exact ⟨pc.infix.length_le.trans len.le,nd.sublist pc.infix.sublist,
    piece_zig (alternating_zig t) pc,u.infix pc.infix,
    fun a ha => inside _ (pc.infix.subset ha),
    fun a ha => (avoid _ (pc.infix.subset ha)).mono_left (support_mono π pc.infix.subset)⟩

theorem Candidate.simple (h : Candidate J π ρ F k p) (ne : p ≠ [])
    (record : GreedyRecord J π ρ F f k G W H) (hw : Set.InjOn ρ ↑J) :
    (support π p).card = p.length+1 := by
  obtain ⟨len,nd,_,⟨x,y,t⟩,inside,avoid⟩ := h.info
  have proj : p.toFinset ⊆ J := fun a ha => inside _ (List.mem_toFinset.mp ha)
  have inc := fun a (ha : a ∈ p.toFinset) => in_support π (List.mem_toFinset.mp ha)
  have sep := forcing_separates record proj (fun a ha b hb =>
    ⟨disjoint_left.mp (avoid a (List.mem_toFinset.mp ha)) (inc b hb).1,
      disjoint_left.mp (avoid a (List.mem_toFinset.mp ha)) (inc b hb).2⟩)
  have cnt := List.toFinset_card_of_nodup nd
  have someNode : (support π p).Nonempty := by
    cases p with
    | nil => contradiction
    | cons a p => exact ⟨_,(in_support π (List.mem_cons_self (a := a) (l := p))).1⟩
  have bound := (card_le_card (subset_insert _ _)).trans (t.bound π)
  have low := separated_forest (support π p) someNode inc sep
    (fun _ a _ b => hw (proj a) (proj b)) (cnt.le.trans len)
  omega

theorem Candidate.before (h : Candidate J π ρ F k (l ++ e :: r))
    (top : ∀ a ∈ l ++ e :: r, ρ a ≤ ρ e) (hw : Set.InjOn ρ ↑J) :
    ∀ a ∈ l ++ r, ρ a < ρ e := by
  obtain ⟨_,nd,_,_,inside,_⟩ := h.info
  intro a ha
  have m : a ∈ l ++ e :: r := by
    rcases List.mem_append.mp ha with m|m <;> simp [m]
  apply lt_of_le_of_ne (top a m)
  intro eq
  have same := hw (inside a m) (inside e (by simp)) eq
  subst a
  rcases List.mem_append.mp ha with le|ri
  · exact (List.nodup_append.mp nd).2.2 e le e (by simp) rfl
  exact (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1 ri

end
end VFTEmulators
