import Spanning.Process

/-! Per-bucket sample budget of Lemma 2.2. The potential counts all vertices
strictly below the next scale. Every useful merge removes at least 2^b of them. -/
namespace Spanning.State
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V} {s : State V}
  {b : ℕ} {e : V × V}

theorem combined (ne : s.label e.1 ≠ s.label e.2) :
    s.mass e.1 + s.mass e.2 ≤ (s.merge e).mass e.1 := by
  have dis : Disjoint (s.block e.1) (s.block e.2) := by
    rw [disjoint_left]
    intro x a c
    exact ne ((mem_block.mp a).symm.trans (mem_block.mp c))
  unfold mass
  rw [← card_union_of_disjoint dis]
  apply card_le_card
  intro x hx
  rcases mem_union.mp hx with h|h
  · exact mem_block.mpr (merge_coarser _ _ (mem_block.mp h))
  · apply mem_block.mpr
    simp [merge,mem_block.mp h,ne]

def low (s : State V) (b : ℕ) := univ.filter fun x => s.mass x < 2^(b+1)

theorem low_drop (he : e ∈ successes G s b) :
    ((s.merge e).low b).card + 2^b ≤ (s.low b).card := by
  obtain ⟨_,ne,lo,hi⟩ := mem_filter.mp he
  have big : 2^(b+1) ≤ (s.merge e).mass e.1 := by
    apply le_trans _ (combined ne)
    unfold smaller at lo
    rw [pow_succ]
    omega
  have h : ∃ x, s.active b x ∧ (s.merge e).label x = (s.merge e).label e.1 := by
    unfold smaller at lo hi
    by_cases h : s.mass e.1 < 2^(b+1)
    · exact ⟨e.1,⟨by omega,h⟩,rfl⟩
    · exact ⟨e.2,⟨by omega,by omega⟩,by simp [merge,ne]⟩
  obtain ⟨x,⟨xlo,xhi⟩,eq⟩ := h
  have sub : (s.merge e).low b ∪ s.block x ⊆ s.low b := by
    intro y hy
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_union.mp hy with m|m
    · exact lt_of_le_of_lt (growth _ _ _) (mem_filter.mp m).2
    · rwa [mass_eq (mem_block.mp m)]
  have dis : Disjoint ((s.merge e).low b) (s.block x) := by
    rw [disjoint_left]
    intro y a c
    have eq' := (merge_coarser s e (mem_block.mp c)).trans eq
    exact (Nat.not_lt_of_ge big) (mass_eq eq' ▸ (mem_filter.mp a).2)
  have bound := card_le_card sub
  rw [card_union_of_disjoint dis] at bound
  exact le_trans (Nat.add_le_add_left xlo _) bound

def credits (L : ℕ) (z : RunState V) :=
  (L-z.b) * (2*Fintype.card V) + (z.cur.low z.b).card

theorem charge_advance {z : RunState V} {L : ℕ} (lt : z.b < L)
    (short : 2^(L-1) ≤ Fintype.card V) :
    credits L (advance z) + 2^z.b ≤ credits L z := by
  have h := le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show z.b ≤ L-1 by omega)) short
  have c := card_le_univ (z.cur.low (z.b+1))
  simp only [credits,advance]
  rw [show L-z.b = (L-(z.b+1))+1 by omega,Nat.succ_mul (L-(z.b+1))]
  omega

theorem charge_change {z : RunState V} {L : ℕ}
    (he : e ∈ successes G z.cur z.b) :
    credits L (change z e) + 2^z.b ≤ credits L z := by
  simp only [credits,change,Nat.add_assoc]
  exact Nat.add_le_add_left (low_drop he) _

theorem charge_tape {z : RunState V} {L m : ℕ} (lt : z.b < L)
    (short : 2^(L-1) ≤ Fintype.card V) (w : Fin m → V × V) :
    credits L (take z (first (successes G z.cur z.b) w)) + 2^z.b ≤ credits L z := by
  cases h : first (successes G z.cur z.b) w with
  | none => exact charge_advance lt short
  | some e => exact charge_change (first_some h)

end Spanning.State
