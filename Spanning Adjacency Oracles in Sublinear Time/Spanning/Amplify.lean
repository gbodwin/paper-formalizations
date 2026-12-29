import Spanning.Certificate
import Spanning.Tail

/-! Printed p. 9, alternative argument. The only probabilistic input is the
explicit bound on the *sum* of crossing counts over equally likely outcomes.
No external theorem is assumed globally. -/
namespace Spanning.Out
open Finset
open Classical
noncomputable def crossing {V : Type} (G H : Graph V) : Graph V :=
  G.filter fun e => ¬ Reach H e.1 e.2

variable {V A : Type} [DecidableEq V] [Fintype V] [DecidableEq A] {G H J : Graph V}

omit [DecidableEq V] [Fintype V] in
theorem anti (G : Graph V) (h : H ⊆ J) : crossing G J ⊆ crossing G H := by
  intro e he
  obtain ⟨g,miss⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨g,fun r => miss (r.mono h)⟩

def combined {r : ℕ} (sample : A → Graph V) (w : Fin r → A) :=
  univ.biUnion fun i => sample (w i)

omit [Fintype V] [DecidableEq A] in
theorem inside {r : ℕ} (sample : A → Graph V) (w : Fin r → A) (i : Fin r) :
    sample (w i) ⊆ combined sample w :=
  fun _ he => mem_biUnion.mpr ⟨i,mem_univ _,he⟩

omit [Fintype V] [DecidableEq A] in
theorem markov (E : Finset A) (X : A → ℕ) (M : ℕ)
    (avg : 2 * (∑ a ∈ E, X a) ≤ E.card * (M+1)) :
    2 * (E.filter fun a => M < X a).card ≤ E.card := by
  let B := E.filter fun a => M < X a
  have h : B.card * (M+1) ≤ ∑ a ∈ B, X a := by
    simpa using sum_le_sum (s := B) (f := fun _ => M+1) (g := X)
      (fun _ ha => (mem_filter.mp ha).2)
  have k : (∑ a ∈ B, X a) ≤ ∑ a ∈ E, X a :=
    sum_le_sum_of_subset (filter_subset _ _)
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos M)
  rw [Nat.mul_assoc]
  exact le_trans (Nat.mul_le_mul_left 2 (h.trans k)) avg

omit [Fintype V] [DecidableEq A] in
theorem amplified (G : Graph V) (E : Finset A) (sample : A → Graph V) (M r : ℕ)
    (avg : 2 * (∑ a ∈ E, (crossing G (sample a)).card) ≤ E.card * (M+1)) :
    2^r * ((tapes E r).filter fun w => M < (crossing G (combined sample w)).card).card
      ≤ (tapes E r).card := by
  let B := E.filter fun a => M < (crossing G (sample a)).card
  have h : 2 * B.card ≤ E.card := markov E _ M avg
  have sub : ((tapes E r).filter fun w => M < (crossing G (combined sample w)).card) ⊆
      tapes B r := by
    intro w hw
    obtain ⟨a,b⟩ := mem_filter.mp hw
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mp a i,
      lt_of_lt_of_le b (card_le_card (anti G (inside sample w i)))⟩
  apply le_trans (Nat.mul_le_mul_left _ (card_le_card sub))
  rw [tapes_card,tapes_card,← mul_pow]
  exact Nat.pow_le_pow_left h _

omit [Fintype V] in
theorem built_mono {s : State V} (sub : H ⊆ G) (a : State.Built H s) :
    State.Built G s := by
  induction a with
  | init => exact .init
  | add _ e ne ih => exact .add ih (sub e) ne

omit [Fintype V] in
theorem same_root {s : State V} (a : State.Built H s) {x y : V}
    (r : Reach s.saved x y) : s.label x = s.label y := by
  obtain ⟨_,w⟩ := r
  induction w with
  | nil => rfl
  | edge he => exact a.same _ he
  | rev _ ih => exact ih.symm
  | join _ _ i j => exact i.trans j

/-- One forest of the union is enough. A good repetition need not be found. -/
theorem extract (sub : H ⊆ G) :
    ∃ s : State V, Spans H s.saved ∧ Spans G (State.output G s) ∧
      (State.output G s).card ≤ Fintype.card V - 1 + (crossing G H).card := by
  obtain ⟨s,b,h⟩ := forest_exists H
  refine ⟨s,h,State.lemma_2_4 (built_mono sub b),?_⟩
  have c : State.output G s ⊆ s.saved ∪ crossing G H := by
    intro e he
    obtain ⟨eg,yes|ne⟩ := State.mem_output.mp he
    · exact mem_union_left _ yes
    · exact mem_union_right _ (mem_filter.mpr ⟨eg,
        fun r => ne (same_root b ((h.2 _ _).mp r))⟩)
  exact (card_le_card c).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right b.forest_bound _))

end Spanning.Out
