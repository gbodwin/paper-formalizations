import Spanning.Forest
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The deterministic part of the exit argument, printed pp. 7–9.
Each edge is counted once at the scale of its smaller endpoint component. -/
namespace Spanning.State
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {s t : State V}

def block (s : State V) (x : V) := univ.filter fun y => s.label y = s.label x
def mass (s : State V) (x : V) := (s.block x).card
def smaller (s : State V) (e : V × V) := min (s.mass e.1) (s.mass e.2)

@[simp] theorem mem_block {x y : V} : y ∈ s.block x ↔ s.label y = s.label x := by
  simp [block]

theorem mass_pos (s : State V) (x : V) : 0 < s.mass x :=
  card_pos.mpr ⟨x,mem_block.mpr rfl⟩

theorem mass_eq {x y : V} (h : s.label x = s.label y) : s.mass x = s.mass y := by
  simp [mass,block,h]

theorem growth (s : State V) (e : V × V) (x : V) : s.mass x ≤ (s.merge e).mass x :=
  card_le_card fun _ hy => mem_block.mpr (s.merge_coarser e (mem_block.mp hy))

theorem unchanged (s : State V) (e : V × V) {x : V} (h : s.mass x < s.smaller e) :
    (s.merge e).mass x = s.mass x := by
  have n1 : s.label x ≠ s.label e.1 := fun eq =>
    (Nat.not_le_of_lt h) (by rw [mass_eq eq]; exact min_le_left _ _)
  have n2 : s.label x ≠ s.label e.2 := fun eq =>
    (Nat.not_le_of_lt h) (by rw [mass_eq eq]; exact min_le_right _ _)
  have eq : (s.merge e).block x = s.block x := by
    ext y
    simp only [mem_block,merge,ite_eq_right n2]
    split
    · rename_i he
      simp [he,n1.symm,n2.symm]
    · rfl
  exact congrArg card eq

/-- Suffixes of traces where only components above the cutoff may be merged. -/
inductive Later (cutoff : ℕ) : State V → State V → Prop
| done (s : State V) : Later cutoff s s
| next {s t : State V} {e : V × V} :
    cutoff ≤ s.smaller e → Later cutoff (s.merge e) t → Later cutoff s t

variable {a : ℕ}
theorem Later.coarse (l : Later a s t) {x y : V} (h : s.label x = s.label y) :
    t.label x = t.label y := by
  induction l with
  | done => exact h
  | next _ _ ih => exact ih (merge_coarser _ _ h)

theorem Later.floor (l : Later a s t) (x : V) :
    min (s.mass x) a = min (t.mass x) a := by
  induction l with
  | done => rfl
  | @next u v e he _ ih =>
    rw [← ih]
    by_cases h : u.mass x < a
    · rw [unchanged u e (lt_of_lt_of_le h he)]
    · have le := Nat.le_of_not_lt h
      rw [min_eq_right le,min_eq_right (le_trans le (growth u e x))]

theorem Later.scale (l : Later a s t) (e : V × V) (h : t.smaller e < a) :
    s.smaller e = t.smaller e := by
  have x := l.floor e.1
  have y := l.floor e.2
  unfold smaller at *
  omega

def successes (G : Graph V) (s : State V) (b : ℕ) :=
  G.filter fun e => s.label e.1 ≠ s.label e.2 ∧ 2^b ≤ s.smaller e ∧ s.smaller e < 2^(b+1)

theorem scale_exists {m L : ℕ} (p : 0 < m) (lt : m < 2^L) :
    ∃ b < L, 2^b ≤ m ∧ m < 2^(b+1) := by
  induction L with
  | zero => simp at lt; omega
  | succ L ih =>
    by_cases h : m < 2^L
    · obtain ⟨b,hb,t⟩ := ih h
      exact ⟨b, Nat.lt_succ_of_lt hb, t⟩
    · exact ⟨L,Nat.lt_succ_self _,Nat.le_of_not_lt h,lt⟩

theorem cover {G : Graph V} {L : ℕ} (n : Fintype.card V ≤ 2^L)
    (exit : ℕ → State V) (suffix : ∀ b < L, Later (2^(b+1)) (exit b) t) :
    output G t ⊆ t.saved ∪ (range L).biUnion (fun b => successes G (exit b) b) := by
  intro e he
  obtain ⟨hg,hs|ne⟩ := mem_output.mp he
  · exact mem_union_left _ hs
  apply mem_union_right
  have strict : t.mass e.1 < Fintype.card V := by
    change (t.block e.1).card < Fintype.card V
    rw [← card_univ]
    exact card_lt_card ⟨subset_univ _,fun h =>
      ne (mem_block.mp (h (mem_univ e.2))).symm⟩
  have pos : 0 < t.smaller e := lt_min (mass_pos _ _) (mass_pos _ _)
  obtain ⟨b,hb,lo,hi⟩ := scale_exists pos
    (lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le strict n))
  have l := suffix b hb
  refine mem_biUnion.mpr ⟨b,mem_range.mpr hb,mem_filter.mpr ⟨hg,
    fun eq => ne (l.coarse eq),?_⟩⟩
  rw [l.scale e hi]
  exact ⟨lo,hi⟩

/-- Conditional deterministic implication only. The probability of the exit
hypothesis belongs to Lemma 2.3. The integer allowance may be zero. -/
theorem size_at_exits {G : Graph V} {L M : ℕ} (h : Built G t)
    (n : Fintype.card V ≤ 2^L) (exit : ℕ → State V)
    (suffix : ∀ b < L, Later (2^(b+1)) (exit b) t)
    (good : ∀ b < L, (successes G (exit b) b).card ≤ M) :
    (output G t).card ≤ Fintype.card V - 1 + L*M := by
  apply le_trans (card_le_card (cover n exit suffix))
  apply le_trans (card_union_le _ _)
  apply Nat.add_le_add h.forest_bound
  simpa only [card_range] using card_biUnion_le_card_mul (range L)
    (fun b => successes G (exit b) b) M (fun b hb => good b (mem_range.mp hb))

end Spanning.State
