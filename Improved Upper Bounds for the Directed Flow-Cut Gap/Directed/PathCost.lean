import Directed.Bits
namespace Directed.Cost
open Program Witness Finset

variable {V : Type} [LinearOrder V] [Fintype V]
    {G : V → V → Prop} [DecidableRel G] {S : Finset V} {u : V → ℚ}
    {a b : V} {l : List V} {k : ℕ}

theorem span (e : dp G S u b k a = some l) : l.length ≤ k := by
  induction k generalizing a l with
  | zero =>
    simp [dp,dpt,cache_eq,direct,ite_eq_iff] at e
    simp [e.2]
  | succ k ih =>
    rw [dp_step] at e
    rcases mem_choices.mp ((least_spec _ _).1 _ e) with ⟨_,rfl⟩ | ⟨x,_,_,t,ht,rfl⟩
    · simp
    · simpa using ih ht

theorem candidates (G : V → V → Prop) [DecidableRel G] (S : Finset V) (u : V → ℚ)
    (a b : V) (k : ℕ) :
    let L := choices G S b (dp G S u b k) a
    L.length ≤ Fintype.card V+1 ∧ ∀ l ∈ L, l.length ≤ k+1 := by
  constructor
  · unfold choices
    rw [List.length_append]
    refine (Nat.add_le_add (show (direct G b a).toList.length ≤ 1 by cases direct G b a <;> simp)
      (List.length_filterMap_le _ _)).trans ?_
    simp [Nat.add_comm,card_le_univ]
  · intro l h
    rcases mem_choices.mp h with ⟨_,rfl⟩ | ⟨x,_,_,t,ht,rfl⟩
    · simp
    · simpa using span ht

/-- Count the candidate comparisons in one full shortest-path table. -/
def comparisons (G : V → V → Prop) [DecidableRel G] (S : Finset V) (u : V → ℚ) (b : V) :=
  ∑ k ∈ range (Fintype.card V), ∑ a : V,
    ((choices G S b (dp G S u b k) a).length - 1)

theorem comparisons_le (G : V → V → Prop) [DecidableRel G] (S : Finset V) (u : V → ℚ)
    (b : V) : comparisons G S u b ≤ Fintype.card V ^ 3 := by
  unfold comparisons
  calc
    _ ≤ ∑ _ ∈ range (Fintype.card V), ∑ _ : V, Fintype.card V := by
      apply sum_le_sum
      intro k _
      apply sum_le_sum
      intro a _
      exact Nat.sub_le_iff_le_add.mpr (candidates G S u a b k).1
    _ = _ := by simp; ring

/-- Coupled evaluation of fill with one charge per call to best. -/
def filling (G : V → V → Prop) [DecidableRel G] (U : Finset V) (w d : V → ℚ)
    (a b : V) (B ε : ℚ) : ℕ → Finset V → Finset V × ℕ
  | 0,D => (D,0)
  | n+1,D =>
    match best G U (penalty w D) a b with
    | none => (D,1)
    | some t =>
      if len (penalty w D) t < 1/4 then
        let z := select d w D B ε 0 (-B) t
        let y := filling G U w d a b B ε n (z.toFinset ∪ D)
        (y.1,y.2+1)
      else (D,1)

theorem filling_spec (G : V → V → Prop) [DecidableRel G] (U : Finset V) (w d : V → ℚ)
    (a b : V) (B ε : ℚ) (n : ℕ) (D : Finset V) :
    let r := filling G U w d a b B ε n D
    r.1 = fill G U w d a b B ε n D ∧ r.2 ≤ n := by
  induction n generalizing D with
  | zero => simp [filling,fill]
  | succ n ih =>
    rw [fill,filling]
    cases best G U (penalty w D) a b with
    | none => simp
    | some t =>
      by_cases h : len (penalty w D) t < 1/4
      · simp only [h,↓reduceIte,Nat.add_le_add_iff_right]
        exact ih _
      · simp only [h,↓reduceIte]; simp
end Directed.Cost
