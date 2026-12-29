import ReachabilityPreservers.Rate
namespace ReachabilityPreservers.Search
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V]

def step (G : Graph V) (A : Finset V) :=
  A ∪ ((G.filter (fun e => e.1 ∈ A)).image Prod.snd)

def loop (G : Graph V) : ℕ → Finset V → Finset V
  | 0, A => A
  | n+1, A => loop G n (step G A)

def fromNode (G : Graph V) (s : V) := loop G (Fintype.card V) {s}

omit [Fintype V] in
theorem extensive (G : Graph V) (A : Finset V) : A ⊆ step G A := subset_union_left

omit [Fintype V] in
theorem closure_eq (G : Graph V) (A : Finset V) (fix : step G A = A) (n : ℕ) :
    loop G n A = A := by
  induction n with
  | zero => rfl
  | succ n ih => rw [loop,fix,ih]

theorem stable (G : Graph V) (A : Finset V) (n : ℕ) (fuel : Fintype.card V ≤ A.card+n) :
    A ⊆ loop G n A ∧ step G (loop G n A) = loop G n A := by
  by_cases fix : step G A = A
  · rw [closure_eq G A fix]
    exact ⟨by rfl,fix⟩
  have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨extensive G A,Ne.symm fix⟩)
  cases n with
  | zero =>
    have := card_le_univ (step G A)
    omega
  | succ n =>
    obtain ⟨l,u⟩ := stable G (step G A) n (by omega)
    rw [loop]
    exact ⟨(extensive G A).trans l,u⟩
termination_by n

omit [Fintype V] in
theorem safe (G : Graph V) (s : V) (n : ℕ) (A : Finset V)
    (h : ∀ v ∈ A, Reach G s v) : ∀ v ∈ loop G n A, Reach G s v := by
  induction n generalizing A with
  | zero => exact h
  | succ n ih =>
    rw [loop]
    apply ih
    intro v hv
    rcases mem_union.mp hv with a|a
    · exact h _ a
    obtain ⟨⟨u,t⟩,m,rfl⟩ := mem_image.mp a
    exact (h _ (mem_filter.mp m).2).tail (mem_filter.mp m).1

theorem from_spec (G : Graph V) (s v : V) : v ∈ fromNode G s ↔ Reach G s v := by
  refine ⟨safe G s _ _ (fun x hx => by rw [mem_singleton.mp hx]) v,?_⟩
  obtain ⟨l,u⟩ := stable G {s} (Fintype.card V) (by omega)
  intro h
  induction h with
  | refl => exact l (mem_singleton_self _)
  | @tail a b _ m ih =>
    unfold fromNode
    rw [← u]
    exact mem_union_right _ (mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨m,ih⟩,rfl⟩)

def test (G H P : Graph V) : Bool :=
  decide (H ⊆ G ∧ ∀ z ∈ P, z.2 ∈ fromNode G z.1 → z.2 ∈ fromNode H z.1)

theorem test_spec (G H P : Graph V) : test G H P = true ↔ Preserves G H P := by
  simp [test,Preserves,from_spec]

def reduce (P : Graph V) : List (V × V) → Graph V → Graph V
  | [], G => G
  | e :: es, G => reduce P es (if test G (G.erase e) P then G.erase e else G)

theorem reduce_eq (P : Graph V) (es : List (V × V)) (G : Graph V) :
    reduce P es G = prune P es G := by
  induction es generalizing G with
  | nil => rfl
  | cons e es ih =>
    rw [reduce,ih,prune]
    congr 1
    by_cases h : Preserves G (G.erase e) P
    · simp [test_spec,mem_blocked,h]
    have m : e ∈ G := by
      by_contra z
      exact h (by rw [erase_eq_of_notMem z]; exact ⟨by rfl,fun _ _ => id⟩)
    simp [test_spec,mem_blocked,h,m]

def middle (G : Graph V) (p : V × V) :=
  univ.filter (fun v => v ∈ fromNode G p.1 ∧ p.2 ∈ fromNode G v)

theorem middle_eq (G : Graph V) : middle G = via G := by
  funext p
  ext v
  simp [middle,from_spec,mem_via]

end ReachabilityPreservers.Search
