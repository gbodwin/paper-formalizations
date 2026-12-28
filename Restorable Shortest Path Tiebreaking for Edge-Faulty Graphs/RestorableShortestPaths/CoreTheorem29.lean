import RestorableShortestPaths.CoreAlgorithm

/-!
# Algorithm 1 work, Theorems 3 and 29

The exact-arithmetic RAM and integer widths are documented in CoreWidth.
The directory stores a default hop distance and exceptions on a reference
path. Two source-addressed probes and two possible endpoint probes suffice
for any triple. An additional explicit output scan is accounted for in
CoreAlgorithm. Reading an empty source-list header is constant overhead.
-/

namespace RestorableShortestPaths.BFS

open Replacement

universe u v
variable {V : Type u} [DecidableEq V] {G : Graph V} {w : Arc V → Int}
    {π : Scheme V} {net : Network V} {E : Route V} {m : Nat}

/-- Flatten layers and view one parent pointer per reached vertex. -/
def extraction (r : History V) : Nat :=
  r.levels.length + 2*(r.levels.map List.length).sum

/-- One directory write, two extractions, concatenation, symmetrization
and the actual invocation of the interval routine. -/
def pairWork (n : Nat) (r q : Cached V) : Nat :=
  1 + extraction r.2 + extraction q.2 +
    (treeArcs r.2).length + 2*((treeArcs r.2).length + (treeArcs q.2).length) +
    solveWork n q.1 r.2 q.2 (pairArcs r.2 q.2)

def pairBudget (n : Nat) := 11*n + 3 + pairBound n (4*n)

theorem pair_work [Fintype V] (hg : Generated G w π) (hn : Represents G w net) (s t : V) :
    let n := Fintype.card V
    pairWork n (s,track net s n) (t,track net t n) ≤ pairBudget n := by
  let n := Fintype.card V
  have hs := track_level_work hg hn s n
  have ht := track_level_work hg hn t n
  have h₁ := tree_length hg hn s
  have h₂ := tree_length hg hn t
  have hlen := pair_length hg hn s t
  have hbound := Nat.mul_le_mul_right (2 + 4*(n.log2+1)) hlen
  have hw := solve_work hg hn s t (pairArcs (track net s n) (track net t n))
  dsimp only [pairWork,extraction,pairBudget,pairBound,n,track_length] at *
  rw [track_length,track_length]
  omega

theorem sum_map_bound {A : Type v} (l : List A) (f : A → Nat) (b : Nat)
    (h : ∀ a ∈ l, f a ≤ b) : (l.map f).sum ≤ l.length*b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.forall_mem_cons.mp h
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    exact Nat.add_comm _ _ ▸ Nat.add_le_add (ih hl) ha

/-- The input cache contains each source once for a list without
duplicates. A source visit includes n initialization slots, a store of
its result and the search work. A second visit initializes its output
row and runs the inner loop on the same cache. -/
def loops (n : Nat) (trees : List (Cached V)) : Nat :=
  n + (trees.map fun r => (n + 1 + r.2.work)).sum +
    (trees.map fun r => n + 1 + (trees.map (pairWork n r)).sum).sum

theorem loops_bound [Fintype V] (hg : Generated G w π) (hn : Represents G w net)
    (hv : volume net = 2*m) (S : List V) :
    let n := Fintype.card V
    let σ := S.length
    loops n (cache n net S) ≤
      n + σ * (3*n + 2 + 4*m) + σ * (n + 1 + σ * pairBudget n) := by
  let n := Fintype.card V
  let trees := cache n net S
  have len : trees.length = S.length := by simp [trees,cache]
  have mem (r : Cached V) (h : r ∈ trees) : ∃ s, r = (s,track net s n) := by
    obtain ⟨s,_,hs⟩ := List.mem_map.mp h
    exact ⟨_,hs.symm⟩
  have h₁ := sum_map_bound trees (fun r => n + 1 + r.2.work) (3*n + 2 + 4*m) (by
    intro r hr
    obtain ⟨s,rfl⟩ := mem r hr
    have h := track_work hg hn s n
    rw [hv] at h
    change n + 1 + (track net s n).work ≤ _
    omega)
  have h₂ := sum_map_bound trees (fun r => n + 1 + (trees.map (pairWork n r)).sum)
      (n + 1 + S.length * pairBudget n) (by
    intro r hr
    obtain ⟨s,rfl⟩ := mem r hr
    apply Nat.add_le_add_left
    rw [← len]
    apply sum_map_bound
    intro q hq
    obtain ⟨t,rfl⟩ := mem q hq
    exact pair_work hg hn s t)
  rw [len] at h₁ h₂
  exact Nat.add_le_add (Nat.add_le_add_left h₁ _) h₂

/-- The same loop bound applies to any adjacency constructor with at
most n+3m setup visits. -/
def totalWork (n setup : Nat) (net : Network V) (S : List V) : Nat :=
  match S with
  | [] => 0
  | s::ss => setup + loops n (cache n net (s::ss))

def budget (n m σ : Nat) : Nat :=
  7*(σ*m) + σ*(σ*(32*n + 14 + 4*n*(2 + 4*(n.log2+1)) + n*(n.log2+3)))

theorem total_work [Fintype V] (hg : Generated G w π) (hn : Represents G w net)
    (hv : volume net = 2*m) {setup : Nat} (hc : setup ≤ Fintype.card V + 3*m) (S : List V) :
    let n := Fintype.card V
    totalWork n setup net S ≤ budget n m S.length := by
  cases S with
  | nil => exact Nat.zero_le _
  | cons s ss =>
    let n := Fintype.card V
    let σ := (s::ss).length
    have hσ : 1 ≤ σ := by simp [σ]
    have hle := Nat.add_le_add hc (loops_bound hg hn hv (s::ss))
    have upper (a : Nat) : a ≤ σ*a :=
      (Nat.one_mul _).symm.le.trans (Nat.mul_le_mul_right a hσ)
    have h₁ := upper (2*n + 3*m)
    have h₂ := Nat.mul_le_mul_left σ (upper (6*n + 3))
    have h₃ : 6*n + 3 + pairBudget n =
        32*n + 14 + 4*n*(2 + 4*(n.log2+1)) + n*(n.log2+3) := by
      unfold pairBudget pairBound
      omega
    apply Nat.le_trans hle
    change _ ≤ budget n m σ
    unfold budget
    rw [← h₃]

    change n + 3*m + (n + σ*(3*n + 2 + 4*m) + σ*(n + 1 + σ*pairBudget n)) ≤ _
    simp only [Nat.mul_add, Nat.mul_one] at h₁ h₂ ⊢
    rw [Nat.mul_left_comm σ 2,Nat.mul_left_comm σ 3] at h₁
    rw [Nat.mul_left_comm σ 6] at h₂
    rw [Nat.mul_left_comm σ 3,Nat.mul_left_comm σ 4,Nat.mul_left_comm σ 6]
    omega

def algorithmWork (n : Nat) (E : Route V) (S : List V) :=
  totalWork n (networkWork n E) (network E) S

/-- Theorems 3 and 29 for the compact reporting convention on the
exact-arithmetic RAM. The work bound includes the one-time construction
of exact directed weights, all source searches and all ordered pairs.
It has a linear σm term and a σ² n log(n+1) term. -/
theorem theorem29 [Fintype V] (h : Presentation G E) (S : List V) :
    let n := Fintype.card V
    let m := E.length
    let σ := S.length
    (∀ s t e, query (algorithm1 n E S) s t e =
      if s ∈ S ∧ t ∈ S then some (distance (G.delete e) s t) else none) ∧
    algorithmWork n E S ≤ budget n m σ ∧
    (materialize (algorithm1 n E S) S E).length = σ * (σ * m) := by
  obtain ⟨_,_,hg,_⟩ := network_generated h
  exact ⟨algorithm1_correct h S,
    total_work hg (network_represents h) (network_volume E) (network_work _ _).le S,
    materialize_length _ _ _⟩

end RestorableShortestPaths.BFS
