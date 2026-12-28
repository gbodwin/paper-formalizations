import RestorableShortestPaths.ClusterFlood

/-! # Recovering a parent for seed distribution from the local flood

The numeric label decreases by exactly n at a chosen neighbor, preserving
the center identifier modulo n. This gives a forest of depth at most the
number of flood rounds. Nodes can choose a port after exchanging final labels.
-/

namespace RestorableShortestPaths.Schedule.Padding.Flood

variable {n q : Nat} [NeZero n] {N : Ports n} {G : Graph (Fin n)}

def identifier (x : Nat) : Fin n := ⟨x%n,Nat.mod_lt _ (NeZero.pos _)⟩

def parent (N : Ports n) (x : Fin n → Nat) (v : Fin n) : Option (Fin n) :=
  if identifier (x v) = v then none else
    let t := (N v).filter fun u => x u+n = x v
    if h : t.Nonempty then some (t.min' h) else none

def labels (N : Ports n) (b : Nat) (a : Delays n q) :=
  run N n (label b a) (b*q.log2)

omit [NeZero n] in
theorem neighbor (hN : ∀ v u, u ∈ N v ↔ G.adj v u) (b : Nat) (a : Delays n q)
    {v u : Fin n} (hu : u ∈ N v) : labels N b a v ≤ labels N b a u+n := by
  obtain ⟨i,p,hp,_,he⟩ := witness (b := n) (s := label b a) hN u (b*q.log2)
  change labels N b a u = _ at he
  have hh := finished (s := label b a) (R := b*q.log2) hN (label_bound b a)
    (Walk.cons ((hN v u).mp hu) hp)
  rw [he]
  simpa only [labels,List.length_cons,Nat.succ_mul,← Nat.add_assoc] using hh

theorem descent (hN : ∀ v u, u ∈ N v ↔ G.adj v u) (b : Nat) (a : Delays n q) (v : Fin n) :
    let x := labels N b a
    identifier (x v) = v ∨ ∃ u ∈ N v, x u+n = x v := by
  intro x
  obtain ⟨i,p,hp,_,he⟩ := witness (b := n) (s := label b a) hN v (b*q.log2)
  change x v = _ at he
  cases hp with
  | nil =>
    left
    apply Fin.ext
    simp [identifier,he,label,Nat.add_mod,Nat.mod_eq_of_lt v.isLt]
  | @cons _ u _ p huv hw =>
    right
    have hu := (hN _ _).mpr huv
    refine ⟨u,hu,Nat.le_antisymm ?_ (neighbor hN b a hu)⟩
    have hh := finished (s := label b a) hN (label_bound b a) hw
    change x u ≤ _ at hh
    rw [he,List.length_cons,Nat.succ_mul,← Nat.add_assoc]
    exact Nat.add_le_add_right hh _

theorem parent_spec (hN : ∀ v u, u ∈ N v ↔ G.adj v u) (b : Nat) (a : Delays n q) (v : Fin n) :
    let x := labels N b a
    match parent N x v with
    | none => identifier (x v) = v
    | some u => u ∈ N v ∧ x v / n = x u / n + 1 ∧ identifier (n := n) (x v) = identifier (x u) := by
  intro x
  by_cases h : identifier (x v) = v
  · simp only [parent,ite_eq_left h]
    exact h
  ·
    obtain ⟨u,hu,he⟩ := (descent hN b a v).resolve_left h
    let t := (N v).filter fun u => x u+n = x v
    have hne : t.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨hu,he⟩⟩
    have hpar : parent N x v = some (t.min' hne) := by
      unfold parent
      rw [ite_eq_right h]
      exact dite_eq_left hne
    rw [hpar]
    have hh := Finset.mem_filter.mp (Finset.min'_mem t hne)
    refine ⟨hh.1,?_,?_⟩
    · rw [← hh.2,Nat.add_div_right _ (NeZero.pos _)]
    · apply Fin.ext
      simp only [identifier,← hh.2,Nat.add_mod_right]

theorem depth_bound (N : Ports n) (b : Nat) (a : Delays n q) (v : Fin n) :
    labels N b a v / n ≤ b*q.log2 := by
  have he := (below_initial N n (label b a) (b*q.log2) v).trans_lt (label_bound b a v)
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr he)

end RestorableShortestPaths.Schedule.Padding.Flood
