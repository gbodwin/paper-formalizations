import Oracle.DistanceLower

namespace Oracle
open SimpleGraph Finset Classical
noncomputable section
variable {V : Type} [Fintype V] {u v r : V} {k : ℕ} {G : SimpleGraph V}

/-- Indistinguishability with a spare vertex r excluded from the adversary's choices. -/
theorem adjacency_lower {P : SimpleGraph V → Prop} (uv : u ≠ v)
    (a : P (edge u v)) (b : ∀ w, w ≠ u → w ≠ v → w ≠ r → P (middle u w v))
    (query : Learns P (fun G => G.Adj u v) k) : Fintype.card V ≤ 3*k+3 := by
  have q : Learns P (fun H => if H.Adj u v then 1 else (0:ℕ)) k := by
    apply query.post
    intro H _ J _ e
    by_cases n : H.Adj u v
    · simp [e,n]
    · simp [e,n]
  obtain ⟨t,ht⟩ := q
  have sub : univ ⊆ insert u (insert v (insert r (mentioned (edge u v) t))) := by
    intro w _
    by_contra n
    simp only [mem_insert,not_or] at n
    obtain ⟨wu,wv,wr,m⟩ := n
    have e := agree uv wu wv t m
    have i : (edge u v).Adj u v := by simp [edge_adj,uv]
    have no : ¬ (middle u w v).Adj u v := by simp [middle,edge_adj,Ne.symm wv,Ne.symm wu]
    rw [ht _ (b w wu wv wr),ht _ a] at e
    simp [i,no] at e
  rw [← card_univ]
  apply (card_le_card sub).trans
  apply (card_insert_le _ _).trans
  apply (Nat.add_le_add_right (card_insert_le _ _) _).trans
  apply (Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) _) _).trans
  have := mention_size (edge u v) t
  omega

omit [Fintype V] in
theorem singleton_public (G : SimpleGraph V) (u : V) : Star G u {u} ∧
    SPG G u {u} = (fun _ _ => False) := by
  constructor
  · refine ⟨mem_singleton_self _,fun {x} h => ?_,?_⟩
    · rw [mem_singleton.mp h]
    intro y x hx p
    rw [mem_singleton.mp hx] at p
    exact mem_singleton.mpr (loop.mp p).symm
  · funext a b
    refine propext ⟨fun p => ?_,False.elim⟩
    exact p.2.2.1.ne ((mem_singleton.mp p.1).trans (mem_singleton.mp p.2.1).symm)

/-- Claim 11 cannot allow the second endpoint to be outside the known singleton. -/
theorem external_pair_lower (uv : u ≠ v)
    (query : Learns (fun H => Star H u {u} ∧ SPG H u {u} = (fun _ _ => False))
      (fun H => H.Adj u v) k) : Fintype.card V ≤ 3*k+3 :=
  adjacency_lower (r := u) uv (singleton_public _ _) (fun _ _ _ _ => singleton_public _ _) query

/-- Literal all-paths closure without a reachability premise. -/
def WeakStar (G : SimpleGraph V) (r : V) (X : Finset V) :=
  r ∈ X ∧ ∀ a v, v ∈ X → Bet G r a v → a ∈ X

omit [Fintype V] in
theorem weak_isolated (iso : ∀ x, ¬G.Adj r x) (u v : V) :
    WeakStar G r {r,u,v} := by
  refine ⟨by simp,fun a _ _ h => ?_⟩
  by_cases n : r = a
  · simp [n]
  obtain ⟨x,e,_⟩ := first h.1 n
  exact (iso x e).elim

/-- With vacuous closure alone, even a fixed three-element X may require
linearly many deterministic queries in the ambient vertex count. -/
theorem weak_star_lower (ru : r ≠ u) (rv : r ≠ v) (uv : u ≠ v)
    (query : Learns (fun H => WeakStar H r {r,u,v}) (induced {r,u,v}) k) :
    Fintype.card V ≤ 3*k+3 := by
  apply adjacency_lower (r := r) (P := fun H => WeakStar H r {r,u,v}) uv
  · apply weak_isolated
    intro x
    simp [edge_adj,ru,rv]
  · intro w _ _ wr
    apply weak_isolated
    intro x
    simp [middle,sup_adj,edge_adj,ru,rv,Ne.symm wr]
  · apply query.post
    intro H _ J _ eq
    simpa [induced] using (congrFun (congrFun eq u) v).symm

end
end Oracle
