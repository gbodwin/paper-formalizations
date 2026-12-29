import Oracle.Lower

namespace Oracle
open SimpleGraph Finset Classical
noncomputable section
variable {V : Type} {G : SimpleGraph V} {u v w a b x y z : V} {k : ℕ}

def middle (u w v : V) := edge u w ⊔ edge w v

theorem reach_small (h : G.Reachable a b) (n : a ≠ b) (na : w ≠ a) (nb : w ≠ b)
    (choice : G = edge u v ∨ G = middle u w v) :
    (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  obtain ⟨x,i,_⟩ := first h n
  obtain ⟨y,j,_⟩ := first h.symm (Ne.symm n)
  rcases choice with rfl|rfl <;> simp only [middle,sup_adj,edge_adj] at i j <;> grind

theorem no_probe (uv : u ≠ v) (wu : w ≠ u) (wv : w ≠ v)
    (hx : w ≠ x) (hy : w ≠ y) (hz : w ≠ z)
    (choice : G = edge u v ∨ G = middle u w v) :
    Bet G x y z ↔ (x = y ∧ y = z) ∨
      (((x = u ∧ z = v) ∨ (x = v ∧ z = u)) ∧ (y = x ∨ y = z)) := by
  constructor
  · intro h
    by_cases n : x = z
    · subst z
      exact .inl ⟨loop.mp h,(loop.mp h).symm⟩
    have ends := reach_small (h.1.trans h.2.1) n hx hz choice
    refine .inr ⟨ends,?_⟩
    by_cases e : x = y
    · exact .inl e.symm
    have pair := reach_small h.1 e hx hy choice
    grind
  · have e : G.Reachable u v := by
      rcases choice with rfl|rfl
      · exact ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,uv⟩).reachable
      · have p : (middle u w v).Adj u w := by simp [middle,edge_adj,Ne.symm wu]
        have q : (middle u w v).Adj w v := by simp [middle,edge_adj,wv]
        exact p.reachable.trans q.reachable
    rintro (⟨rfl,rfl⟩ | ⟨p,h⟩)
    · simp
    have r : G.Reachable x z := by
      rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact e
      · exact e.symm
    rcases h with rfl|rfl
    · exact endpoint.mpr r
    · exact Bet.last r

def mentioned (G : SimpleGraph V) : {k : ℕ} → Tree V ℕ k → Finset V
  | _, .done _ => ∅
  | _, .ask x y z t f => insert x (insert y (insert z
      (if Bet G x y z then mentioned G t else mentioned G f)))

theorem mention_size (G : SimpleGraph V) (t : Tree V ℕ k) : (mentioned G t).card ≤ 3*k := by
  induction t with
  | done => simp [mentioned]
  | ask x y z t f it iw =>
    rw [mentioned]
    apply (card_insert_le _ _).trans
    apply (Nat.add_le_add_right (card_insert_le _ _) _).trans
    apply (Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) _) _).trans
    split <;> omega

theorem agree (uv : u ≠ v) (wu : w ≠ u) (wv : w ≠ v) (t : Tree V ℕ k)
    (miss : w ∉ mentioned (edge u v) t) : t.run (middle u w v) = t.run (edge u v) := by
  induction t with
  | done => rfl
  | ask x y z t f it iw =>
    simp only [mentioned,mem_insert,not_or] at miss
    obtain ⟨hx,hy,hz,h⟩ := miss
    have e : Bet (middle u w v) x y z ↔ Bet (edge u v) x y z :=
      (no_probe uv wu wv hx hy hz (.inr rfl)).trans (no_probe uv wu wv hx hy hz (.inl rfl)).symm
    rw [Tree.run,Tree.run,e]
    split <;> simp_all

/-- Section 1. Deterministic query lower bound even with reachable endpoints. -/
theorem distance_lower [Fintype V] (uv : u ≠ v)
    (q : Learns (fun G => G.Reachable u v) (fun G => G.dist u v) k) :
    Fintype.card V ≤ 3*k + 2 := by
  obtain ⟨t,ht⟩ := q
  have sub : univ ⊆ insert u (insert v (mentioned (edge u v) t)) := by
    intro w _
    by_contra n
    simp only [mem_insert,not_or] at n
    obtain ⟨wu,wv,m⟩ := n
    have e := agree uv wu wv t m
    have i : (edge u v).Adj u v := by simp [edge_adj,uv]
    have p : (middle u w v).Adj u w := by simp [middle,edge_adj,Ne.symm wu]
    have b : (middle u w v).Adj w v := by simp [middle,edge_adj,wv]
    have no : ¬ (middle u w v).Adj u v := by simp [middle,edge_adj,Ne.symm wv,Ne.symm wu]
    rw [ht _ (p.reachable.trans b.reachable),ht _ i.reachable] at e
    exact no (dist_eq_one_iff_adj.mp (e.trans (dist_eq_one_iff_adj.mpr i)))
  rw [← card_univ]
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_insert_le _ _).trans (Nat.add_le_add_right (mention_size _ _) _)) _))

end
end Oracle
