import Oracle.Bridges

namespace Oracle
open SimpleGraph Finset Classical
noncomputable section
variable {V A : Type} {k : ℕ} {r u v a b : V} {G : SimpleGraph V}

theorem loop : Bet G r a r ↔ r = a := by
  constructor
  · intro h
    apply h.1.dist_eq_zero_iff.mp
    have := h.2.2
    rw [dist_self] at this
    omega
  · rintro rfl; simp

theorem indistinguishable (h : (u,v) ≠ (r,b)) (g : (u,v) ≠ (b,r)) :
    Bet (edge u v) r a b ↔ Bet (⊥ : SimpleGraph V) r a b := by
  by_cases n : r = b
  · subst b; rw [loop,loop]
  have neq : ¬(edge u v).Reachable r b := by
    intro e
    obtain ⟨x,i,_⟩ := first e n
    obtain ⟨y,j,_⟩ := first e.symm (Ne.symm n)
    rw [edge_adj] at i j
    simp [Prod.mk.injEq] at h g
    grind
  exact ⟨fun p => (neq (p.1.trans p.2.1)).elim,
    fun p => (n (reachable_bot.mp (p.1.trans p.2.1))).elim⟩

/-- Ordered endpoints touched on the empty graph transcript, symmetrized. -/
def touched : {k : ℕ} → Tree V A k → Finset (V × V)
  | _, .done _ => ∅
  | _, .ask x y z t w => insert (x,z) (insert (z,x)
      (if Bet (⊥ : SimpleGraph V) x y z then touched t else touched w))

theorem touch_size (t : Tree V A k) : (touched t).card ≤ 2*k := by
  induction t with
  | done => simp [touched]
  | ask x y z t w it iw =>
    rw [touched]
    apply (card_insert_le _ _).trans
    apply (Nat.add_le_add_right (card_insert_le _ _) _).trans
    split <;> omega

theorem same_run (t : Tree V A k) (h : (u,v) ∉ touched t) :
    t.run (edge u v) = t.run ⊥ := by
  induction t with
  | done => rfl
  | ask x y z t w it iw =>
    simp only [touched,mem_insert,not_or] at h
    rw [Tree.run,Tree.run,indistinguishable h.1 h.2.1]
    split <;> simp_all

/-- Matching deterministic worst-case lower bound in §3. -/
theorem lower (V : Type) [Fintype V]
    (q : Learns (fun _ : SimpleGraph V => True) (fun G => G) k) :
    Fintype.card V * Fintype.card V - Fintype.card V ≤ 2*k := by
  obtain ⟨t,ht⟩ := q
  have sub : (univ : Finset V).offDiag ⊆ touched t := by
    rintro ⟨u,v⟩ h
    by_contra n
    have e := same_run t n
    rw [ht _ trivial,ht _ trivial] at e
    have a : (edge u v).Adj u v := (edge_adj _ _ _ _).mpr
      ⟨.inl ⟨rfl,rfl⟩,(mem_offDiag.mp h).2.2⟩
    change edge u v = ⊥ at e
    rw [e] at a
    exact a
  simpa [offDiag_card] using (card_le_card sub).trans (touch_size t)

end
end Oracle
