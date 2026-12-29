import Spanning.DenseBarrier

namespace Spanning.Lower
open Finset
variable {n p y : ℕ}

/-- Cost truncation keeps all successful short runs. -/
def stopAt (p : ℕ) : {y : ℕ} → Program n y 0 → Program n p 0 :=
  match p with
  | 0 => fun T => match T with
    | .done a => .done a
    | .call _ _ => .done fun _ _ => .done false
  | p+1 => fun T => match T with
    | .done a => .done a
    | .call q k => .call q (fun a => stopAt p (k a))

theorem stopAt_exact (I : Input n) (T : Program n y 0) (h : (T.run I).2 ≤ p) :
    ((stopAt p T).run I).1 = (T.run I).1 := by
  induction p generalizing y with
  | zero =>
    cases T with
    | done => rfl
    | call => simp [Tree.run] at h
  | succ p ih =>
    cases T with
    | done => rfl
    | call q k =>
      simp only [Tree.run,Nat.add_le_add_iff_right] at h
      exact ih (k (I.reply q)) h

def clipped (p : ℕ) (s : Scheme n y 0) : Scheme n p 0 where
  Seed := s.Seed
  coins := s.coins
  live := s.live
  program w := stopAt p (s.program w)

open Classical in
noncomputable def timelyFive (s : Scheme n y 0) (I : Input n) (p k : ℕ) :=
  s.coins.filter fun w => ((s.program w).run I).2 ≤ p ∧
    ∃ H, Spanner I.graph H 5 ∧ H.card ≤ k ∧
      ∀ x z, key x z ∈ I.graph → (respond I (s.program w) x z = true ↔ key x z ∈ H)

theorem truncation (s : Scheme n y 0) (I : Input n) (p k : ℕ) :
    (timelyFive s I p k).card ≤ (wins (clipped p s) I k true).card := by
  classical
  apply card_le_card
  intro w hw
  obtain ⟨mem,h,H,sp,small,corr⟩ := mem_filter.mp hw
  refine mem_filter.mpr ⟨mem,H,?_,small,?_⟩
  · apply spans_of_edges sp.1
    intro e he
    obtain ⟨m,_,path⟩ := sp.2 _ _ _ (Walk.edge he)
    exact ⟨m,path⟩
  · intro a b prom
    have e := corr a b (prom rfl)
    change respond I (stopAt p (s.program w)) a b = true ↔ _
    rw [respond,stopAt_exact _ _ h]
    exact e

theorem joined_connected {S : Finset (Vertex n)} {e : Vertex n × Vertex n}
    (h : e ∈ pairs S) (x z : Vertex n) : Reach (joined S e) x z := by
  have same (u v : Vertex n) (a : side S u = side S v) : Reach (joined S e) u v := by
    by_cases k : u = v
    · exact k ▸ Reach.refl _ _
    have c := (clique_key S u v).mpr ⟨k,a⟩
    obtain ⟨b,d⟩ := (mem_filter.mp c).2
    have m : key u v ∈ joined S e := mem_filter.mpr ⟨mem_univ _,b,.inl d⟩
    rcases le_total u v with q|q
    · exact Reach.edge (by simpa [key,min_eq_left q,max_eq_right q] using m)
    · exact Reach.symm (Reach.edge (by simpa [key,min_eq_right q,max_eq_left q] using m))
  obtain ⟨a,b⟩ := mem_product.mp h
  have d := (mem_sdiff.mp b).2
  have c : key e.1 e.2 ∈ cross (joined S e) (side S) := by rw [only_bridge h];simp
  have m := (mem_filter.mp c).1
  have link : Reach (joined S e) e.1 e.2 := by
    rcases le_total e.1 e.2 with q|q
    · exact Reach.edge (by simpa [key,min_eq_left q,max_eq_right q] using m)
    · exact Reach.symm (Reach.edge (by simpa [key,min_eq_right q,max_eq_left q] using m))
  have hub (v : Vertex n) : Reach (joined S e) v e.1 := by
    by_cases q : v ∈ S
    · exact same _ _ (by simp [side,q,a])
    · exact (same v e.2 (by simp [side,q,d])).trans link.symm
  exact (hub x).trans (hub z).symm

end Spanning.Lower
