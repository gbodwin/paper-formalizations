import Oracle.Sharp
import Oracle.Lower

namespace Oracle
open SimpleGraph Finset Classical
noncomputable section
variable {V : Type}

/-- The literal Claim 18 excludes its own center at v = x. -/
theorem root_removed {X : Finset V} {G : SimpleGraph V} {r : V} (S : Star G r X) :
    ¬Star G r (X \ desc G r X r) :=
  fun q => (mem_sdiff.mp q.root).2 (claim17 S S.root).root

theorem clique_geo : Geodetic (⊤ : SimpleGraph V) := by
  intro u v p q hp hq
  have h : (⊤ : SimpleGraph V).dist u v ≤ 1 := by
    by_cases e : u = v
    · simp [e]
    · exact (dist_top_of_ne e).le
  exact Walk.eq_of_length_le_one (hp.le.trans h) (hq.le.trans h)

/-- Even a two-vertex complete graph contradicts unqualified Claim 30. -/
theorem counter30 :
    let G := (⊤ : SimpleGraph Bool)
    let X := (univ : Finset Bool)
    G.Connected ∧ Geodetic G ∧ Star G false X ∧ true ∈ X ∧
    false ∈ X \ desc G false X true ∧ true ∈ desc G false X true ∧
    G.Adj false true ∧ G.dist false false ≠ G.dist false true := by
  intro G X
  have ed : G.Adj false true := (top_adj _ _).mpr (by decide)
  have c : G.Connected := by
    refine ⟨fun a b => ?_⟩
    by_cases h : a = b
    · subst b; exact Reachable.refl _
    · exact ((top_adj _ _).mpr h).reachable
  refine ⟨c,clique_geo,fullStar c _,mem_univ _,?_,?_,ed,?_⟩
  · simp [X,loop]
  · exact mem_desc.mpr ⟨mem_univ _,Bet.last ed.reachable⟩
  · rw [dist_self,dist_eq_one_iff_adj.mpr ed]; decide

end
end Oracle
