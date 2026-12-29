import Spanning.BoardLift

namespace Spanning.Lower.Exposure.Blocks
open Finset
variable {n b s h p q k : ℕ} {V : Type} [Fintype V]
    (D : Blocks n b V s h) (X : Board b V s) (j : Fin b)
    (P : Scheme n p q)

def losses := P.coins.filter fun i => j ∈ D.seen X (P.program i)

noncomputable def reader (a r : PortPair V s) (i : P.Seed) : Tree n Bool q :=
  if j ∈ D.seen X (P.program i) then .done false
  else ((P.program i).run (D.input X)).1 (D.edge j a r).1 (D.edge j a r).2

theorem missed (a r : PortPair V s) (i : P.Seed)
    (u : j ∉ D.seen X (P.program i)) (w : World V s) :
    D.score X j (D.reader X j P a r i) w =
      respond (D.input (Function.update X j w)) (P.program i) (D.edge j a r).1 (D.edge j a r).2 := by
  rw [respond,D.freeze X _ j u,reader]
  simp [u,score]

theorem force (a r : PortPair V s) (w : World V s) (m : w ∈ law a r h true)
    (ok : ∀ I : Input n, 2*P.coins.card ≤ 3*(wins P I k false).card) :
    2*P.coins.card ≤ 3*(yes P.coins (fun i => D.score X j (D.reader X j P a r i) w)+
      (D.losses X j P).card) := by
  classical
  let Y := Function.update X j w
  let A := P.coins.filter fun i => D.score X j (D.reader X j P a r i) w = true
  have cut := D.bridge Y j a r (by simpa [Y] using m)
  obtain ⟨c,z⟩ := cut
  have sub : wins P (D.input Y) k false ⊆ A ∪ D.losses X j P := by
    intro i mi
    obtain ⟨hi,H,sp,_,ans⟩ := mem_filter.mp mi
    by_cases v : j ∈ D.seen X (P.program i)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,v⟩)
    apply mem_union_left
    apply mem_filter.mpr
    refine ⟨hi,?_⟩
    rw [D.missed X j P _ _ i v]
    exact (ans _ _ (by simp)).mpr (bridge_required sp z)
  exact (ok (D.input Y)).trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le ..)))

noncomputable def actual (a : PortPair V s) :=
  let u := D.edge j a (reply a (X j))
  yes P.coins fun i => respond (D.input X) (P.program i) u.1 u.2

theorem honest (a : PortPair V s) (w : World V s) :
    yes P.coins (fun i => D.score X j (D.reader X j P a (reply a w) i) w) ≤
      D.actual (Function.update X j w) j P a := by
  apply card_le_card
  intro i hi
  obtain ⟨mi,ok⟩ := mem_filter.mp hi
  have u : j ∉ D.seen X (P.program i) := by
    intro t
    simp [reader,t,score,Tree.run] at ok
  refine mem_filter.mpr ⟨mi,?_⟩
  dsimp only at ok
  rw [D.missed X j P _ _ i u] at ok
  simp only [Function.update_self]
  exact ok

end Spanning.Lower.Exposure.Blocks
