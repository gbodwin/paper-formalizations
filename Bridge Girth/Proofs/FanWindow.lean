import FanBound
set_option autoImplicit false
namespace Bridge.Clean.Fan

/-- A graph statement only. No asymptotic library or project assumptions. -/
def TriangleRemoval := ∀ j, 0 < j → ∃ M, 0 < M ∧ RemovalAt j M

/-- Quantitative little-o form, assuming just the graph removal theorem. -/
theorem savings (graphLemma : TriangleRemoval) (j : Nat) (pos : 0 < j) :
    ∃ N, ∀ p, N ≤ p → j*removal p ≤ p*p := by
  obtain ⟨M,_,h⟩ := graphLemma j pos
  exact ⟨M*M,fun _ big => Nat.le_trans (Nat.mul_le_mul_left _ (applyRemoval h big))
    (Nat.mul_div_le _ _)⟩

/-- The constants are independent of the enlargement j. -/
theorem enlarged (graphLemma : TriangleRemoval) (j : Nat) (pos : 0 < j) :
    ∃ N, ∀ n p k T I, N ≤ p → p*p ≤ j*n → 5 ≤ k → Maximum false n p k T →
      InfiniteMax false n p I → 2*n ≤ I ∧ I ≤ T ∧ T ≤ 10*n ∧ T ≤ 5*I := by
  obtain ⟨M,_,h⟩ := graphLemma j pos
  exact ⟨M*M+2,fun _ _ _ _ _ big size hk opt best =>
    window opt best hk (by omega) h (by omega) size pos⟩

/-- U(0)=1, U(h+1)=2^U(h). -/
def tower : Nat → Nat
  | 0 => 1
  | j+1 => 2^(tower j)

def height (a : Nat) := 405*(a+4)+2

/-- External Fox specialization. The count here is unlabeled. Reserve a
factor six in the density even if an input counts all vertex labelings. -/
def FoxInput := ∀ a, RemovalAt (2^a) (6*tower (height a))

theorem towerWindow (fox : FoxInput) (a n p k T I : Nat) (hp : 2 ≤ p)
    (big : (6*tower (height a))^2 ≤ p) (size : p*p ≤ 2^a*n) (hk : 5 ≤ k)
    (opt : Maximum false n p k T) (best : InfiniteMax false n p I) :
    2*n ≤ I ∧ I ≤ T ∧ T ≤ 10*n ∧ T ≤ 5*I := by
  rw [Nat.pow_two] at big
  exact window opt best hk hp (fox a) big size (Nat.pow_pos (by decide))

end Bridge.Clean.Fan
