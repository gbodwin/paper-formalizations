import Spanning.LevelNumerical

namespace Spanning.Levels
variable {n k j : ℕ} {I : Input n} {q : Index n}

theorem finish_safe (p : ℕ) (m : Vertex n → ℕ) (u : Requests n) (x : InputData n k)
    (le : k+1 ≤ n) (out : (finish I p m u x).val = some q) :
    ∃ H ⊆ I.graph, Serves I q H ∧ Spanner I.graph H (2*(k+1)-1) := by
  unfold finish at out
  split at out
  · contradiction
  · rename_i s e
    cases out
    have a : s.rounds = k+1 := by
      unfold realize at e
      obtain ⟨y,_,rfl⟩ := Option.map_eq_some_iff.mp e
      rfl
    refine ⟨_,Finset.filter_subset ..,(material_ok s u).serves (a.le.trans le),?_⟩
    rw [← a]
    exact (lemma_six s).1

theorem machine_safe (p : ℕ) (m : Vertex n → ℕ) (z : Toss I k j m)
    (u : Requests n) (le : k+1 ≤ n) (out : (machine I k j p m z u).val = some q) :
    ∃ H ⊆ I.graph, Serves I q H ∧ Spanner I.graph H (2*(k+1)-1) := by
  unfold machine at out
  dsimp only at out
  split at out
  · contradiction
  · exact finish_safe p m u _ le out

theorem numerical_safe (A B : ℕ) (z : Toss I k j (counts I j A B))
    (u : Requests n) (le : k+1 ≤ n) (out : (numerical I k j A B z u).val = some q) :
    ∃ H ⊆ I.graph, Serves I q H ∧ Spanner I.graph H (2*(k+1)-1) :=
  machine_safe (computeThreshold n k j).val (counts I j A B) z u le out

end Spanning.Levels
