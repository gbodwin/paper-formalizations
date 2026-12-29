import GreedyShortcuts.ChainCoverFlowSweep

namespace GreedyShortcuts.ChainCoverFlow.Transport

variable {n k h : ℕ} {R : Fin n → Fin n → Prop} {u v : Fin n}
variable {s mid t : State n k h}

namespace ScatterResult

theorem empty (hs : s.Correct R) : ScatterResult R u s s [] :=
  ⟨hs,fun _ => rfl,by simp [weight],fun _ _ => by simp [weightTo]⟩

/-- Combining two realizations of exact row transfers preserves the same
numerical statement as the sparse sweep of the pure extractor. -/
theorem prepend {moved : Multiset (Fin k)} {q : ℕ} {row : List (Fin n × ℕ)}
    (step : State.ExactTransfer s mid u v moved) (count : moved.card = q)
    (rest : ScatterResult R u mid t row) : ScatterResult R u s t ((v,q)::row) := by
  have hSource := congrArg Multiset.card step.source
  simp only [Multiset.card_add,count] at hSource
  refine ⟨rest.correct,fun i => (rest.histories i).trans (step.histories i),?_,?_⟩
  · have hMass := rest.source_mass
    change (t.atVertex u).contents.card+(q+weight row) = (s.atVertex u).contents.card
    omega
  · intro w hwu
    rw [rest.other_mass w hwu]
    by_cases he : w=v
    · subst w
      simp [weightTo,step.target,Multiset.card_add,count,Nat.add_left_comm,Nat.add_assoc]
    · simp [weightTo,step.others w hwu he,Ne.symm he]

end ScatterResult

end GreedyShortcuts.ChainCoverFlow.Transport
