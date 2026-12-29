import VFTEmulators.OnlineScale
namespace VFTEmulators.Inter
open Live Finset Length
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k f : ℕ}
local notation "N" => Fintype.card V

theorem positiveChoice (n : ℕ) (pk : 0 < k) (hf : 0 < f) : 0 < choice n f k :=
  lt_of_lt_of_le (by positivity) (exactChoice n f pk).1.1

/-- The original local sampler with integral d at the specified scale.
The manuscript uses odd k. The proof works for both parities under the
same ordered-walk convention, using the floor in the exponent. -/
theorem algorithm2_rate (X : Input V) (hf : 0 < f) (pk : 0 < k) (hk : k ≤ N) :
    let d := choice N f k
    let Ω := Length.Tape V d k
    let output := fun t : Ω => algorithm2 X.G X.W f k (32*k*d) d
      (full (positiveChoice N pk hf) t)
    ∃ E : Finset Ω, (N+1)^7*E.card ≤ Fintype.card Ω ∧
      (∀ t : Ω, Emulator X.G (output t) (undirected X.W) f (2*k-1)) ∧
      ∀ t ∉ E, (output t).card ≤ cap N k d ∧ Rate N f k (output t).card := by
  obtain ⟨df,large⟩ := (exactChoice N f pk).1
  obtain ⟨E,rare,all,size⟩ := onlineSize X hf pk hk (positiveChoice N pk hf) df large
  exact ⟨E,rare,all,fun t ht => ⟨(size t ht).2,sizeRate pk hf (size t ht).2⟩⟩
end
end VFTEmulators.Inter
