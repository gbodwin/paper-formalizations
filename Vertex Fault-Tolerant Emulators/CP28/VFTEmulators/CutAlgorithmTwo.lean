import VFTEmulators.CutOnlineSize
namespace VFTEmulators.Inter
open Live Finset Length
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k f : ℕ}
local notation "N" => Fintype.card V

theorem cut_algorithm2_rate (X : Input V) (hf : 0 < f) (pk : 0 < k) (hk : k ≤ N) :
    let d := choice N f k
    let Ω := Length.Tape V d k
    let output := fun t : Ω => cut_algorithm X f k (32*k*d) d
      (full (positiveChoice N pk hf) t)
    ∃ E : Finset Ω, (N+1)^7*E.card ≤ Fintype.card Ω ∧
      (∀ t : Ω, Emulator X.G (output t) (undirected X.W) (f/(2*k)) (2*k-1)) ∧
      ∀ t ∉ E, (output t).card ≤ cap N k d ∧ Rate N f k (output t).card := by
  obtain ⟨df,large⟩ := (exactChoice N f pk).1
  obtain ⟨E,rare,all,size⟩ := cut_onlineSize X hf pk hk (positiveChoice N pk hf) df large
  exact ⟨E,rare,all,fun t ht => ⟨(size t ht).2,sizeRate pk hf (size t ht).2⟩⟩
end
end VFTEmulators.Inter
