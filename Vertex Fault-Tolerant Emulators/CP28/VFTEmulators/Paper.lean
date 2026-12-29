import VFTEmulators.PolicyJointEstimate
import VFTEmulators.RuleCounting
import VFTEmulators.Motivation
import VFTEmulators.Dependence

namespace VFTEmulators
open Finset VFTEmulators.Inter
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {f k : ℕ}
local notation "N" => Fintype.card V

/-- Joint path and link counts for the actual weighted gate, with any
fixed deterministic selector reading the graph and current state. -/
theorem selector_counts (Y : Live.Input V) (R : Policy.Selector Y) (hf : 0 < f) (hfn : f ≤ N) :
    let X := Policy.original Y R
    let law := Policy.Input.paperCoin f hf (hf.trans_le hfn)
    let s := Policy.Input.scale N f
    ∃ B : Finset (Policy.Coins V 2), ((N:ℝ)+1)^7 * Law.prob law B ≤ 1 ∧
    ∀ w ∉ B, let S := X.S f w
      2*(mu S X.rank (X.fault f w):ℝ) ≤ s^2*S.card + (N:ℝ)^2*f*Policy.Input.excess N ∧
      ((X.bonusEdges f w).card:ℝ) ≤ 129*S.card +
        24*((N:ℝ)^2*f/s^2)*Policy.Input.overhead N :=
  (Policy.original Y R).lemmas_2_4_2_5 f hf hfn

open Live
/-- Exact existential weighted insertion, local trials with the original bias.
Both Boolean conventions are fixed before the tape is drawn. -/
theorem algorithm_two_exact (X : Input V) (hf : 0 < f) (pk : 0 < k) (simple one : Bool) :
    letI := convention V simple one
    let d := choice N f k
    let Ω := Length.Tape V d k
    let output := fun t : Ω => selectedScan X.G X.W f k (32*k*d) d
      (Length.full (positiveChoice N pk hf) t)
    ∃ E : Finset Ω, (N+1)^7*E.card ≤ Fintype.card Ω ∧
      (∀ t : Ω, Emulator X.G (output t) (undirected X.W) f (2*k-1)) ∧
      ∀ t ∉ E, headline N f k (output t).card := by
  obtain ⟨E,h,em,sz⟩ := path_conventions X hf pk simple one
  exact ⟨E,h,em,fun t ht => to_headline pk
    (Nat.le_mul_of_pos_left _ (by omega : 0 < 2*k)) (sz t ht).2⟩

/-- Existence directly from the exact one-trial-per-undirected-simple-path law. -/
theorem theorem_1_1_online (X : Input V) (hf : 0 < f) (hn : f ≤ N) (pk : 0 < k) :
    ∃ H : Graph V, Emulator X.G H (undirected X.W) f (2*k-1) ∧ headline N f k H.card := by
  let Ω := Length.Tape V (choice N f k) k
  obtain ⟨E,rare,em,sz⟩ := algorithm_two_exact X hf pk true true
  have pos : 0 < Fintype.card Ω := Fintype.card_pos_iff.mpr
    ⟨fun _ _ => ⟨0,pow_pos (positiveChoice N pk hf) _⟩⟩
  have small : E.card < Fintype.card Ω := by
    by_contra! le
    have a : 1 < (N+1)^7 := one_lt_pow₀ (by omega) (by decide)
    have gt := Nat.mul_lt_mul_of_pos_right a pos
    rw [one_mul] at gt
    exact gt.not_ge ((Nat.mul_le_mul_left _ le).trans rare)
  obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card (show E.card < (univ : Finset Ω).card by
    rwa [card_univ])
  exact ⟨_,em t,sz t ht⟩

/-- Corrected computational algorithm, with its actual tape, work and failure bound. -/
theorem theorem_1_1_efficient (Y : Input V) (hf : 0 < f) (pk : 0 < k) :
    let Ω := Stream.Fair V (min k N)
    let out := Policy.adapt Y f k
    (∀ z : Ω, (out z).2 ≤ Stream.worst N f (min k N)+1+N*N ∧
      Emulator Y.G (out z).1 (undirected Y.W) f (2*k-1)) ∧
    ∃ E : Finset Ω, (N+1)^7*E.card ≤ 2*Fintype.card Ω ∧
      ∀ z ∉ E, headline N f k (out z).1.card := by
  obtain ⟨all,E,rare,sz⟩ := Policy.all_k Y hf pk
  exact ⟨all,E,rare,fun z hz => to_headline pk le_rfl (sz z hz)⟩

end
end VFTEmulators
