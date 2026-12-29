import VFTEmulators.Algorithms
import VFTEmulators.Additive

namespace VFTEmulators
open scoped ENNReal
variable {V : Type*} {G H : Graph V} {f r : ℕ}

theorem additive_to_multiplier (h : Additive G H f r) :
    Emulator G H unitW f (r+1) := by
  apply of_edges (Nat.succ_pos _)
  intro F hf x y hx hy e
  refine (h F hf x y hx hy).2.trans ((add_le_add (edge unitW hx hy e) le_rfl).trans_eq ?_)
  simp [unitW,add_comm]

variable [Fintype V]
local notation "N" => Fintype.card V

theorem theorem_1_1_k1 (G : Graph V) (w : Weight V) (f : ℕ) :
    ∃ H : Graph V, Emulator G H w f 1 ∧ H.card ≤ N^2 := by
  refine ⟨G,of_edges (by decide) ?_, ?_⟩
  · intro F _ x y hx hy e
    rw [Nat.cast_one,one_mul]
    exact (edge _ hx hy e).trans (edge w hx hy e)
  · let g : ↥G → V × V := fun x => orientation x.val
    have hg : Function.Injective g := by
      intro x y h
      apply Subtype.ext
      exact (orient_eq x.val).symm.trans ((congrArg (fun p : V × V => s(p.1,p.2)) h).trans
        (orient_eq y.val))
    simpa [pow_two] using Fintype.card_le_of_injective g hg

variable [DecidableEq V]

theorem theorem_1_1_unweighted_k2 (G : Graph V) (hf : 0 < f) (hfn : f ≤ N) :
    ∃ H : Graph V, Emulator G H unitW f 3 ∧
      H.card ≤ N*(2*scale N f false)*(1+6*Nat.clog 2 (N+1)) := by
  obtain ⟨H,a,b⟩ := theorem_1_4 G hf hfn
  exact ⟨H,additive_to_multiplier a,b⟩

theorem theorem_1_1_unweighted_k3 (G : Graph V) (hf : 0 < f) (hfn : f ≤ N) :
    ∃ H : Graph V, Emulator G H unitW f 5 ∧ H.card ≤ cap N f true := by
  obtain ⟨H,a,b⟩ := theorem_1_5 G hf hfn
  exact ⟨H,additive_to_multiplier a,b⟩

end VFTEmulators
