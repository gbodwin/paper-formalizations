import Spanning.RankDice

namespace Spanning.Shuffle
open Random Finset
variable {A : Type} {d w k b : ℕ}

theorem dice_cost (f : List ℕ → Code A) (limit : d ≤ 2^w)
    (bound : ∀ t ∈ rolls d d, Program.budget w (f (t.take k)) b) :
    Program.budget w (dice d k f) (b+min k d) := by
  induction d generalizing k f with
  | zero =>
    simpa [dice] using bound [] (by simp [rolls])
  | succ d ih =>
    cases k with
    | zero =>
      obtain ⟨t,ht⟩ := rolls_live (d+1)
      simpa [dice] using bound t ht
    | succ k =>
      rw [dice,Nat.succ_min_succ,Nat.add_succ b (min k d),Program.budget]
      refine ⟨limit,fun i hi => ih (k := k) _ (by omega) ?_⟩
      intro t ht
      exact bound (i::t) (roll_cons.mpr ⟨hi,ht⟩)

def generate (d k : ℕ) : Code (List ℕ) := dice d k (fun t => .stop (some t))

theorem generation_budget (limit : d ≤ 2^w) (k : ℕ) :
    Program.budget w (generate d k) (min k d) := by
  rw [← Nat.zero_add (min k d)]
  exact dice_cost _ limit (fun _ _ => trivial)

theorem generation_law (limit : d ≤ 2^w) (j k : ℕ) (g : Option (List ℕ) → ℚ)
    (bad : g none = 1) (pos : ∀ t, 0 ≤ g t) :
    average (fun x : Seed j w (min k d) => g (fixed x (generate d k))) ≤
      expectation (rolls d d) (fun t => g (some (t.take k))) + (min k d:ℕ)/2^j := by
  have h := generation_budget limit k
  rw [fixed_law j g bad h]
  apply le_trans (Program.compare pos j h)
  rw [generate,dice_ideal]
  exact le_rfl

end Spanning.Shuffle
