import VFTEmulators.Policy

namespace VFTEmulators.Policy
open Finset
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d f : ℕ}

open Finder
variable (Y : Live.Input V)
local notation "N" => Fintype.card V
def check (g : ℕ) (s : State V) (e : Sym2 V) : Option (Finset V) × ℕ :=
  let x := (orientation e).1
  let y := (orientation e).2
  if Adj s.2 x y then (none,1)
  else
    let r := loop (light Y e) s.2 x y 5 (N+1) ∅
    (if r.1.card ≤ g then some r.1 else none, r.2+4)

theorem check_time (g : ℕ) (s : State V) (e : Sym2 V) :
    (check Y g s e).2 ≤ (N+1)*(queryBound N 5+2)+5 := by
  unfold check
  dsimp only
  split
  · simp
  have h := loop_bound (light Y e) s.2 (orientation e).1 (orientation e).2 5 (N+1) ∅
  dsimp only
  omega

theorem selected {s : State V} {e : Sym2 V} {F : Finset V} (he : e ∈ Y.G)
    (m : (check Y f s e).1 = some F) :
    forces (light Y e) s.2 unitW f 5 (orientation e).1 (orientation e).2 F := by
  have ne : (orientation e).1 ≠ (orientation e).2 := Y.simple _ _ (by rw [orient_eq];exact he)
  unfold check at m
  dsimp only at m
  split at m
  · contradiction
  next no =>
    have h := terminal (G:=light Y e) (F:=∅) (t:=5) ne no (N+1)
      (by simp) (by simp) (by simp)
    split at m
    · next ok =>
        rw [← Option.some.inj m]
        exact ⟨ok,h.1,h.2.1,by simpa [unitW] using lt_of_not_ge h.2.2⟩
    contradiction

theorem skipped {s : State V} {e : Sym2 V} (he : e ∈ Y.G)
    (miss : ¬ ∃ F, (check Y f s e).1 = some F) :
    covered Y.G s.2 (undirected Y.W) (f/4) 5 (orientation e).1 (orientation e).2 := by
  intro A ha hx hy
  apply prefix_price (A := light Y e) (filter_subset ..)
  · intro u v h
    unfold undirected
    rw [orient_eq]
    exact (mem_filter.mp h.2).2
  have g : Adj (light Y e) (orientation e).1 (orientation e).2 :=
    ⟨Y.simple _ _ (by rw [orient_eq];exact he),by rw [orient_eq];exact mem_filter.mpr ⟨he,le_rfl⟩⟩
  by_contra long
  apply miss
  have yes := Finder.lemma_4_3 (H:=s.2) g (by decide : 1 ≤ 3) ha hx hy long
  unfold Finder.algorithm3 at yes
  unfold check Adj
  dsimp only
  split
  · next h => rw [ite_eq_left h] at yes;contradiction
  next h =>
    rw [ite_eq_right h] at yes
    have z := of_decide_eq_true yes
    have a := le_trans z (show (2*3-2)*(f/4) ≤ f by omega)
    exact ⟨_,ite_eq_left a⟩

def fast : Input V where
  toInput := Y
  rule := fun g s e F => (check Y g s e).1 = some F
  protect := fun g => g/4
  accept := fun _ _ _ _ he m => selected Y he m
  skip := fun _ _ _ he m => skipped Y he m

end
end VFTEmulators.Policy
