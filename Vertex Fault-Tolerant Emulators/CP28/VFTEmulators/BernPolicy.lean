import VFTEmulators.BernGraph
namespace VFTEmulators.Bern
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000

variable {s : Shape}
local notation "V" => Pt s

def Legal {U : Type} [Fintype U] [DecidableEq U] (G : Graph U) (d : ℕ) (N : U → Finset U) :=
  ∀ x, N x ⊆ nbr G x ∧ (N x).card = min d (nbr G x).card
def scaffold {U : Type} [Fintype U] [DecidableEq U] (N : U → Finset U) :=
  univ.biUnion fun x => (N x).image fun y => s(x,y)
def coins (U : Type) [Fintype U] : Graph U := univ.filter fun e => ¬e.IsDiag
def output {U : Type} [Fintype U] [DecidableEq U] (N : U → Finset U) (A : Graph U) :=
  scaffold N ∪ A
def success (G : Graph V) (N : V → Finset V) (F : Finset V) (x y : V) (A : Graph V) :=
  cost G (output N A) unitW F x y ≤ dist G unitW F x y + 4

@[simp] theorem sizeF (s : Shape) : (faults s).card = s.f := by
  rw [faults,card_image_of_injective _ (by intro i j e;simpa [shared] using e)];simp
@[simp] theorem sizeT (s : Shape) (i : Bool) : (tails s i).card = s.t := by
  rw [tails,card_image_of_injective _ (by intro k j e;simpa [leaf] using e)];simp
@[simp] theorem sizeS (s : Shape) (i : Bool) : (side s i).card = s.t+1 := by
  rw [side,card_insert_of_notMem (by simp [tails,core,leaf]),sizeT]
@[simp] theorem live (s : Shape) (i : Bool) : core i ∉ faults s := by
  simp [faults,core,shared]
theorem sizeCore (i : Bool) : (kept (core i : V)).card = s.d := by
  change (faults s ∪ tails s i).card = _
  have dis : Disjoint (faults s) (tails s i) := by
    rw [disjoint_left];simp [faults,tails,shared,leaf]
  rw [card_union_of_disjoint dis,sizeF,sizeT];rfl
theorem denseCore (i : Bool) : (nbr (graph s) (core i)).card = s.d+1 := by
  rw [neighborhood]
  change (insert (core (!i)) (kept (core i : V))).card = _
  rw [card_insert_of_notMem (by simp [kept,core,tails,leaf,faults,shared]),sizeCore]
theorem legal (hd : 2 ≤ s.d) : Legal (graph s) s.d kept := by
  intro i
  rcases i with ⟨j,_|k⟩|⟨l|p⟩
  · change kept (core j) ⊆ nbr (graph s) (core j) ∧
      (kept (core j : V)).card = min s.d (nbr (graph s) (core j)).card
    exact ⟨by rw [neighborhood];exact subset_insert ..,by rw [denseCore,sizeCore];omega⟩
  all_goals rw [neighborhood];simp [kept,actual,core] <;> omega

end
end VFTEmulators.Bern
