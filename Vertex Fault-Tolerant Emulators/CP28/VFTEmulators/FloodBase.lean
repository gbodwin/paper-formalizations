import VFTEmulators.FloodScan
namespace VFTEmulators.Overflow
open Finset
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 800000
open Node
variable {c : Spec}
local notation "V" => Node c
local notation "D" => c.d
local notation "ff" => c.f
open VFTEmulators.Gadget (Coin legs mix draws agree bonus chooseFaults)
abbrev Tape (c : Spec) := Length.Tape (Node c) c.d 3
def draw (hd : 0 < c.d) (t1 : Tape c) : Bag c := draws rank (Length.full hd t1)
def fail (hd : 0 < c.d) (P : Bag c → Prop) :=
  (univ : Finset (Tape c)).filter fun t1 => ¬ P (draw hd t1)
def risk (hd : 0 < c.d) (r : ℕ) (P : Bag c → Prop) :=
  D^2*(fail hd P).card ≤ r*Fintype.card (Tape c)
variable {hd : 0 < c.d} {p q r : ℕ} {P Q : Bag c → Prop}
local notation "N" => Fintype.card (Tape c)

theorem risk.relax (h : risk hd p P) (le : p ≤ q) : risk hd q P :=
  h.trans (Nat.mul_le_mul_right _ le)
theorem risk.map (h : risk hd p P) (imp : ∀ R, P R → Q R) : risk hd p Q := by
  apply le_trans _ h
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro t1 m
  exact mem_filter.mpr ⟨mem_univ _,mt (imp _) (mem_filter.mp m).2⟩
theorem risk.both (a : risk hd p P) (b : risk hd q Q) :
    risk hd (p+q) (fun R => P R ∧ Q R) := by
  have sub : fail hd (fun R => P R ∧ Q R) ⊆ fail hd P ∪ fail hd Q := by
    intro t1 m;simp [fail] at m ⊢;tauto
  apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le ..))).trans
  rw [mul_add,add_mul]
  exact Nat.add_le_add a b

theorem risk.each {α : Type} (S : Finset α) {A : α → Bag c → Prop}
    (h : ∀ i ∈ S, risk hd p (A i)) :
    risk hd (S.card*p) (fun R => ∀ i ∈ S, A i R) := by
  have sub : fail hd (fun R => ∀ i ∈ S, A i R) ⊆ S.biUnion fun i => fail hd (A i) := by
    intro t1 m;simpa [fail] using m
  apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans
  rw [mul_sum,mul_assoc]
  simpa using sum_le_sum h

theorem risk.all {α : Type} [Fintype α] {A : α → Bag c → Prop}
    (h : ∀ i, risk hd p (A i)) :
    risk hd (Fintype.card α * p) (fun R => ∀ i, A i R) := by
  have b := risk.each univ (fun i _ => h i)
  rw [card_univ] at b
  exact b.map fun _ a i => a i (mem_univ i)

theorem outside (t1 : Tape c) (m : t1 ∈ fail hd P) : ¬P (draw hd t1) := (mem_filter.mp m).2

end
end VFTEmulators.Overflow
