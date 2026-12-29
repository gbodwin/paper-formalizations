import VFTEmulators.FloodGate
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

abbrev Slot (c : Spec) := Coin (Node c)
abbrev Bag (c : Spec) := Finset (Slot c)
def two (b i e : V) : Slot c := (b,e,i,none)
def three (b i j e : V) : Slot c := (b,e,i,some j)
def revQ : Slot c → Slot c
 | (b,e,i,none) => two e i b
 | (b,e,i,some j) => three e j i b
def opened (R : Bag c) (q1 : Slot c) := q1 ∈ R ∨ revQ q1 ∈ R
def count (R P : Bag c) := (P.filter (opened R)).card

def short (b : V) (B : Finset V) :=
  B.biUnion fun i => (near i).image fun e => two b i e
def long (b : V) (B : Finset V) :=
  B.biUnion fun i => (near i).biUnion fun j => (near j).image fun e => three b i j e
def stem (i : I c) := Ay i ∪ Ty i
def directV (i : I c) := (Ay i).image fun a1 => two (y i) a1 v
def cross (i : I c) := (Ay i).biUnion fun a1 =>
  (Ws c).biUnion fun w1 => (X c).image fun x1 => three (y i) a1 w1 x1
def group (j : J c) := (univ : Finset (Fin c.m)).biUnion fun b => cross (j.1,b)
def active (c : Spec) := X c ∪ Y c ∪ hubs c
def hazard (c : Spec) := (hubs c ×ˢ hubs c ×ˢ hubs c ×ˢ active c).biUnion fun b =>
  {three b.1 b.2.1 b.2.2.1 b.2.2.2, three b.1 b.2.1 b.2.2.2 b.2.2.1}

variable {R P Q : Bag c}
theorem bi {α β : Type} [DecidableEq β] (S : Finset α) (g : α → Finset β) {n : ℕ}
    (h : ∀ i ∈ S, (g i).card ≤ n) : (S.biUnion g).card ≤ S.card*n := by
  apply card_biUnion_le.trans
  simpa using sum_le_sum h
theorem shortBound (b : V) (B : Finset V) {n : ℕ} (h : ∀ i ∈ B, (near i).card ≤ n) :
    (short b B).card ≤ B.card*n :=
  bi _ _ fun i hi => card_image_le.trans (h i hi)

theorem longBound (o : Room c) (b : V) (B : Finset V) :
    (long b B).card ≤ B.card*(8*ff*D) := by
  apply bi
  intro i _
  let g := fun j => (near j).image fun e => three b i j e
  have sub : (near i).biUnion g ⊆ (hubs c).biUnion g ∪ (near i \ hubs c).biUnion g := by
    intro t1 h
    obtain ⟨j,m,k⟩ := mem_biUnion.mp h
    by_cases a : j ∈ hubs c
    · exact mem_union_left _ (mem_biUnion.mpr ⟨j,a,k⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_sdiff.mpr ⟨m,a⟩,k⟩)
  apply (card_le_card sub).trans
  apply (card_union_le ..).trans
  have hi := bi (hubs c) g (fun j _ => card_image_le.trans (degrees o j))
  have lo := bi (near i \ hubs c) g
    (fun j h => card_image_le.trans (smallDegree o j (mem_sdiff.mp h).2))
  apply (Nat.add_le_add (hi.trans (Nat.mul_le_mul_right _ (hubSize o)))
    (lo.trans (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans (degrees o i))))).trans
  exact le_of_eq (by ring)

theorem crossBound (i : I c) : (cross i).card ≤ c.h*(c.p*D) := by
  rw [← aysz i,← wsz c,← xsz c]
  exact bi _ _ fun _ _ => bi _ _ fun _ _ => card_image_le
theorem groupBound (j : J c) : (group j).card ≤ c.m*(c.h*(c.p*D)) := by
  simpa [group] using bi (univ : Finset (Fin c.m)) (fun b => cross (j.1,b))
    (fun _ _ => crossBound _)

end
end VFTEmulators.Overflow
