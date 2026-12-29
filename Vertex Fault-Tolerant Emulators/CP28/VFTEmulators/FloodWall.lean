import VFTEmulators.FloodZone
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
variable {R : Bag c} {k : K c} {j : J c} {i n : I c} {b e : Node c}

variable (o : Room c) (ok : Calm R)
include o ok
theorem wallSize (k : K c) (j : J c) : (mid R k j).card ≤ ff := by
  let G := H R s(w k,a j)
  have h1 : X c ∩ nb G (a j) ⊆ issue R (short (a j) (Ws c)) := by
    intro b m
    obtain ⟨x1,m1⟩ := mem_inter.mp m
    obtain ⟨_,_,rfl⟩ := mem_image.mp x1
    exact leftOld (neighbors.mp m1).2
  have h2 : Ya j ∩ nb G (w k) ⊆ issue R (short (w k) (As c)) := by
    intro b m
    obtain ⟨y1,m1⟩ := mem_inter.mp m
    obtain ⟨_,_,rfl⟩ := mem_image.mp y1
    exact rightOld (neighbors.mp m1).2
  have h3 : (Ya j ∩ (X c).biUnion (nb G)).card ≤ 15*c.p := by
    apply le_trans _ (ok.mg j)
    apply le_trans _ (card_image_le (f := fun q1 : Slot c => q1.1))
    apply card_le_card
    intro b m
    obtain ⟨y1,m1⟩ := mem_inter.mp m
    obtain ⟨l,_,rfl⟩ := mem_image.mp y1
    obtain ⟨_,x1,t1⟩ := mem_biUnion.mp m1
    obtain ⟨n1,_,rfl⟩ := mem_image.mp x1
    obtain ⟨l1,q,eq,hit⟩ := crossOld (neighbors.mp t1).rev.2
    exact mem_image.mpr ⟨_,mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨l,mem_univ _,crossIn eq l1 n1⟩,hit⟩,rfl⟩
  have h4 := (card_le_card h1).trans ((bill ..).trans (ok.ma j))
  have h5 := (card_le_card h2).trans ((bill ..).trans (ok.mw k))
  unfold mid markW
  apply (card_union_le ..).trans
  apply le_trans (Nat.add_le_add (card_union_le ..) h3)
  apply le_trans (Nat.add_le_add (Nat.add_le_add (card_union_le ..) h5) le_rfl)
  apply le_trans (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add
      (card_le_card (erase_subset ..)) (card_le_card (erase_subset ..)))) h4) le_rfl) le_rfl)
  rw [wsz,asz,o.fval];have := o.ag;omega

theorem wall (k : K c) (j : J c) : Force R (w k) (a j) (mid R k j) := by
  have nw : w k ∉ mid R k j := by simp [mid,markW,Ws,As,X,Ya]
  have na : a j ∉ mid R k j := by simp [mid,markW,Ws,As,X,Ya]
  refine ⟨wallSize o ok k j,nw,na,?_⟩
  apply (finitePrice ..).trans_le
  apply le_dist
  intro d1 p
  suffices w k ∈ zone j from (by simp [zone,Ya] at this)
  let G := H R s(w k,a j)
  let B := mid R k j
  suffices aux : ∀ {s l end1}, Route G (dist (input c) costW B) B s end1 l → end1 ∈ zone j → s ∈ zone j from aux p (by simp [zone])
  intro s l end1 h fin
  induction h with
  | nil => exact fin
  | @cons start stop _ _ hs edge rest ih =>
    have m : start ∈ limit R k j := by
      rcases mem_insert.mp (ih fin) with eq|eq
      · subst stop; exact boundedA ok edge.rev
      obtain ⟨b1,_,rfl⟩ := mem_image.mp eq
      exact boundedY rest.start rfl edge.rev
    exact (mem_union.mp m).resolve_right hs

end
end VFTEmulators.Overflow
