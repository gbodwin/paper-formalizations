import PortRail
set_option autoImplicit false
open Hierarchy Hierarchy.Hop Hierarchy.Hop.Weighted Modular21
open scoped Classical
noncomputable section
namespace Ports
open Layout Modular
variable {W P Q : Type} {K l : ℕ} {B : Box W P K} (R : Data B l Q)
  (F : Alphabet l) [NeZero F.modulus] (hl : 2 ≤ l) [Inhabited W] (π : Letter F ≃ P)

abbrev Slots (F : Alphabet l) (W : Type) :=
  (Bool × Start F) ⊕ (Fin (2*l-1) × Start F × W)

def place : Slots F W → (layout F π).Vert W
  | .inl (b,s) => terminal F π b s
  | .inr (i,s,w) => (layout F π).put (⟨i.val+1,by omega⟩,s) w

def locate (v : (layout F π).Vert W) : Slots F W :=
  let x := (layout F π).idx v
  if h : 0 < x.1.val ∧ x.1.val < 2*l then
    .inr (⟨x.1.val-1,by omega⟩,x.2,(layout F π).loc v)
  else .inl (decide (x.1.val≠0),x.2)

omit [NeZero F.modulus] in
theorem restoreSlot (v : (layout F π).Vert W) : place F hl π (locate F hl π v)=v := by
  let L := layout F π
  let x := L.idx v
  have z : x.1.val ≤ 2*l := Nat.le_of_lt_succ x.1.isLt
  unfold locate
  dsimp only
  split
  · rename_i h
    rw [place]
    convert L.back v using 2
    exact Prod.ext (Fin.ext (Nat.sub_add_cancel h.1)) rfl
  rename_i h
  rw [place]
  apply L.outside
  · refine Prod.ext ?_ rfl
    apply Fin.ext
    change (if decide (x.1.val ≠ 0) then 2*l else 0)=x.1.val
    change ¬(0 < x.1.val ∧ x.1.val < 2*l) at h
    simp only [decide_eq_true_eq];split <;> omega
  exact border F π _ _

omit [NeZero F.modulus] in
include hl in
theorem restorePlace (s : Slots F W) : locate F hl π (place F hl π s)=s := by
  rcases s with ⟨b,r⟩|⟨i,r,w⟩
  · have z : 2*l≠0 := by omega
    cases b <;> simp [place,locate,idx,terminal,put,endRow,z]
  have g : (layout F π).inner (⟨i.val+1,by omega⟩,r) := by
    change 0 < i.val+1 ∧ i.val+1 < 2*l
    omega
  rw [place,locate]
  split
  · rw [(layout F π).put_in g];rfl
  rename_i h
  exact (h g).elim

omit [NeZero F.modulus] in
include hl in
theorem size [Fintype W] : Fintype.card ((layout F π).Vert W) =
    2*(F.modulus*F.modulus)+(2*l-1)*(F.modulus*F.modulus*Fintype.card W) := by
  rw [Fintype.card_congr (show (layout F π).Vert W ≃ Slots F W from
    ⟨locate F hl π,place F hl π,restoreSlot F hl π,restorePlace F hl π⟩)]
  simp [Slots,Start,X,mul_assoc]
end Ports
end
