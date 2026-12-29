import VFTEmulators.FloodSpare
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

open Reject Place
def cut (c : Spec) := Ws c ∪ As c ∪ {z}
def mark (R : Bag c) : V → Place
  | u => source
  | v => sink
  | x _ => left
  | y i => if s(y i,v) ∈ H R s(u,v) then right else hit
  | _ => right
theorem crossing (o : Room c) (ok : Calm R) (h : s(x n,e) ∈ H R s(u,v))
    (z1 : side e) : mark R e = hit := by
  obtain ⟨i,rfl,_⟩ := fromLeft ok h z1
  simp [mark,noLaterHit o ok h]
theorem boundIn (R : Bag c) (h : b ∉ cut c) (g : e ∉ cut c) (a1 : Adj (input c) b e) :
    (inputOK (mark R b) (mark R e) || inputOK (mark R e) (mark R b)) = true := by
  have q := (mem ..).mp a1.2
  cases b <;> simp [cut,Ws,As] at h <;> cases e <;> simp [cut,Ws,As] at g <;>
    simp [tag] at q <;> simp only [mark] <;> first | rfl | (split_ifs <;> rfl)
theorem boundOut (o : Room c) (ok : Calm R) (h : b ∉ cut c) (g : e ∉ cut c)
    (a1 : Adj (H R s(u,v)) b e) :
    (outOK (mark R b) (mark R e) || outOK (mark R e) (mark R b)) = true := by
  have sx (i : I c) {m : V} (h : s(x i,m) ∈ H R s(u,v)) (z1 : side m) :=
    crossing o ok h z1
  have q := a1.2
  have qt := a1.rev.2
  cases b <;> simp [cut,Ws,As] at h <;> cases e <;> simp [cut,Ws,As] at g
  all_goals first | exact (a1.1 rfl).elim | rfl |
    exact (noU ok q rfl).elim | exact (noU ok qt rfl).elim |
    (rw [sx _ q rfl];rfl) | (rw [sx _ qt rfl];rfl) |
    (simp only [mark];split_ifs <;> rfl)
theorem cheap (b e : V) : 1 ≤ costW b e := by
  unfold costW price
  split_ifs
  · exact le_rfl
  · by_contra! h
    have a1 := mul_le_mul' h.le (le_refl (32 : ℝ≥0∞))
    rw [ENNReal.div_mul_cancel (by norm_num) (by norm_num)] at a1; norm_num at a1
  by_contra! h
  have a1 := mul_le_mul' h.le (le_refl (16 : ℝ≥0∞))
  rw [ENNReal.div_mul_cancel (by norm_num) (by norm_num)] at a1;norm_num at a1
theorem terminal (o : Room c) (ok : Calm R) : Force R u v (cut c) := by
  apply finalCut (mark R) rfl rfl (fun a1 b1 _ => cheap a1 b1) (fun _ _ => boundIn R)
    (fun _ _ => boundOut o ok)
  · apply (card_union_le ..).trans
    apply le_trans (Nat.add_le_add_right (card_union_le ..) _)
    rw [wsz,asz,card_singleton,o.fval]
    have := o.ag;have := o.large;omega
  · simp [cut,Ws,As]
  · simp [cut,Ws,As]
  change (17 / 16 : ℝ≥0∞)*16 = 17
  exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)

end
end VFTEmulators.Overflow
