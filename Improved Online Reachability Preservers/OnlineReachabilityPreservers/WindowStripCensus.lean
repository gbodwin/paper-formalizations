import OnlineReachabilityPreservers.WindowStripFamily
import Mathlib.SetTheory.Cardinal.Finite

/-! Count the number of paths at each level by restoring the
coordinates omitted from the label. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.WindowStrip
open Layout Finset
variable {n N d t : ℕ} [NeZero d] [Nontrivial (ZMod d)]

namespace Band
variable (b : Band n)

def product (ne : b.lo ≠ b.hi) : Tag n d ≃ b.Fiber d × (ZMod d × ZMod d) where
  toFun g := (b.project g,axis b.lo g,axis b.hi g)
  invFun v := shift 64 b.hi v.2.2 * (shift 64 b.lo v.2.1 * v.1.val)
  left_inv g := by simp only [project,← axis_other ne g,restore]
  right_inv := by
    rintro ⟨v,l,r⟩
    simp [axis_move,ne,ne.symm,v.property.1,v.property.2,fixed]

def single (eq : b.lo = b.hi) : Tag n d ≃ b.Fiber d × ZMod d where
  toFun g := (b.project g,axis b.hi g)
  invFun v := shift 64 b.hi v.2 * v.1.val
  left_inv g := by simp only [project,eq,clear_fixed (axis_clear _ _),restore]
  right_inv := by
    rintro ⟨v,r⟩
    simp [axis_move,v.property.2,fixed]

theorem double_count (ne : b.lo ≠ b.hi) :
    Nat.card (b.Fiber d) * (d*d) = Nat.card (Tag n d) := by
  have e := Nat.card_congr (b.product (d := d) ne)
  rw [Nat.card_prod,Nat.card_prod,Nat.card_eq_fintype_card (α := ZMod d),ZMod.card] at e
  exact e.symm

theorem single_count (eq : b.lo = b.hi) :
    Nat.card (b.Fiber d) * d = Nat.card (Tag n d) := by
  have e := Nat.card_congr (b.single (d := d) eq)
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := ZMod d),ZMod.card] at e
  exact e.symm

end Band

theorem support_count (N d : ℕ) [NeZero d] [Nontrivial (ZMod d)] :
    Nat.card (Support N d) * (d*d) = 2*N*Nat.card (Copy N d) := by
  rw [Nat.card_sigma,sum_mul]
  simp [Band.double_count _ (arm_ne _),Layout.Edge,Copy]

theorem Pattern.port_count (p : Pattern N t) (d : ℕ) [NeZero d] [Nontrivial (ZMod d)] :
    Nat.card (p.Port d) * d = 2*t*Nat.card (Copy N d) := by
  have f (i : Fin (N+1)) : Nat.card ((node (spine i)).Fiber d) * d = Nat.card (Copy N d) :=
    Band.single_count _ (spine_hi i).symm
  rw [Nat.card_sigma,sum_mul]
  simp only [Nat.card_sigma,sum_mul,f,sum_const,card_univ,Fintype.card_bool,Fintype.card_fin,smul_eq_mul]
  ring

end OnlineReachabilityPreservers.WindowStrip
