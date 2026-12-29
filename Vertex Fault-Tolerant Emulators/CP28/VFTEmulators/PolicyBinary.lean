import VFTEmulators.PolicyMachine

namespace VFTEmulators.Policy
open Finset
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d f : ℕ}

def depth (n f : ℕ) := Nat.clog 8 (n*(4*f))
def param (n f : ℕ) := 2^depth n f
abbrev Bits (V : Type) (b : ℕ) := Key V → Fin (b*2) → Fin 2
def encode (V : Type) (b : ℕ) : Bits V b ≃ Coins V (2^b) :=
  Equiv.piCongrRight fun _ => finFunctionFinEquiv.trans (finCongr (pow_mul 2 b 2))

theorem depth_bound (n f : ℕ) : depth n f ≤ n*(4*f) := by
  apply Nat.clog_le_of_le_pow
  exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _)

theorem cube_range {n : ℕ} (hf : 0 < f) (hn : 0 < n) :
    n*(4*f) ≤ param n f ^ 3 ∧ param n f ^ 3 < 32*n*f := by
  rw [param,← pow_mul,mul_comm (depth n f),pow_mul,show (2:ℕ)^3 = 8 by decide]
  have big : 1 < n*(4*f) := by nlinarith
  have pos := Nat.clog_pos (by decide : 1 < 8) big
  have lt := Nat.pow_pred_clog_lt_self (by decide : 1 < 8) big
  unfold depth
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  rw [show 8^Nat.clog 8 (n*(4*f)) = 8*8^(Nat.clog 8 (n*(4*f))-1) by
    rw [← pow_succ',Nat.sub_add_cancel pos]]
  rw [Nat.pred_eq_sub_one] at lt
  nlinarith only [lt]

local notation "N" => Fintype.card V

theorem bit_count (V : Type) [Fintype V] [DecidableEq V] (b : ℕ) :
    Fintype.card (Key V × Fin (b*2)) ≤ (Fintype.card V)^4*(b*2) := by
  have g : Fintype.card (Sym2 V) ≤ (Fintype.card V)^2 := by
    simpa [pow_two] using Fintype.card_le_of_surjective _ (@Sym2.mk_surjective V)
  simp only [Key,Live.Key,Fintype.card_prod,Fintype.card_fin]
  apply Nat.mul_le_mul_right
  exact (Nat.mul_le_mul_right _ g).trans_eq (by ring)

theorem time_bound (n f : ℕ) : scanBound n (depth n f) ≤ scanBound n (n*(4*f)) := by
  have t := depth_bound n f
  unfold scanBound setup edgeBound pairTick
  gcongr

def launch (Y : Live.Input V) (f : ℕ) (z : Bits V (depth N f)) :=
  machine Y f (encode V (depth N f) z) (depth N f)

end
end VFTEmulators.Policy
