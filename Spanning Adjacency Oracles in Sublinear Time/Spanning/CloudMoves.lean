import Spanning.CloudTransport
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Spanning.Lower.Exposure
open Finset
variable {V : Type} [DecidableEq V] {s h d : ℕ} {H : Pins V s}
    {a b p r : PortPair V s} {A : Finset V} {w : World V s} {i : Bool}

def exchange (w : World V s) (p r : PortPair V s) : World V s :=
  ⟨w.color,w.M.swapReply p r⟩

theorem reverse (u : p ≠ r) :
    exchange (exchange w p r) p (reply p w) = w := by
  simp [exchange,reply,w.M.swap_back p r u]

abbrev Move (V : Type) (s : ℕ) := Σ _ : World V s, PortPair V s

def encode (p : PortPair V s) (x : Move V s) :=
  (exchange x.1 p x.2,reply p x.1)

def decode (p : PortPair V s) (x : World V s × PortPair V s) : Move V s :=
  ⟨exchange x.1 p x.2,reply p x.1⟩

theorem inverse {x : Move V s} (u : p ≠ x.2) : decode p (encode p x) = x := by
  change (⟨exchange (exchange x.1 p x.2) p (reply p x.1),
    (x.1.M.swapReply p x.2).mate p⟩ : Move V s) = x
  rw [reverse u,x.1.M.swap_reply p x.2 u]

variable [Fintype V]

theorem exchange_mem (ab : (a,b) ∈ H) (cover : Covers H A) (free : ¬Locked H p)
    (hw : w ∈ cloud H a b h i) (hr : r.1 ∉ A)
    (col : w.color r.1 = w.color (reply p w).1) :
    exchange w p r ∈ cloud H a b h i := by
  refine transport_mem ab hw (Equiv.swap (reply p w) r) (Equiv.refl _) ?_ ?_
  · intro x l
    exact Equiv.swap_apply_of_ne_of_ne
      (fun e => unlocked ((in_cloud H a b).mp hw).2 free (show Locked H (reply p w) from e ▸ l))
      (fun e => hr (cover r (e ▸ l)))
  · intro x
    rw [Equiv.swap_apply_def]
    simp only [Equiv.refl_symm,Equiv.refl_apply]
    split_ifs with u v
    · rw [u,col]
    · rw [v,col]
    · rfl

def options (A : Finset V) (p : PortPair V s) (w : World V s) : Finset (PortPair V s) :=
  ((univ.filter fun z => w.color z = w.color (reply p w).1) \ A) ×ˢ univ

theorem many_options (hw : w ∈ cloud H a b h i)
    (size : d*A.card+A.card ≤ h) :
    d*(A.card*(s*s)) ≤ (options A p w).card := by
  have l := ((in_cloud H a b).mp hw).1.2.2 (reply p w).1
  rw [options,card_product,card_univ,Fintype.card_prod,Fintype.card_fin,← mul_assoc]
  apply Nat.mul_le_mul_right
  exact (Nat.le_sub_of_add_le (size.trans l)).trans (le_card_sdiff ..)

end Spanning.Lower.Exposure
