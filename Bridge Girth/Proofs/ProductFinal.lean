import ProductExists
set_option autoImplicit false
namespace Bridge.Clean.Network
open Offline Offline.Cut Sampling Dye
open scoped Classical
variable {P V W I : Type} {s : Rows P V} {E : Edge P V} {color : P → I}
    {L : I → Nat → W → Prop} {ps : List P} {vs : List V} {ws : List W}
    {t k b : Nat} {r : P} {x : V} {y : W} {f : W → V → Prop}
open Node
variable {C : List (Link P V W)} {a u : Node P V W}
open Hop Hop.Core Distance Distance.Online
variable {d n J T q m v B l : Nat}

variable {N price K : Nat}

/-- An edge sparsity guarantee, applied to the displayed feasible LP lengths.
Normalization scales all gate lengths by 1/(t times the demand count). -/
def SparsityAt (T K : Nat) :=
  ∀ {P V W : Type} {G : Node P V W → Node P V W → Prop} {ds : List P} {N t price},
    Gap G ds T N t price → ∃ C, count ds (reaches G C) < ds.length ∧
    ds.length*t*C.length ≤ K*N*(ds.length-count ds (reaches G C))

def MulticutAt (T K : Nat) :=
  ∀ {P V W : Type} {G : Node P V W → Node P V W → Prop} {ds : List P} {N t price},
    Gap G ds T N t price → ∃ C, (∀ r∈ds, ¬ reaches G C r) ∧ t*C.length ≤ K*N

theorem cap (h : Instance T N t price) (k : MulticutAt T K ∨ SparsityAt T K) :
    price<K*N := by
  obtain ⟨_,_,_,_,_,g⟩ := h
  rcases k with a|a
  · obtain ⟨C,z,u⟩ := a g
    exact Nat.lt_of_lt_of_le (multicut g C z) u
  obtain ⟨C,z,u⟩ := a g
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le (g.sparsity C z) u)

/-- Both normalized LP comparison factors obey the same lower bound.
No imported extremal lower estimate on A is required for small ratios. -/
theorem theorem5 (pn : 0<n) (opt : Offline.Opt n n T)
    (pos : 0<K) (k : MulticutAt T K ∨ SparsityAt T K) :
    T ≤ 2^44 * (n*((n.log2+1)*K)) := by
  by_cases large : 2^40*n≤T
  · obtain ⟨v,t,hv,_,b,h⟩ := product pn opt large
    have x := (Nat.div_lt_iff_lt_mul (by decide : 0<33554432)).mp (cap h k)
    rw [Nat.mul_comm K v,Nat.mul_assoc,Nat.mul_comm K] at x
    have e := Nat.lt_of_mul_lt_mul_left x
    have z := Nat.le_trans b (Nat.mul_le_mul_left 524288 (Nat.mul_le_mul_left n
      (Nat.mul_le_mul_left (n.log2+1) (Nat.le_of_lt e))))
    rw [Nat.mul_left_comm (n.log2+1) 33554432,Nat.mul_left_comm n 33554432,
      ← Nat.mul_assoc 524288] at z
    exact z
  have e : 1≤(n.log2+1)*K := Nat.mul_pos (by omega) pos
  have z := Nat.mul_le_mul_left n e
  rw [Nat.mul_one] at z
  omega

theorem theorem52 (pn : 0<n) (opt : Offline.Opt n n T) (pos : 0<K) (k : MulticutAt T K) :
    T ≤ 2^44 * (n*((n.log2+1)*K)) := theorem5 pn opt pos (.inl k)

theorem theorem64 (pn : 0<n) (opt : Offline.Opt n n T) (pos : 0<K) (k : SparsityAt T K) :
    T ≤ 2^44 * (n*((n.log2+1)*K)) := theorem5 pn opt pos (.inr k)
end Bridge.Clean.Network
