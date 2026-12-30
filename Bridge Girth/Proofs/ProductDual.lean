import ProductWeak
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
variable {G : Node P V W → Node P V W → Prop} {ds : List P}
    {paid path : List (Link P V W)} {N price K : Nat}
variable {F : Stream P V W}

def MCG (T K : Nat) :=
  ∀ {P V W : Type} {G : Node P V W → Node P V W → Prop} {ds : List P} {N t price},
    Gap G ds T N t price → ∃ C F b, (∀ r∈ds, ¬reaches G C r) ∧ Sends G ds F b ∧
      C.length*b≤K*F.length

def SCG (T K : Nat) :=
  ∀ {P V W : Type} {G : Node P V W → Node P V W → Prop} {ds : List P} {N t price},
    Gap G ds T N t price → ∃ C F b k, count ds (reaches G C)<ds.length ∧ Sends G ds F b ∧
      Level ds F k ∧ C.length*b≤K*k*(ds.length-count ds (reaches G C))

theorem multicommodity (h : MCG T K) : MulticutAt T K := by
  intro P V W G ds N t price g
  obtain ⟨C,F,b,l,u,q⟩ := h g
  refine ⟨C,l,Nat.le_of_mul_le_mul_right ?_ u.den⟩
  rw [Nat.mul_assoc,Nat.mul_assoc K]
  apply Nat.le_trans (Nat.mul_le_mul_left t q)
  rw [Nat.mul_left_comm t K,Nat.mul_comm t]
  exact Nat.mul_le_mul_left K (weak g u)

theorem concurrent (h : SCG T K) : SparsityAt T K := by
  intro P V W G ds N t price g
  obtain ⟨C,F,b,k,l,u,z,q⟩ := h g
  refine ⟨C,l,Nat.le_of_mul_le_mul_right ?_ u.den⟩
  rw [Nat.mul_assoc (ds.length*t),Nat.mul_right_comm (K*N),Nat.mul_assoc K N]
  apply Nat.le_trans (Nat.mul_le_mul_left (ds.length*t) q)
  rw [← Nat.mul_assoc (ds.length*t),Nat.mul_left_comm (ds.length*t) K]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K (simultaneous g u z))

theorem flowCut (pn : 0<n) (opt : Offline.Opt n n T) (pos : 0<K) (k : MCG T K ∨ SCG T K) :
    T ≤ 2^44 * (n*((n.log2+1)*K)) :=
  theorem5 pn opt pos (k.imp multicommodity concurrent)
end Bridge.Clean.Network
