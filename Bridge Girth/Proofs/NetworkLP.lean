import NetworkSpace
set_option autoImplicit false
namespace Bridge.Clean.Network
open Offline Offline.Cut Sampling Dye
open scoped Classical
variable {P V W I : Type} {s : Rows P V} {E : Edge P V} {color : P → I}
    {L : I → Nat → W → Prop} {ps : List P} {vs : List V} {ws : List W}
    {t k b : Nat} {r : P} {x : V} {y : W} {f : W → V → Prop}
open Node
variable {C : List (Link P V W)} {a u : Node P V W}

variable {G : Node P V W → Node P V W → Prop} {ds : List P} {n N price : Nat}

/-- Common-denominator witnesses. Charge one unit to each gate,
t per demand, normalize by t for multicut or t·|ds| for sparsity. -/
structure Gap (G : Node P V W → Node P V W → Prop) (ds : List P)
    (n N t price : Nat) : Prop where
  finite : Space G ds n N
  unique : ds.Nodup
  positive : 0<ds.length
  den : 0<t
  serves : ∀ r∈ds, reaches G [] r
  feasible : ∀ r∈ds, ∀ k b, Walk G (.src r) (.dst r) k b → b=t
  sparsity : ∀ C, count ds (reaches G C) < ds.length →
    price*(ds.length-count ds (reaches G C)) < ds.length*t*C.length

theorem multicut (h : Gap G ds n N t price) (C : List (Link P V W))
    (cut : ∀ r∈ds, ¬ reaches G C r) : price < t*C.length := by
  have e : count ds (reaches G C)=0 := by
    apply Nat.eq_zero_of_le_zero
    apply Nat.le_trans (weaker (Q:=fun _ => False) (fun r i j => cut r i j))
    simp [count,select]
  have g := h.sparsity C (e.symm ▸ h.positive)
  rw [e,Nat.sub_zero,Nat.mul_comm price,Nat.mul_assoc] at g
  exact Nat.lt_of_mul_lt_mul_left g

theorem remaining (d : Data E s ps vs) (C : List (Link P V W)) :
    live s E color L t ps (Cut.join f (erase C)) ≤
    count (select ps (Connected s E color L t f)) (reaches (Arc s E color L t f) C) := by
  apply cardMap (f:=id) (sub.nodup d.labels)
  · intro r i
    obtain ⟨ip,w⟩ := sel.mp i
    obtain ⟨m,v,z,h,o⟩ := w
    exact sel.mpr ⟨sel.mpr ⟨ip,m,v,z,h,fun i j a => o i j (.inl a)⟩,
      encode d ⟨m,v,z,h,o⟩⟩
  exact fun _ _ _ _ h => h
end Bridge.Clean.Network
