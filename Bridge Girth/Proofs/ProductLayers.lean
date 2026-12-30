import ProductCover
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

def depth (d : Nat) := d/(512*(d.log2+1))

theorem deep (big : 4^16≤d) :
    0<depth d ∧ 512*depth d≤d ∧ d≤1024*((d.log2+1)*depth d) := by
  have h : 32≤d.log2 := (Nat.le_log2 (by omega)).mpr big
  have growth : ∀ k : Nat, 32≤k → 512*(k+1)≤2^k := by
    intro k a
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases z : k=31
      · subst k; decide
      have := ih (by omega)
      rw [Nat.pow_succ];omega
  have e := Nat.le_trans (growth _ h) ((Nat.le_log2 (by omega)).mp (Nat.le_refl d.log2))
  have p : 0<512*(d.log2+1) := by omega
  have ok : 1≤depth d := (Nat.le_div_iff_mul_le p).mpr (by simpa using e)
  have s := Nat.mul_div_le d (512*(d.log2+1))
  have y := Nat.lt_mul_div_succ d p
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at y
  change 512*(d.log2+1)*depth d≤d at s
  have z := Nat.mul_le_mul_left (512*(d.log2+1)) ok
  rw [Nat.mul_one,Nat.mul_assoc] at z
  rw [Nat.mul_assoc] at s
  change d<512*((d.log2+1)*depth d)+_ at y
  rw [Nat.add_mul,Nat.one_mul] at s
  exact ⟨ok,by omega,by omega⟩

theorem layers (big : 4^16≤d) :
    ∃ L : Nat → Nat → Nat → Prop, Cut.Disjoint L ∧
      Robust (List.range d) (List.range d) L (depth d) (d/16) ∧
      ∀ i j y, L i j y → y∈List.range d := by
  let l := d.log2+1
  have room : 2*(depth d*l)≤d := by
    rw [Nat.mul_comm (depth d),← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 2*l≤512*l)) (Nat.mul_div_le d _)
  have small : d*depth d ≤ 8^l := by
    have z : d ≤ 2^l := Nat.le_of_lt Nat.lt_log2_self
    apply Nat.le_trans (Nat.mul_le_mul z (Nat.le_trans (Nat.div_le_self _ _) z))
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) l
  have g : 4^d < d^(d/16+1) := by
    have j := Nat.pow_lt_pow_right (by decide : 1<4) (Nat.lt_mul_div_succ d (by decide : 0<16))
    rw [Nat.pow_mul] at j
    exact Nat.lt_of_lt_of_le j (Nat.pow_le_pow_left big _)
  obtain ⟨L,a,b,h,_⟩ := layerExistence List.nodup_range List.length_range
    List.nodup_range List.length_range room small g
  exact ⟨L,a,b,fun i j y e => (h i j y e).2.2⟩
end Bridge.Clean.Network
