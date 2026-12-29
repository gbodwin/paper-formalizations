import Directed.HeightGraph
namespace Directed.Height
open Finset Maker Adaptive Fair
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {P : Finset (Pair V)} {U : Finset V} {w : Family V} {B L : ℚ}
    {cmp : ℚ → ℚ → Bool} {r : ℕ}

def Light (L : ℚ) (w : Family V) := ∀ j i, Small (weightBits (Fintype.card V) L) (w j i)

structure Ready (L : ℚ) (r : ℕ) (B : ℚ) (w : Family V) : Prop where
  fuel : r ≤ Fintype.card V ^ 2
  cap : Small (bits L + 2*(Fintype.card V^2 - r)) B
  light : Light L w

omit [LinearOrder V] in
theorem begin_ready (P : Finset (Pair V)) (L : ℚ) :
    Ready (V:=V) L P.card (1/L) (fun _ _ => 1/L) := by
  have h : Small (bits L) (1/L) := by rw [one_div]; exact (input L).inv
  exact ⟨card_bound P,h.mono (Nat.le_add_right ..),fun _ _ => h.mono (le_max_left ..)⟩

omit [LinearOrder V] in
theorem Ready.bound (h : Ready L (r+1) B w) :
    Small (coeffBits (Fintype.card V) L) (4*B) :=
  (four.mul h.cap).mono (by unfold coeffBits; omega)

theorem Ready.fresh (h : Ready L (r+1) B w) (G : V → V → Prop) [DecidableRel G] (U : Finset V) :
    Light L (Maker.next G U B w) :=
  fun j x => quick_small G U h.bound (h.light j) j.1 j.2 x

theorem Ready.step (h : Ready L (r+1) B w) (G : V → V → Prop) [DecidableRel G]
    (cmp : ℚ → ℚ → Bool) (P : Finset (Pair V)) (U : Finset V) :
    let e := update G cmp P U w B
    Ready L r e.2 e.1 := by
  have a := h.fuel
  simp only [update]
  split
  · exact ⟨by omega,(four.mul h.cap).mono (by omega),h.fresh G U⟩
  exact ⟨by omega,h.cap.mono (by omega),h.light⟩

def massBits (n : ℕ) (L : ℚ) := n^2*(n*(weightBits n L+1)+1)
def comparisonLimit (n : ℕ) (L : ℚ) := 2^(massBits n L + massBits n L)

omit [LinearOrder V] in
theorem Light.mass (h : Light L w) (P : Finset (Pair V)) (U : Finset V) :
    Small (massBits (Fintype.card V) L) (weight P U w) := by
  have us : U.card ≤ Fintype.card V := card_le_univ _
  exact (small_sum P (fun j => ∑ i ∈ U, w j i)
    (fun j _ => small_sum U (w j) (fun i _ => h j i))).mono
      (Nat.mul_le_mul (card_bound P) (Nat.add_le_add_right (Nat.mul_le_mul_right _ us) 1))

theorem compare_size (h : Ready L (r+1) B w) (G : V → V → Prop) [DecidableRel G]
    (P : Finset (Pair V)) (U : Finset V) :
    let a := weight P U w
    let b := weight P U (Maker.next G U B w)
    let m := comparisonLimit (Fintype.card V) L
    b.num.natAbs*a.den ≤ m ∧ a.num.natAbs*b.den ≤ m := by
  have a := h.light.mass P U
  have b := (h.fresh G U).mass P U
  unfold comparisonLimit
  rw [pow_add]
  exact ⟨Nat.mul_le_mul b.1 a.2,Nat.mul_le_mul a.1 b.2⟩
end Directed.Height
