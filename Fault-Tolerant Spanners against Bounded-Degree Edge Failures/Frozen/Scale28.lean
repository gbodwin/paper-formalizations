prelude
import Bridge28
namespace Corridor
open JointCover Fabric Moving
variable {b L H W B : Nat}
variable {x y z : V b L} {D G : List (E b L)} {w : E b L → Nat}

theorem size {r : Nat} (p : 1≤r) :
    ∃ L, (vs ((2^r)^30) L).length=(2^r)^80 ∧
      ((2^r)^30)*((2^r)^30)*((2^r)^15)<L := by
  let x := 2^r
  have e : x=2*2^(r-1) := by
    unfold x;rw [←Nat.pow_succ',Nat.succ_eq_add_one,Nat.sub_add_cancel p]
  have h : 2≤x := Nat.pow_le_pow_right (by decide : 0<2) p
  have a : x^80=2*(2^(r-1)*x^79) := by
    rw [←Nat.mul_assoc,←e,←Nat.pow_succ']
  have low : x^30 ≤ x^75 := Nat.pow_le_pow_right (by omega) (by decide)
  have high : 32*x^75≤x^80 := by
    rw [show 32=2^5 by rfl,show x^80=x^5*x^75 from Nat.pow_add _ 5 75]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
  have hp : 0<x^75 := Nat.pow_pos (by omega)
  change ∃ L, (vs (x^30) L).length=x^80 ∧ x^30*x^30*x^15<L
  refine ⟨2^(r-1)*x^79-7*x^30,?_,?_⟩
  · rw [order];omega
  · rw [←Nat.pow_add,←Nat.pow_add]
    change x^75 < _
    omega

theorem logBound {r : Nat} (p : 1≤r) : 80*r ≤ (2^r)^15 := by
  have h : r≤2^r := by
    have a : ∀ s : Nat, s+1≤2^s := by
      intro s;induction s with
      | zero => decide
      | succ s ih => rw [Nat.pow_succ];omega
    exact Nat.le_trans (Nat.le_succ _) (a r)
  have e := Nat.pow_le_pow_right (by decide : 0<2) p
  have u : 80 ≤ (2^r)^14 := Nat.le_trans (by decide : 80≤2^14) (Nat.pow_le_pow_left e _)
  rw [Nat.pow_succ]
  exact Nat.mul_le_mul u h

theorem witness {r : Nat} (p : 1≤r) :
    let x := 2^r
    let b := x^30
    let W := x^10
    ∃ L, (vs b L).Nodup ∧ (vs b L).length=x^80 ∧ (vs b L).length.log2=80*r ∧
      (∀ v : V b L, ∃ l : List (V b L), l.Nodup ∧ l.length=b ∧ ∀ y ∈ l, graph v y) ∧
      Expansion (@graph b L) (WeightedUnit (fun _ => W)) (3*4) (4^20) 1 (80*r) ∧
      (∀ s B : Nat, 0<s → B≤x^15 →
        ¬Expansion (@graph b L) (WeightedUnit (fun _ => W)) (40*4) s 1 B) ∧
      ¬Expansion (@graph b L) (WeightedUnit (fun _ => W)) (40*4) (4^20) 1 (80*r) := by
  intro x b W
  obtain ⟨L,e,l⟩ := size p
  have u : 2≤x := Nat.pow_le_pow_right (by decide : 0<2) p
  have a : 0<x := by omega
  have wb : W*2696 ≤ b := by
    have y : 2696≤x^20 := Nat.le_trans (by decide : 2696≤2^20) (Nat.pow_le_pow_left u _)
    exact Nat.le_trans (Nat.mul_le_mul_left W y) (Nat.le_of_eq (Nat.pow_add x 10 20).symm)
  have m : ∀ s B : Nat, 0<s → B≤x^15 →
        ¬Expansion (@graph b L) (WeightedUnit (fun _ => W)) 160 s 1 B := by
    intro s B d c z
    have k := necessary (Nat.pow_pos a) (Nat.pow_pos a) d z
    exact Nat.not_le_of_lt l (Nat.le_trans k (Nat.mul_le_mul_left _ c))
  refine ⟨L,clean,e,?_,minimum,short (Nat.pow_pos a) (by decide) wb (by omega),m,
    m _ _ (by decide) (logBound p)⟩
  rw [e,←Nat.pow_mul,Nat.log2_two_pow,Nat.mul_comm]
end Corridor
