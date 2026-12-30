import KeepRows
set_option autoImplicit false
namespace Bridge.Clean.Hop.Core
open Time.Nest.Scale
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m d H : Nat} {r q a : P} {x y z u v w : V}
  {f : V → V} {l t b : List P} {c g h : List V}


variable {B L : Nat}

theorem ratioRows (D : Data E s ps vs) (o : Strict A) (free : ∀ k, Free E A k)
    (hn : 0 < vs.length) (pb : 0<B) (lo : ps.length*L ≤ s.length)
    (hi : ∀ z ∈ s, mass s Prod.fst z.1 ≤ B*L) :
    ∃ U, Yield vs.length (ps.length + 16*B*vs.length) U ∧ s.length ≤ 4*U := by
  let W := 16*B*vs.length
  by_cases tiny : s.length ≤ 2*W
  · exact ⟨_,seedYield _ _ hn,by omega⟩
  have pos : 0<ps.length := by
    have := D.area
    by_cases z : ps.length=0
    · rw [z,Nat.zero_mul] at this; omega
    omega
  let d := W / ps.length + 1
  let w := B*L/d+1
  have pd : 0<d := Nat.succ_pos _
  have bud : ps.length*d ≤ ps.length+W := by
    unfold d; rw [Nat.mul_succ]; have := Nat.mul_div_le W ps.length; omega
  have large : W < ps.length*d := Nat.lt_mul_div_succ _ pos
  have lim : B*L ≤ w*d := by rw [Nat.mul_comm w d]; exact Nat.le_of_lt (Nat.lt_mul_div_succ _ pd)
  obtain ⟨U,⟨_,_,_,_,_,_,_,sys,a,g,v,b,h⟩,cost⟩ := scatterRows D o free pd
    (L := w) (fun z m => Nat.le_trans (hi z m) lim)
  refine ⟨U,⟨_,_,_,_,_,_,_,sys,a,g,v,Nat.le_trans b bud,h⟩,?_⟩
  have pay : 16*vs.length*(B*L/d) ≤ s.length := by
    have u := Nat.le_trans (Nat.mul_le_mul_right (B*L/d) (Nat.le_of_lt large))
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_assoc _ _ _))
        (Nat.mul_le_mul_left ps.length (Nat.mul_div_le (B*L) d)))
    apply Nat.le_of_mul_le_mul_left _ pb
    apply Nat.le_trans (Nat.le_of_eq (show B*(16*vs.length*(B*L/d)) = W*(B*L/d)
      by unfold W; ac_rfl))
    exact Nat.le_trans u (Nat.le_trans (Nat.le_of_eq (by ac_rfl : ps.length*(B*L)=B*(ps.length*L)))
      (Nat.mul_le_mul_left B lo))
  have space : 16*vs.length ≤ W := by
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ pb)
  unfold w at cost
  rw [Nat.mul_left_comm vs.length 2,Nat.mul_succ,Nat.mul_succ] at cost
  rw [Nat.mul_assoc] at pay
  omega

end Bridge.Clean.Hop.Core
