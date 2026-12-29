prelude
import Depth51
namespace Prose51
open Fabric JointCover Coordinate Event38 Duo47 Select49
variable {u x N t P b r : Nat}
def L (N : Nat) := N.log2+1

theorem eliminate {m : Nat} (hb : 4≤b)
    (a : m*b^(b*L N) ≤ N*(b-1)^(b*L N)) : m=0 := by
  have g := Nat.pow_lt_pow_left (Balls.halve hb) (show L N≠0 by unfold L;omega)
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm ((b-1)^(b*L N))] at g
  have z := Nat.lt_of_le_of_lt a (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.le_of_lt (show N<2^(L N) from Nat.lt_log2_self))) g)
  exact Nat.eq_zero_of_not_pos (fun pos => Nat.not_le_of_lt z (Nat.le_mul_of_pos_left _ pos))

theorem build (G : List (LocalGraph.E N)) (hb : 4≤b) (hr : 0<r) (ord : N ≤ b^r) :
    ∃ cs : List (List (Fin N)), Padded G (List.finRange cs.length) cs.get (b*L N) ∧
      Short G cs.get (List.finRange cs.length) (4*r) := by
  obtain ⟨cs,R,sh,rate,pad,m⟩ := Balls.rounds id G LocalGraph.mem (LocalGraph.nd N)
    hr (show 0<b by omega) (LocalGraph.vs N) (by rwa [LocalGraph.size]) (b*L N)
  rw [LocalGraph.size] at rate
  have empty := List.length_eq_zero_iff.mp (eliminate hb rate)
  refine ⟨cs,⟨Balls.distinct_indices _,fun i _ => (sh _ (cs.get_mem i)).1,?_,?_⟩,
    fun i _ => (sh _ (cs.get_mem i)).2.2⟩
  · intro v
    have e := m v
    unfold Balls.overlap at e
    rw [←Balls.indexed cs,mapMass] at e
    exact e
  · intro v
    obtain ⟨c,a,y⟩ := (pad v (LocalGraph.mem v)).resolve_left (by simp [empty])
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp a
    refine ⟨i,List.mem_finRange _,y _ (Host.stay _ _ _ _),?_⟩
    intro z e
    apply y
    rcases e with e|e
    · exact ⟨[(v,z)],.step _,by simp,by simpa⟩
    · exact ⟨[(z,v)],.flip (.step (z,v)),by simp,by simpa⟩

theorem covers (z : Scale N t P u x) (lg : (L N)^2 ≤ P) (G : List (LocalGraph.E N)) :
    let cover := fun q h => ∃ cs : List (List (Fin N)),
      Padded G (List.finRange cs.length) cs.get q ∧ Short G cs.get (List.finRange cs.length) h
    cover (x^6*L N) (16*u) ∧ (x^6*L N)^(3*u) ≤ N ∧
    cover (x^3*L N) (32*u) ∧ (x^3*L N)^(5*u) ≤ N := by
  have d := z.large
  have h := z.two
  have hl := Nat.le_trans lg z.big
  have el := Nat.le_trans (Nat.le_self_pow (by decide : 2≠0) (L N)) hl
  refine ⟨?_,?_,?_,?_⟩
  · change ∃ cs : List (List (Fin N)), _ ∧ Short G cs.get _ (16*u)
    rw [show 16*u=4*(4*u) by omega]
    apply build G (Nat.le_trans (by omega : 4≤x) (Nat.le_self_pow (by decide) _)) (by omega)
    rw [←Nat.pow_mul,show 6*(4*u)=24*u by omega]
    exact z.raised
  · have e : (x^6*L N)^2 ≤ x^13 := by
      rw [Nat.mul_pow,←Nat.pow_mul,Nat.pow_succ x 12]
      exact Nat.mul_le_mul_left _ hl
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [←Nat.pow_mul,Nat.mul_comm (3*u),Nat.pow_mul]
    apply Nat.le_trans (Nat.pow_le_pow_left e _)
    apply Nat.le_trans _ (Nat.pow_le_pow_left z.low _)
    rw [←Nat.pow_mul,←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · change ∃ cs : List (List (Fin N)), _ ∧ Short G cs.get _ (32*u)
    rw [show 32*u=4*(8*u) by omega]
    apply build G (Nat.le_trans (by omega : 4≤x) (Nat.le_self_pow (by decide) _)) (by omega)
    rw [←Nat.pow_mul,show 3*(8*u)=24*u by omega]
    exact z.raised
  · have e : x^3*L N ≤ x^4 := by rw [Nat.pow_succ x 3];exact Nat.mul_le_mul_left _ el
    apply Nat.le_trans (Nat.pow_le_pow_left e _)
    rw [←Nat.pow_mul,show 4*(5*u)=20*u by omega];exact z.low
end Prose51
