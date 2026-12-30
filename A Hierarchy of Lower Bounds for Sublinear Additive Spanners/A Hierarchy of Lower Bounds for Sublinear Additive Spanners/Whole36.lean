import Higher36
set_option autoImplicit false
open Hierarchy Hierarchy.Upper
namespace Uniform36
variable {V : Type} {G S : Graph V} {K R n i d : ℕ}

theorem Flex.finish {E J : ℕ} (f : Flex G S (∅ : Set V) n E J)
    (a : R*E ≤ 4*K*n) : Paid G S R (4*K) n := by
  intro x y w
  rcases f _ _ _ w le_rfl with s|⟨⟨_,e,_⟩,_⟩
  · exact ⟨_,s,a⟩
  contradiction

namespace Free

theorem last (T : Free G S (i+1) R) (hi : 3 ≤ i) (hr : 100000*(i+1) ≤ R)
    (lo : half (R^(i+1)) ≤ n) (u : n ≤ R^(i+1)) : Paid G S R (4*(i+1)) n := by
  have r : 100000 ≤ R := by omega
  obtain ⟨C,I,l,c,a⟩ := T.halfBlock r hi (by omega)
  obtain ⟨q,b,t⟩ := roundUp (d := 2*n) (by positivity : 0 < R^i)
  have z : R^(i+1) ≤ 2*n := by unfold half at lo;omega
  have g : n ≤ 0+q*half (R^i) := by
    linarith only [b,Nat.mul_le_mul_left q (show R^i ≤ 2*half (R^i) by unfold half;omega)]
  have f := T.sweep (by omega : 2 ≤ i+1) le_rfl empty l le_rfl g
    ((Nat.add_le_add_right u _).trans (room r hi a))
  rw [T.top,max_eq_right (Nat.zero_le _)] at f
  apply f.finish
  have y := shrink r (by omega : 100000*i ≤ R) c
  rw [pow_succ'] at z
  linarith only [Nat.mul_le_mul_left q y, Nat.mul_le_mul_left (20*i) t, a,b,z,
    Nat.mul_le_mul_right (R^i) (show 20*i+160 ≤ R by omega)]

theorem large (T : Free G S K R) (hk : 3 ≤ K) (hr : 100000*K ≤ R)
    (lo : half (R^K) ≤ d) : Paid G S R (4*K) d := by
  have r : 100000 ≤ R := by omega
  have p : 0 < half (R^K) := by
    have : 0 < R^K := by positivity
    unfold half
    omega
  refine repeatBlocks (b := R^K) p ?_ (by unfold half;omega) lo
  intro n l u
  rcases Nat.eq_or_lt_of_le hk with e|e
  · subst K
    obtain ⟨c,f,a⟩ := T.third (by decide) r l u
    rw [T.top] at f
    apply f.finish
    unfold half at l
    linarith only [a,show R^3 ≤ 2*n by omega,Nat.zero_le n]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show K ≠ 0 by omega)
  exact T.last (by omega) hr l u

theorem long (T : Free G S K R) (hk : 2 ≤ K) (hr : 100000*K ≤ R) (lo : R^K ≤ d) :
    Paid G S R (4*K) d := by
  rcases Nat.eq_or_lt_of_le hk with e|e
  · subst K
    exact T.two (by omega) lo
  exact T.large e hr (by unfold half;omega)

theorem metric (T : Free G S K R) (hk : 2 ≤ K) (hr : 100000*K ≤ R)
    (x y : V) (xy : G.simple.Reachable x y) (lo : R^K ≤ G.simple.dist x y) :
    R*(S.simple.dist x y-G.simple.dist x y) ≤ 4*K*G.simple.dist x y := by
  have w := ((shortest_iff (G := G)).mpr ⟨xy,rfl⟩).1
  obtain ⟨e,⟨_,p,l⟩,b⟩ := T.long hk hr lo _ _ w
  obtain ⟨v,hv⟩ := toMathlib (G := S.simple) p
  have := (SimpleGraph.dist_le v).trans (hv.trans_le l)
  exact (Nat.mul_le_mul_left R (by omega : S.simple.dist x y-G.simple.dist x y ≤ e)).trans b

end Free
end Uniform36
