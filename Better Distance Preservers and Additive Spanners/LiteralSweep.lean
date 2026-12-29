import ReserveCost
import BalancedConflict
namespace Better.Balls
open Finset Real
universe u

/-- Start at the unrounded real target. For any execution of the
radius and cluster choices, including overlaps, realize the printed sweep
after the single floor needed at the integer-radius interface. -/
theorem literal_sweep (conj : PreserverConjecture.{u}) {ε : ℝ} (pos : 0 < ε) :
    ∃ a K L : ℕ, 0 < a ∧ 1 ≤ ε*a ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      2^a ≤ Fintype.card V → ∀ β E : ℝ, 1 ≤ β → 1 ≤ E →
      Nonempty (Allocation G β E a) ∧ ∀ A : Allocation G β E a,
      ∃ (b e D : ℕ) (H : SimpleGraph V)
        (I : ReadyAt G H a b D e (2*K+internalK 1+L)),
        let T := ⌊β*(Fintype.card V:ℝ)^(26*ε)⌋₊
        0 < b ∧ 0 < e ∧ (b:ℝ)^3 ≤ β ∧ β ≤ (2*(b:ℝ))^3 ∧ E ≤ (e:ℝ) ∧ (e:ℝ) ≤ 2*E ∧
        (D:ℝ) ≤ (Fintype.card V:ℝ)^ε ∧ Implements A I ∧
        allowance b (8*D) 512 ≤ T ∧
        β^(5/3:ℝ)*E ≤ ((b^3*reserve b e:ℕ):ℝ) ∧
        (H.edgeSet.ncard:ℝ) ≤ (1+2*((2*K+internalK 1+L:ℕ):ℝ))*E*(4^a*Fintype.card V) ∧
        (↑(2*radiusCost b (8*D)+T):ℝ) ≤ 129*β*(Fintype.card V:ℝ)^(26*ε) ∧
        (∀ qs, ∃ P N, Counted I T qs P N) ∧
        ∀ qs P N, Counted I T qs P N →
        (∀ c, (N c:ℝ)*(β^(5/3:ℝ)*E) ≤ Fintype.card V) ∧
        ∃ J : SimpleGraph V, J ≤ G ∧
          (J.edgeSet.ncard:ℝ) ≤ (2*K:ℝ)*4^a*Fintype.card V +
            (8*K:ℝ)*4^a*((Fintype.card V:ℝ)^(5/3:ℝ)/(β^(14/9:ℝ)*E)) ∧
          (∀ c, ∀ p ∈ P c, J.edist p.1 p.2 = G.edist p.1 p.2) ∧
          ((∀ p, p ∈ qs) → Spans G (H ⊔ J) (2*radiusCost b (8*D)+T)) := by
  obtain ⟨K,c⟩ := conjecture_cubes conj
  obtain ⟨a,ha,sl⟩ := epsilon_index pos
  obtain ⟨L,_,inner⟩ := sharp_inner.{u}
  refine ⟨a,K,L,ha,sl,?_⟩
  intro V inst G big β E hβ he
  refine ⟨allocation_exists G β he ha,?_⟩
  intro A
  have bp : 0 < β := by linarith
  have ep : 0 < E := by linarith
  have hn : 0 < Fintype.card V := lt_of_lt_of_le (by positivity) big
  obtain ⟨b,e,hb,pe,lb,ub,le,ue⟩ := scales_below hβ he
  obtain ⟨D,_,small,dil⟩ := choose_dilation hn ha
  obtain ⟨H,I,cl⟩ := A.prepare c (inner _ e pe) hβ he lb ub le ue dil
  have room := literal_room ha sl small (dil 2 big) lb
  have bd := power_dilation ha hn sl small
  have threshold := reserve_quota hβ he ub le
  refine ⟨b,e,D,H,I,hb,pe,lb,ub,le,ue,bd,cl,room,threshold,?_,literal_error pos hn hβ lb bd,?_,?_⟩
  · have h := Nat.cast_le (α := ℝ) |>.mpr I.size
    apply h.trans
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
      show ((4:ℕ):ℝ)=4 by norm_num]
    exact mul_le_mul_of_nonneg_right (by
      nlinarith [mul_le_mul_of_nonneg_left ue (Nat.cast_nonneg (α := ℝ) (2*K+internalK 1+L))])
      (by positivity)
  · intro qs
    obtain ⟨P,r⟩ := checks_exist I ⌊β*(Fintype.card V:ℝ)^(26*ε)⌋₊ hb qs
    exact ⟨P,count_iff.mp r⟩
  intro qs P N run
  constructor
  · intro v
    exact (mul_le_mul_of_nonneg_left threshold (Nat.cast_nonneg _)).trans
      (by exact_mod_cast run.payment hb (by unfold reserve;positivity) room v)
  obtain ⟨J,sub,cost,exactJ,all⟩ := (count_iff.mpr ⟨N,run⟩).cost_reserve room c hb pe
  refine ⟨J,sub,cost.trans ?_,exactJ,all⟩
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  push_cast
  exact mul_le_mul (rpow_le_rpow bp.le ub (by norm_num)) le ep.le (by positivity)
end Better.Balls
