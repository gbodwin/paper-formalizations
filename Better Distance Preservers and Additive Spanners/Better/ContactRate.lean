import Better.ContactBound
import Better.Quiet
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H J : SimpleGraph V} {a b D E K F Q₀ Z : ℕ}
  {I : Initial G H a b D E K F Q₀ Z} {x y : V} {n : ℕ} {P : Ledger V}

open Contact

/-- Uniform sufficient condition on completed purchases only. -/
def Contacts (I : Initial G H a b D E K F Q₀ Z) :=
  ∀ P J L, Sweep I P J L → (∀ x y, Ready I P x y) → total L ≤ Fintype.card V * E^2

theorem contacts_of_average {I : Initial G H a b D E K F Q₀ (b^2*E)}
    (hb : 0 < b) (he : 0 < E) (bal : 8*Fintype.card V ≤ b^7*E^3)
    (avg : ∀ P J L, Sweep I P J L → (∀ x y, Ready I P x y) →
      total L ≤ L.length * (8*b^3*E)) : Contacts I :=
  fun P J L run doneP => run.sparse_contacts hb he bal (avg P J L run doneP)

theorem contacts_of_gap (hb : 0 < b) (hz : 0 < Z)
    (few : I.gap^2 ≤ 2*(Fintype.card V*E^2)*(b^3*Z)^4) : Contacts I :=
  fun _ _ _ run _ => run.small_gap hb hz few

theorem contacts_finite (hb : 0 < b) (he : 0 < E) (cheap : Contacts I) :
    ∃ J : SimpleGraph V, Spans G J (ErrorBound b D F) ∧
      J.edgeSet.ncard ≤ (1+(K+2)*E)*(4^a*Fintype.card V) := by
  obtain ⟨P,J,L,run,doneP⟩ := Sweep.complete I hb univ
  have ok : ∀ x y, Ready I P x y := fun x y => doneP (x,y) (mem_univ _)
  exact ⟨J,run.finish he (cheap P J L run ok) ok⟩

/-- Both earlier connected counterexamples have a genuine zero-contact sweep.
All allowed prefixes of this tie-broken process are empty in that initialization. -/
theorem Strip.zero_contacts {u j : ℕ} (mode : Bool) (hu : 40000 ≤ u) (hj : 0 < j) :
    ∃ (b D : ℕ) (H : SimpleGraph (Space u))
      (I : Initial (family mode u) H (14*j) b D (u^4) 2 1 (b*u^4) (b^2*u^4)),
      0 < b ∧ 0 < D ∧ D^(14*j) ≤ u^40 ∧ 8*u^40 ≤ b^7*(u^4)^3 ∧
      b^7*(u^4)^3 ≤ 1024*u^40 ∧ I.B = ∅ ∧ I.gap = 0 ∧ Contacts I ∧
      (∀ P J L, Sweep I P J L → L = []) ∧
      Sweep I (fun _ => ∅) H [] ∧ ∀ x y, Ready I (fun _ => ∅) x y := by
  obtain ⟨b,D,hb,hd,pow,_,low,high,H,I,empty,sp,_⟩ := quiet mode hu hj
  have pos : 0 < b^3*D := Nat.mul_pos (pow_pos hb 3) hd
  have hz : 0 < b^2*u^4 := Nat.mul_pos (pow_pos hb 2) (pow_pos (by omega) 4)
  have gap : I.gap = 0 := I.zero_gap (fun x y =>
    (sp.2 x y).trans (add_le_add le_rfl (ENat.natCast_le_natCast.mpr (by unfold radiusCost; omega))))
  refine ⟨b,D,H,I,hb,hd,pow,low,high,empty,gap,contacts_of_gap hb hz (by simp [gap]),?_,.start,?_⟩
  · intro P J L run
    have c := run.gap_bound hb hz
    rw [gap] at c
    apply List.length_eq_zero_iff.mp
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_mul_le_mul_right
      (c.trans (Nat.zero_le (0*(b^3*(b^2*u^4))^2))) (pow_pos (Nat.mul_pos (pow_pos hb 3) hz) 2)))
  intro x y _ _ n d
  apply Price.real
  have s := sp.2 x y
  rw [d,← Nat.cast_add] at s
  exact s.trans (ENat.natCast_le_natCast.mpr (by unfold allowance reachCost radiusCost; omega))

universe u

/-- Constants precede the graph, the density and the supplied initialization. -/
theorem contact_rate {j : ℕ} {ε : ℝ} (k M : ℕ) (ha : 0 < j) (slack : 1 ≤ ε*j) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (E : ℝ),
      1 ≤ E → E ≤ (Fintype.card V : ℝ)^(1/3:ℝ) → ∀ {b D F : ℕ} {H : SimpleGraph V}
      (I : Initial G H (14*j) b D ⌊E⌋₊ k F (b*⌊E⌋₊) (b^2*⌊E⌋₊)),
      0 < b → 0 < D → D^(14*j) ≤ Fintype.card V → F^(14*j) ≤ M*Fintype.card V →
      b^7*⌊E⌋₊^3 ≤ 1024*Fintype.card V → Contacts I →
      ∃ (H : SimpleGraph V) (d : ℕ), H ≤ G ∧
        (∀ x y, H.edist x y ≤ G.edist x y + d) ∧
        (H.edgeSet.ncard : ℝ) ≤ C*Fintype.card V*E ∧
        (d : ℝ) ≤ C*(Fintype.card V : ℝ)^(3/7+ε) / E^(9/7:ℝ) := by
  let A := 14*j
  let U := (1+(k+2))*4^A
  let T := scaleConstant^j*(1+M)
  let C := U+T+1
  have hc : 0 < C := by unfold C; omega
  refine ⟨(2:ℝ)^9*C,by positivity,?_⟩
  intro V inst G E he _ b D F H I hb hd dn factor hi cheap
  have pos := (Nat.one_le_floor_iff E).mpr he
  have hn : 0 < Fintype.card V := lt_of_lt_of_le (pow_pos hd _) dn
  obtain ⟨J,⟨sub,dist⟩,cost⟩ := contacts_finite hb pos cheap
  have err := error_rate hd dn factor hi
  refine ⟨J,_,sub,dist,?_,real_error ha slack hc hn he
    (err.trans (Nat.mul_le_mul_right _ (show T ≤ C by unfold C; omega)))⟩
  have sz : J.edgeSet.ncard ≤ U*Fintype.card V*⌊E⌋₊ := by
    apply cost.trans
    have q : 1+(k+2)*⌊E⌋₊ ≤ (1+(k+2))*⌊E⌋₊ := by
      rw [add_mul 1,one_mul]; omega
    apply (Nat.mul_le_mul_right _ q).trans
    unfold U A
    ring_nf
    exact le_rfl
  have s : (J.edgeSet.ncard:ℝ) ≤ (U:ℝ)*Fintype.card V*⌊E⌋₊ := by exact_mod_cast sz
  have u : (U:ℝ) ≤ C := by exact_mod_cast (show U ≤ C by unfold C; omega)
  apply s.trans
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by nlinarith : (U:ℝ) ≤ 2^9*C) (by positivity))
    (Nat.floor_le (by linarith)) (by positivity) (by positivity)
end Better.Balls
