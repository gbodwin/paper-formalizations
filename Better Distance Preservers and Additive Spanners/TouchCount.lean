import TouchGain
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H J : SimpleGraph V} {a b D E K F Q₀ Z : ℕ}
  {I : Initial G H a b D E K F Q₀ Z} {x y c : V} {n : ℕ} {P : Ledger V}

namespace Contact
open scoped Classical
/-- Count purchases with a head in the region, retaining all list multiplicities. -/
noncomputable def incidences (I : Initial G H a b D E K F Q₀ Z) (c : V) (L : List (Finset V)) :=
  hits (I.region c) L

theorem hits_cover (I : Initial G H a b D E K F Q₀ Z) (S : Finset V)
    (cover : ∀ v ∈ S, ∃ c ∈ I.C, v ∈ I.region c) (L : List (Finset V)) :
    hits S L ≤ ∑ c ∈ I.C, if (I.region c ∩ S).Nonempty then incidences I c L else 0 := by
  induction L with
  | nil => simp [hits,incidences]
  | cons T L ih =>
    have step : (if (S ∩ T).Nonempty then 1 else 0 : ℕ) ≤ ∑ c ∈ I.C,
        if (I.region c ∩ S).Nonempty then (if (I.region c ∩ T).Nonempty then 1 else 0) else 0 := by
      split
      · next h =>
          obtain ⟨v,hv⟩ := h
          obtain ⟨vs,vt⟩ := mem_inter.mp hv
          obtain ⟨c,hc,reg⟩ := cover v vs
          apply le_trans _ (single_le_sum (f := fun c => if (I.region c ∩ S).Nonempty then
            (if (I.region c ∩ T).Nonempty then 1 else 0 : ℕ) else 0) (fun _ _ => Nat.zero_le _) hc)
          rw [ite_eq_left (show (I.region c ∩ S).Nonempty from ⟨v,mem_inter.mpr ⟨reg,vs⟩⟩),
            ite_eq_left (show (I.region c ∩ T).Nonempty from ⟨v,mem_inter.mpr ⟨reg,vt⟩⟩)]
      · exact Nat.zero_le _
    rw [hits]
    apply (Nat.add_le_add step ih).trans
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro c _
    unfold incidences
    rw [hits]
    split <;> simp

theorem contact_count (I : Initial G H a b D E K F Q₀ Z) (L : List (Finset V))
    (cover : ∀ S ∈ L, ∀ v ∈ S, ∃ c ∈ I.C, v ∈ I.region c) :
    2*total L ≤ ∑ c ∈ I.C, (incidences I c L)^2 := by
  induction L with
  | nil => simp [total]
  | cons S L ih =>
    rw [total,mul_add]
    apply (Nat.add_le_add (Nat.mul_le_mul_left 2 (hits_cover I S (cover S (by simp)) L))
      (ih fun T h => cover T (List.mem_cons_of_mem _ h))).trans
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro c _
    unfold incidences
    rw [hits]
    split <;> nlinarith
end Contact

/-- The actual sweep still uses Z=b²E. One extra D in the error coefficient
pays for the two additional cluster crossings in the pooled proof. -/
def Initial.padded (I : Initial G H a b D E K F Q₀ Z) (hz : b^2*E ≤ Z) :
    Initial G H a b D E K (F+D) Q₀ (b^2*E) :=
  { I with
    scaled := by
      intro v hv
      exact (Nat.mul_le_mul_left _ hz).trans
        ((I.scaled v hv).trans (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))) }

theorem pool_room (b D F : ℕ) : 2*poolReach b D F ≤ allowance b D (F+D) := by
  unfold poolReach allowance reachCost radiusCost multiplicity
  nlinarith only [Nat.zero_le (b^3*D),Nat.mul_le_mul_left (b^3) (Nat.le_self_pow (by decide : 2 ≠ 0) D)]

theorem Track.head_piece (t : Track I x y n) {v : V} (hv : v ∈ heads H t.w) :
    ∃ q ∈ t.Q, v ∈ I.region q.center := by
  obtain ⟨i,m,rfl⟩ := head_mem.mp hv
  obtain ⟨q,hq,l,r⟩ := t.cover i m
  exact ⟨q,hq,(t.legal q hq).contains _ (by omega) (by omega)⟩

open Contact
variable {L : List (Finset V)}
theorem Sweep.head_cover (run : Sweep I P J L) :
    ∀ S ∈ L, ∀ v ∈ S, ∃ c ∈ I.C, v ∈ I.region c := by
  induction run with
  | start => simp
  | buy _ t _ _ _ _ _ _ _ _ _ ih =>
    intro S h v hv
    rcases List.mem_cons.mp h with rfl|old
    · obtain ⟨q,hq,m⟩ := t.head_piece hv
      exact ⟨q.center,(t.legal q hq).selected,m⟩
    exact ih S old v hv
end Better.Balls
