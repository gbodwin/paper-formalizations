import OnlineReachabilityPreservers.ZoneMulberryEnvelope

/-! Sufficient length conditions for Lemma 39 at the input averages.
The benchmark here is the mass of a full input. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Mulberry
open Finset HundredMean
local notation "Before" => SourceAudit.BeforeIn
variable {n p M k r S T : ℕ} {rows : Fin p → List (Fin n)} {B : Finset (Fin p)}

def Test (rows : Fin p → List (Fin n)) (M : ℕ) : Prop :=
  Wide rows M ∨ Three rows M ∨ Tail (fun i => (rows i).length) M ∨
    ∃ r : ℕ, 0 < r ∧ 145*(p*M) < ∑ i, gain M (p*(4*M/p)) r (p*(rows i).length)

theorem indexed (ss : ∀ i, (rows i).Nodup) (two : 2 ≤ k)
    (free : BridgeFree (Before rows) k) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (test : Test rows (∑ i, (rows i).length)) :
    Result n p k (∑ i, (rows i).length) := by
  let M := ∑ i, (rows i).length
  by_cases small : M ≤ 8*max n p
  · exact regularization_list_frozen_low_mass rows ss free.halfFree two hn hp dense long small
  by_contra fail
  have h : Bad rows k M := ⟨ss,free,rfl,hn,hp,by omega,by omega,fail⟩
  rcases test with a|b|c|⟨r,pr,e⟩
  · exact h.noWide a
  · exact h.noThree b
  · exact h.noTail c
  exact e.not_ge (h.envelope pr)

theorem distinct (inj : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (two : 2 ≤ k) (free : BridgeFree (Before rows) k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (test : Test rows (∑ i, (rows i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
      Function.Injective out ∧ (∀ i, out i ≠ []) ∧ (∀ i, (out i).Nodup) ∧
      BridgeFree (Before out) k ∧ M ≤ 8*∑ i, (out i).length ∧
      (∑ i, (out i).length) ≤ M ∧ frozenListCaps n p M out :=
  regularization_list_frozen_distinct_of_indexed (half:=false) (retention:=8)
    rows inj ne ss free two hn hp dense le_rfl (fun long =>
      indexed ss two free hn hp dense long test)

theorem bounded {d : Fin p → ℕ} (cap : ∀ i, p*d i ≤ 128*(∑ j, d j)) :
    Tail d (∑ j, d j) := by
  unfold Tail capped
  simp_rw [min_eq_right (cap _)]
  rw [← mul_sum]
  omega

theorem ofHundred {d : Fin p → ℕ} (tail : 159*(p*M) ≤ 160*capped d (100*M)) :
    Tail d M := by
  have le : capped d (100*M) ≤ capped d (128*M) :=
    sum_le_sum fun _ _ => min_le_min_right _ (by omega)
  unfold Tail
  omega

end OnlineReachabilityPreservers.Mulberry
