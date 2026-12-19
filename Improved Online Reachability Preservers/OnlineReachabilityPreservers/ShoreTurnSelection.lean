import OnlineReachabilityPreservers.ShoreTurnRoles

/-! A selection lemma with two possible roles. The two tests are
evaluated on the same initial marking. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset Detour HalfCrossing Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p W h M r : ℕ} {src rows : Family n p}

theorem Realized.drop (P : Role n p) (play : Realized src rows (M/p) P)
    (ss : ∀ i, (src i).Nodup) (free : HalfBridgeFree (Before src) 6)
    (one : Unique src) (hp : 0 < p) (long : p ≤ M) (cap : mass src ≤ M)
    (part : ∀ i, (rows i).Sublist (src i)) (ph : 0 < h)
    (fail : ¬ Flat n p 6 M (Crest.fee (roleCost h r))) :
    ∃ kept : Family n p, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i, ∀ x ∈ kept i, CanPlay P h i x) ∧
      r * mass rows < M + r * mass kept := by
  classical
  let good (i) := (rows i).filter fun x => decide (CanPlay P h i x)
  let bad (i) := (rows i).filter fun x => !decide (CanPlay P h i x)
  have keep (i) : (good i).Sublist (rows i) := List.filter_sublist
  have sub (i) : (bad i).Sublist (rows i) := List.filter_sublist
  have miss i x (hx : x ∈ bad i) : ¬ CanPlay P h i x := by
    simpa using (List.mem_filter.mp hx).2
  have few : r * mass bad < M := lt_of_not_ge fun le =>
    fail ((play.restrict sub).flat ss free one hp long cap (fun i => (sub i).trans (part i))
      ph le miss)
  have count : mass good + mass bad = mass rows := by
    unfold mass
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold good bad
    induction rows i with
    | nil => simp
    | cons x l ih =>
      by_cases hx : CanPlay P h i x <;> simp [hx] <;> omega
  refine ⟨good,keep,fun i x hx => of_decide_eq_true (List.mem_filter.mp hx).2,?_⟩
  rw [← count,mul_add,add_comm]
  exact Nat.add_lt_add_right few _

theorem keep_turning (ss : ∀ i, (src i).Nodup) (free : HalfBridgeFree (Before src) 6)
    (one : Unique src) (hp : 0 < p) (long : p ≤ M) (cap : mass src ≤ M)
    (part : ∀ i, (rows i).Sublist (src i)) (ph : 0 < h)
    (fail : ¬ Flat n p 6 M (Crest.fee (roleCost h r))) :
    ∃ kept : Family n p, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i, ∀ x ∈ kept i, Turning src rows (M/p) h i x) ∧
      r * mass rows < 2*M + r * mass kept := by
  have play := turn_realized (fun i => (part i).nodup (ss i)) src (M/p)
  obtain ⟨mid,sub,first,big⟩ := (play false).drop _ ss free one hp long cap part ph fail
  obtain ⟨kept,cut,second,last⟩ := ((play true).restrict sub).drop _ ss free one hp long cap
    (fun i => (sub i).trans (part i)) ph fail
  refine ⟨kept,fun i => (cut i).trans (sub i),?_,by omega⟩
  intro i x on rev
  cases rev
  · exact first i x ((cut i).subset on)
  exact second i x on

end OnlineReachabilityPreservers.Shore
