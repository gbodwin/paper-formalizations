import OnlineReachabilityPreservers.ZoneJuniperFull

/-! Charge the quadratic loss to the selected mass S while keeping the
original reference mass M in every cleaning threshold. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Mulberry
open Finset HundredMean
local notation "Before" => SourceAudit.BeforeIn
variable {n p M k r S T : ℕ} {rows : Fin p → List (Fin n)} {B : Finset (Fin p)}

open scoped Sigma.Lex

theorem trim (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) k) (hn : 0 < n) (hp : 0 < p)
    (le : S ≤ M) (mass : (∑ i, (rows i).length) = S) (dense : 8*n ≤ M) (long : 8*p ≤ M) :
    let copies := splitListVertices rows (4*M/n)
    ∃ A, Frame copies A n M k ∧ 31*M*S ≤ 31*M*(∑ i, (HundredMean.marks copies A i).card) + 2*S^2 := by
  intro copies
  let D := 4*M/n
  have pos : 0 < D := Nat.div_pos (by omega) hn
  have simple (i) := splitListVertices_simple rows D i (ss i)
  have legal : BridgeFree (Before copies) k := free.split_list_vertices_any (·.fst)
    (fun {i _ _} step => splitListVertices_step (ss i) step)
  have total : (∑ i, (copies i).length) = S :=
    (sum_congr rfl (fun i _ => splitListVertices_length rows D i)).trans mass
  let X (i) := (copies i).toFinset
  let weight (v) := (occurrences X v).card
  have degree (v) : weight v ≤ D := by
    simpa only [weight,X,copies,splitListVertices_toFinset] using
      splitVertices_degree (fun i => (rows i).toFinset) pos v
  have size : (∑ v, weight v) = S := (sum_occurrences X).trans
    ((sum_congr rfl (fun i _ => List.toFinset_card_of_nodup (simple i))).trans total)
  have cap : 31*M ≤ 8*(D*n) := River.floor_bound hn dense
  obtain ⟨full,filled,rest⟩ := splitListVertices_full_block_profile rows pos
  obtain ⟨A,fit,pay⟩ := trim_full_weight_blocks_quadratic weight full pos filled
    (rest.le.trans_eq (Fintype.card_fin n)) (by rw [size];omega)
  refine ⟨A,⟨simple,legal,total.le.trans le,degree,fit,dense,long,hn,hp⟩,?_⟩
  let loss := ∑ v ∈ univ \ A, weight v
  have sum : loss + (∑ i, (HundredMean.marks copies A i).card) = S := by
    unfold HundredMean.marks
    rw [volume]
    exact (sum_sdiff (subset_univ A)).trans size
  have cost : 4*(D*n)*loss ≤ S^2 := by rw [← size]; exact pay
  nlinarith only [Nat.mul_le_mul_right loss cap,cost,congrArg (fun z => M*z) sum]

end OnlineReachabilityPreservers.Mulberry
