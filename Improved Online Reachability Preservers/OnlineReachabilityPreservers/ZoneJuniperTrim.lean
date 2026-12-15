import OnlineReachabilityPreservers.ZoneJuniperCredit

/-! Split vertices into copies of controlled degree and keep the heaviest ones within the vertex budget. At most two thirty-firsts of the mass are discarded. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.HundredMean
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M k : ℕ} {V : Type*} [LinearOrder V] [Fintype V]
  {rows : Fin p → List V} {A : Finset V}

open scoped Sigma.Lex

omit [Fintype V] in
theorem volume (X : Fin p → Finset V) (A : Finset V) :
    (∑ i, (X i ∩ A).card) = ∑ v ∈ A, (occurrences X v).card := by
  simp only [occurrences,card_filter]
  rw [sum_comm (s:=A)]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_filter]
  congr 1
  ext v
  simp [and_comm]

theorem trim (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) k) (hn : 0 < n) (hp : 0 < p)
    (mass : (∑ i, (rows i).length) = M) (dense : 8*n ≤ M) (long : 8*p ≤ M) :
    let copies := splitListVertices rows (4*M/n)
    ∃ A, Frame copies A n M k ∧ 29*M ≤ 31*(∑ i, (marks copies A i).card) := by
  intro copies
  let D := 4*M/n
  have pos : 0 < D := Nat.div_pos (by omega) hn
  have simple (i) := splitListVertices_simple rows D i (ss i)
  have legal : BridgeFree (Before copies) k := free.split_list_vertices_any (·.fst)
    (fun {i _ _} step => splitListVertices_step (ss i) step)
  have total : (∑ i, (copies i).length) = M :=
    (sum_congr rfl (fun i _ => splitListVertices_length rows D i)).trans mass
  let X (i) := (copies i).toFinset
  let weight (v) := (occurrences X v).card
  have degree (v) : weight v ≤ D := by
    simpa only [weight,X,copies,splitListVertices_toFinset] using
      splitVertices_degree (fun i => (rows i).toFinset) pos v
  have size : (∑ v, weight v) = M := (sum_occurrences X).trans
    ((sum_congr rfl (fun i _ => List.toFinset_card_of_nodup (simple i))).trans total)
  have cap : 31*M ≤ 8*(D*n) := River.floor_bound hn dense
  obtain ⟨full,filled,rest⟩ := splitListVertices_full_block_profile rows pos
  obtain ⟨A,fit,pay⟩ := trim_full_weight_blocks_quadratic weight full pos filled
    (rest.le.trans_eq (Fintype.card_fin n)) (by rw [size];omega)
  refine ⟨A,⟨simple,legal,total.le,degree,fit,dense,long,hn,hp⟩,?_⟩
  let loss := ∑ v ∈ univ \ A, weight v
  have sum : loss + (∑ i, (marks copies A i).card) = M := by
    unfold marks
    rw [volume]
    exact (sum_sdiff (subset_univ A)).trans size
  have cost : 4*(D*n)*loss ≤ M^2 := by rw [← size]; exact pay
  have lim : 31*loss ≤ 2*M := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < M)
    nlinarith only [Nat.mul_le_mul_right loss cap,cost]
  omega

end OnlineReachabilityPreservers.HundredMean
