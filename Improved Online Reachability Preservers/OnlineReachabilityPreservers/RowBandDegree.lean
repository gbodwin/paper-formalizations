import OnlineReachabilityPreservers.TerminalCutDegree
import OnlineReachabilityPreservers.HalfSixSingleLog
import OnlineReachabilityPreservers.SingleLogCleaning

/-! Pass from a maximum row length to two bounded incidence distributions. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RowBand
open Finset TerminalCut
local notation "Before" => SourceAudit.BeforeIn
variable {n p k B : ℕ} {rows : Fin p → List (Fin n)}

def cost (k : ℕ) : ℕ := if k = 6 then 17 else if k = 7 then 200 else 409600

theorem cost_pos (k : ℕ) : 0 < cost k := by unfold cost; split_ifs <;> decide

theorem degree (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (hn : 0 < n) (dense : n ≤ ∑ i, (rows i).length) (lo : 6 ≤ k) (hi : k ≤ 8) :
    UpperDegree rows k (cost k) := by
  interval_cases k
  · obtain ⟨size,A,out,fit,sub,nd,ok,unique,cap,mass⟩ :=
      exists_half_six_original_upper_degree rows ss free hn dense
    exact ⟨size,A,out,fit,sub,nd,ok,unique,cap,by change _ ≤ 17 * _; omega⟩
  · exact seven ss free hn dense
  exact eight ss free hn dense

def limit (k B : ℕ) := 16 * (max 4 B * cost k)

theorem bands (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (hn : 0 < n) (dense : n ≤ ∑ i, (rows i).length) (lo : 6 ≤ k) (hi : k ≤ 8)
    (small : ∀ i, p * (rows i).length ≤ B * ∑ j, (rows j).length) :
    let M := ∑ j, (rows j).length
    ∃ v ≤ n, ∃ out : Fin p → List (Fin v),
      (∀ i, (out i).Nodup) ∧ HalfBridgeFree (Before out) k ∧
      M ≤ cost k * (∑ i, (out i).length) ∧ (∑ i, (out i).length) ≤ M ∧
      BandLimit (pieceIncidences out univ) Prod.fst (limit k B) ∧
      BandLimit (pieceIncidences out univ) Prod.snd (limit k B) := by
  intro M
  obtain ⟨size,A,copies,fit,sub,nd,ok,_,cap,mass⟩ := degree ss free hn dense lo hi
  let e := Fintype.equivFin A
  let out (i : Fin p) := (copies i).map e
  have outSimple (i) : (out i).Nodup := (nd i).map e.injective
  have allowed : HalfBridgeFree (Before out) k :=
    localOrderAdmissible_map_vertex_embedding (half := true) (k := k) copies nd e.toEmbedding ok
  have len (i) : (out i).length ≤ (rows i).length := by
    simpa only [out,List.length_map] using (sub i).length_le
  have lower : M ≤ cost k * ∑ i, (out i).length := by
    simpa only [M,out,List.length_map] using mass
  let T := pieceIncidences out univ
  have count : T.card = ∑ i, (out i).length := pieceIncidences_card outSimple univ
  have paid {a j : ℕ} (le : j ≤ max 4 B) (bound : a ≤ j * M) :
      16 * a ≤ limit k B * T.card := by
    rw [count,limit,Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (bound.trans (Nat.mul_le_mul le lower))
  refine ⟨_,by simpa only [Fintype.card_coe] using fit,out,outSimple,allowed,lower,
    sum_le_sum (fun i _ => len i),.inr ?_,.inr ?_⟩
  · intro i
    rw [projectionFiberCard_row,List.toFinset_card_of_nodup (outSimple i)]
    have bound : (T.image Prod.fst).card ≤ p := by simpa using card_le_univ (T.image Prod.fst)
    exact paid (le_max_right 4 B) ((Nat.mul_le_mul bound (len i)).trans (small i))
  intro z
  rw [projectionFiberCard_vertex]
  have same : occurrences (fun i => (out i).toFinset) z =
      occurrences (fun i => (copies i).toFinset) (e.symm z) := by
    ext i
    simp only [mem_occurrences,List.mem_toFinset,out,List.mem_map]
    constructor
    · rintro ⟨a,ha,rfl⟩
      rwa [e.symm_apply_apply]
    exact fun h => ⟨e.symm z,h,e.apply_symm_apply z⟩
  rw [same]
  have bound : (T.image Prod.snd).card ≤ n :=
    (card_le_univ _).trans (by simpa only [Fintype.card_fin,Fintype.card_coe] using fit)
  exact paid (le_max_left 4 B) ((Nat.mul_le_mul_right _ bound).trans (cap _))

end OnlineReachabilityPreservers.RowBand
