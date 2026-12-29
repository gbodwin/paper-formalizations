import GreedyShortcuts.ChainCoverPriceWork

/-! The exact two flow responses reach the counted extractor of the
literal wrapper. Its result is decoded by the existing label table. -/
namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open Finset SparseCertificate

set_option maxHeartbeats 600000 in
theorem counted_extraction_of_returned_optima {p : Prepared} {records : List (ℕ × ℕ)}
    (hp : p.Matches records) (hn : p.labels.size ≠ 0) (ell : ℕ) (first second : List ℕ)
    (hFirst : (preparedSplitRequest p ell).ReturnedOptimum first)
    (hSecond : (preparedPriceRequest p ell first).ReturnedOptimum second) :
    let k := min ell p.labels.size
    let rows := (arcs k (List.finRange p.labels.size) p.edges).zipWith Row.mk first
    ∃ slots : Vector (List (Fin p.labels.size)) k, ∃ work : ℕ,
      Transport.extractRowsWithWork k rows = some (slots,work) ∧
      coverFromFlows p ell first second = some ⟨k,slots.map (List.map p.label)⟩ ∧
      work+(k+(∑ i : Fin k, slots[i.val].length)+1) ≤
        612*(records.length+1)*(1+Nat.log2 (2*records.length+1)) := by
  let k := min ell p.labels.size
  let N := p.labels.size
  let R := records.length
  let m := (strictRecords records).length
  let rows := (arcs k (List.finRange N) p.edges).zipWith Row.mk first
  have hEdge (u v : Fin N) : (u,v) ∈ p.edges ↔ u≠v ∧ p.graph u v :=
    ⟨fun h => ⟨ne_of_lt (hp.forward u v h),h⟩,And.right⟩
  have hSize := (preparedRequests_resource_bounds hp ell first).1
  have hRow := (preparedRequests_resource_bounds hp ell first).2.1
  have hCount : rows.length ≤ 13*m+1 := by
    have hZip : rows.length ≤ (arcs k (List.finRange N) p.edges).length := by
      simp only [rows,List.length_zipWith]
      exact min_le_left _ _
    exact hZip.trans (by simpa only [preparedSplitRequest,List.length_map] using hRow)
  obtain ⟨f,hf,heFirst⟩ := splitRequest_returned_optimum hp ell first hFirst
  rw [heFirst] at hSecond
  obtain ⟨g,hg,heSecond⟩ := priceRequest_returned_optimum hp ell f second hSecond
  obtain ⟨hAccept,hUse⟩ := coverFromFlows_of_optima hp ell f hf g hg
  have hCheck : checkPacked k k (PriceInput.recover (PriceInput.residualArcs k p.edges first) second)
      p.edges first = true := by
    rw [heFirst,heSecond]
    exact hAccept
  have hCert : coverFromFlows p ell first second = coverFromCertificate p ell
      (PriceInput.recover (PriceInput.residualArcs k p.edges first) second) first := by
    rw [heFirst,heSecond]
    exact hUse
  obtain ⟨checked, hFlow, _⟩ := checkPacked_sound _ p.edges first hp.nodup hEdge hCheck
  obtain ⟨slots,work,hCounted,hExtract,hLength,hWork⟩ := Transport.extractRowsWithWork_of_flow checked
    rows hFlow (fun u v _ h => hp.forward u v h)
  change ∃ slots : Vector (List (Fin N)) k, ∃ work : ℕ,
    Transport.extractRowsWithWork k rows = some (slots,work) ∧
    coverFromFlows p ell first second = some ⟨k,slots.map (List.map p.label)⟩ ∧
    work+(k+(∑ i : Fin k, slots[i.val].length)+1) ≤ 612*(R+1)*(1+Nat.log2 (2*R+1))
  refine ⟨slots,work,hCounted,?_,?_⟩
  · rw [hCert,coverFromCertificate,ite_eq_right hn,Transport.certifiedExtract,ite_eq_left hCheck,hExtract]
    rfl
  · have hm : m ≤ R := strictRecords_length_le records
    have hk : k ≤ 2*R := (min_le_right _ _).trans (hp.size_le.trans (Nat.mul_le_mul_left 2 hm))
    have hB : 4*N+2 ≤ 8*R+2 := hSize.trans (by omega)
    have hM : rows.length ≤ 13*R+1 := hCount.trans (by omega)
    let h := k.log2
    have hLog : h ≤ Nat.log2 (2*R+1) := by
      by_cases hk0 : k=0
      · simp [h,hk0]
      exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le hk0).trans (by omega))
    change work ≤ (h+17)*(4*N+2)+(2*h+9)*k+(5*h+29)*rows.length+2*h+14 at hWork
    have hExtractWork : work ≤ 600*(R+1)*(1+Nat.log2 (2*R+1)) := by
      calc
        work ≤ (h+17)*(4*N+2)+(2*h+9)*k+(5*h+29)*rows.length+2*h+14 := hWork
        _ ≤ 17*(h+1)*(8*R+2)+9*(h+1)*(2*R)+29*(h+1)*(13*R+1)+14*(h+1) := by
          have a : (h+17)*(4*N+2) ≤ 17*(h+1)*(8*R+2) := Nat.mul_le_mul (by omega) hB
          have b : (2*h+9)*k ≤ 9*(h+1)*(2*R) := Nat.mul_le_mul (by omega) hk
          have c : (5*h+29)*rows.length ≤ 29*(h+1)*(13*R+1) := Nat.mul_le_mul (by omega) hM
          have d : 2*h+14 ≤ 14*(h+1) := by omega
          simpa only [Nat.add_assoc] using Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b) c) d
        _ = (531*R+77)*(h+1) := by ring
        _ ≤ 600*(R+1)*(1+Nat.log2 (2*R+1)) := Nat.mul_le_mul (by omega) (by omega)
    have hRelabel : k+(∑ i : Fin k, slots[i.val].length)+1 ≤ 12*(R+1)*(1+Nat.log2 (2*R+1)) := by
      apply le_trans _ (Nat.le_mul_of_pos_right _ (by omega))
      omega
    calc
      _ ≤ 600*(R+1)*(1+Nat.log2 (2*R+1))+12*(R+1)*(1+Nat.log2 (2*R+1)) :=
        Nat.add_le_add hExtractWork hRelabel
      _ = _ := by ring

end GreedyShortcuts.ChainCoverFlow.SparseInput
