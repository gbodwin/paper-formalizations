import OnlineReachabilityPreservers.OccupiedWidthFrozenCleaning
import OnlineReachabilityPreservers.FrozenClippingMarginAudit
import OnlineReachabilityPreservers.RepeatedRegularPaths

/-! The occupied support estimate is asymptotically tight in both axes. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers.SourceAudit

open Finset

/-- At each width \(D\ge5\), both occupied supports can have ratio
\(5/4-1/D\) to their original budgets. The construction excludes full
bridges through any prescribed finite cutoff. -/
theorem occupied_width_supports_sharp (D k : ℕ) (large : 5 ≤ D) :
    ∃ n h : ℕ, 0 < h ∧ n = 4*D*h ∧ ∃ rows : Fin n → List (Fin n),
      Function.Injective rows ∧ (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ BridgeFree (BeforeIn rows) k ∧
      let M := ∑ i, (rows i).length
      M = D^2*h ∧ 4*M/n = D ∧
      (activeListVertices (listRegularizedPaths rows D D)).card = (5*D-4)*h ∧
      (activeListIndices (listRegularizedPaths rows D D)).card = (5*D-4)*h := by
  have dPos : 0 < D := by omega
  obtain ⟨h,hPos,base,injective,valid,free,len,deg⟩ :=
    exists_regular_fullFree_path_family (D+1) k (by omega)
  let high := (D-4)*h
  let low := (3*D+4)*h
  let core := disjointListPathCopies base (D-4)
  let rows := disjointSingletonPadding core low
  have highPos : 0 < high := Nat.mul_pos (by omega) hPos
  obtain ⟨coreInj,coreValid,coreFree,coreLen,coreDeg⟩ :=
    disjointListPathCopies_regular base injective valid free len deg (D-4)
  obtain ⟨rowInj,rowValid,rowFree,leftLen,rightLen,leftDeg,rightDeg,total⟩ :=
    disjointSingletonPadding_regularCore (m := low) core highPos (by omega)
      coreInj coreValid coreFree coreLen coreDeg
  have count : high+low = 4*D*h := by
    change (D-4)*h + (3*D+4)*h = 4*D*h
    rw [← add_mul]
    congr 1
    omega
  have mass : (∑ i, (rows i).length) = D^2*h := calc
    _ = high*(D+1)+low := total
    _ = D*high + (high+low) := by ring
    _ = D*((D-4)+4)*h := by rw [count]; dsimp only [high]; ring
    _ = D^2*h := by rw [Nat.sub_add_cancel (by omega : 4 ≤ D)]; ring
  have width : 4*(∑ i, (rows i).length)/(high+low) = D := by
    rw [mass,count]
    have positive : 0 < 4*D*h := by positivity
    rw [show 4*(D^2*h) = D*(4*D*h) by ring,Nat.mul_div_cancel _ positive]
  have bigBlocks : (D+1+D-1)/D = 2 := by
    rw [show D+1+D-1 = 2*D by omega,Nat.mul_div_cancel _ dPos]
  have smallBlocks : (1+D-1)/D = 1 := by
    rw [show 1+D-1 = D by omega,Nat.div_self dPos]
  have bound : 2*high+low = (5*D-4)*h := by
    calc
      _ = high+(high+low) := by ring
      _ = (5*D-4)*h := by
        rw [count]
        dsimp only [high]
        rw [← add_mul]
        congr 1
        omega
  obtain ⟨occV,occP⟩ := occupied_list_width_counts_exact rows
    (fun i => (rowValid i).2) dPos dPos
  refine ⟨high+low,h,hPos,count,rows,rowInj,rowValid,rowFree,mass,width,?_,?_⟩
  · rw [occV,Fin.sum_univ_add]
    simp only [rows,leftDeg,rightDeg,bigBlocks,smallBlocks,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_id,mul_one]
    rw [Nat.mul_comm high 2]
    exact bound
  · rw [occP,Fin.sum_univ_add]
    simp only [rows,leftLen,rightLen,bigBlocks,smallBlocks,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_id,mul_one]
    rw [Nat.mul_comm high 2]
    exact bound

end OnlineReachabilityPreservers.SourceAudit
