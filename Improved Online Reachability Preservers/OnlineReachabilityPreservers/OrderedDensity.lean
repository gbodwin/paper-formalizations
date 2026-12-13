import OnlineReachabilityPreservers.OrderedLength

/-! Apply the degree split on the uniform paths, then pass to the
two bounded incidence distributions at the new output averages. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.OrderedExpansion
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p h k W : ℕ} {rows mid kept : Fin p → List (Fin n)}
  {i j a b c d : Fin p} {x y z t u v : Fin n}
open Comparison RowBand TerminalCut
variable {C g r K : ℕ}

def width (C : ℕ) := 16 * (4 * C)
def densityLoss (C : ℕ) := C * (25600 * (1024 * (Nat.log 2 (width C)+1)))

private theorem bands (deg : UpperDegree rows k C)
    (even : ∀ i, p * (rows i).length = mass rows) :
    let M := ∑ j, (rows j).length
    ∃ v ≤ n, ∃ out : Fin p → List (Fin v),
      (∀ i, (out i).Nodup) ∧ HalfBridgeFree (Before out) k ∧
      M ≤ C * (∑ i, (out i).length) ∧ (∑ i, (out i).length) ≤ M ∧
      BandLimit (pieceIncidences out univ) Prod.fst (width C) ∧
      BandLimit (pieceIncidences out univ) Prod.snd (width C) := by
  intro M
  obtain ⟨size,A,copies,fit,sub,nd,ok,_,cap,mass⟩ := deg
  let e := Fintype.equivFin A
  let out (i : Fin p) := (copies i).map e
  have outSimple (i) : (out i).Nodup := (nd i).map e.injective
  have allowed : HalfBridgeFree (Before out) k :=
    localOrderAdmissible_map_vertex_embedding (half := true) (k := k) copies nd e.toEmbedding ok
  have len (i) : (out i).length ≤ (rows i).length := by
    simpa only [out,List.length_map] using (sub i).length_le
  have lower : M ≤ C * ∑ i, (out i).length := by
    simpa only [M,out,List.length_map] using mass
  let T := pieceIncidences out univ
  have count : T.card = ∑ i, (out i).length := pieceIncidences_card outSimple univ
  have paid {a j : ℕ} (le : j ≤ 4) (bound : a ≤ j * M) :
      16 * a ≤ width C * T.card := by
    rw [count,width,Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (bound.trans (Nat.mul_le_mul le lower))
  refine ⟨_,by simpa only [Fintype.card_coe] using fit,out,outSimple,allowed,lower,
    sum_le_sum (fun i _ => len i),.inr ?_,.inr ?_⟩
  · intro i
    rw [projectionFiberCard_row,List.toFinset_card_of_nodup (outSimple i)]
    have bound : (T.image Prod.fst).card ≤ p := by simpa using card_le_univ (T.image Prod.fst)
    exact paid (show 1 ≤ 4 by decide) ((Nat.mul_le_mul bound (len i)).trans_eq (by rw [one_mul]; exact even i))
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
  exact paid le_rfl ((Nat.mul_le_mul_right _ bound).trans (cap _))


theorem regular (positive : 0 < mass rows) (deg : UpperDegree rows k C)
    (even : ∀ i, p * (rows i).length = mass rows) :
    Clean n p k (mass rows) (densityLoss C) := by
  obtain ⟨v,hv,out,nd,ok,keep,upper,fr,fg⟩ := bands deg even
  let S := pieceIncidences out univ
  have count : S.card = ∑ j, (out j).length := pieceIncidences_card nd univ
  have pos := Nat.pos_of_mul_pos_left (positive.trans_le keep)
  have hit : S.Nonempty := card_pos.mp (count.symm ▸ pos)
  obtain ⟨T,sub,active,rr,rg,dr,dg⟩ :=
    exists_band_density_block Prod.fst Prod.snd hit fr fg
  let F := 1024*(Nat.log 2 (width C)+1)
  have transfer {a : ℕ} {f : Fin p × Fin v → Fin a} (d : BandDensity (width C) S T f) :
      (∑ i, (out i).length) * (T.image f).card ≤ F*T.card*a := by
    rw [← count]
    exact d.trans (Nat.mul_le_mul_left _ (by simpa using card_le_univ (S.image f)))
  obtain ⟨w,hw,q,hq,clean,simple,legal,lower,cap,caps⟩ :=
    regularization_list_output_average_of_density_block (k := k) true out nd ok pos T sub
      active rr rg (by unfold F; positivity : 0 < F) (transfer dr) (transfer dg)
  refine ⟨w,hw.trans hv,q,hq,clean,simple,legal,?_,cap.trans upper,caps⟩
  rw [densityLoss,mul_assoc]
  exact keep.trans (Nat.mul_le_mul_left _ lower)

end OnlineReachabilityPreservers.OrderedExpansion
