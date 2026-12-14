import OnlineReachabilityPreservers.OrbitBudget
import OnlineReachabilityPreservers.OrderedDensity

/-! Both populations have bounded upper tails relative to the mass
left in the rectangle. The cost of the final extraction is logarithmic
in the inverse retained fraction and independent of the cutoff. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Orbit
open Finset SharedBins RowBand OrderedExpansion

theorem density {n p k M U D : ℕ} (positive : 0 < M) (enough : M ≤ 2*D*U)
    (under : U ≤ M) (cut : Small n p k M U) : Clean n p k M (densityLoss (40*D)) := by
  let C := 40*D
  obtain ⟨v,hv,t,ht,out,nd,ok,saved,upper,lc,dc⟩ := cut
  have keep : M ≤ C * mass out :=
    enough.trans ((Nat.mul_le_mul_left _ saved).trans_eq (by unfold C; ring))
  let S := pieceIncidences out univ
  have count : S.card = ∑ j, (out j).length := pieceIncidences_card nd univ
  have pos : 0 < mass out := Nat.pos_of_mul_pos_left (positive.trans_le keep)
  have hit : S.Nonempty := card_pos.mp (count.symm ▸ pos)
  have pay {a b c : ℕ} (size : a ≤ c) (cap : b ≤ 4*M/c) :
      16 * (a*b) ≤ width C * S.card := by
    rw [count,width,Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _
      ((Nat.mul_le_mul size cap).trans ((Nat.mul_div_le _ _).trans (Nat.mul_le_mul_left _ keep)))
  have fr : BandLimit S Prod.fst (width C) := by
    right
    intro i
    unfold S
    rw [projectionFiberCard_row,List.toFinset_card_of_nodup (nd _)]
    exact pay ((card_le_univ _).trans (by simpa using ht)) (lc i)
  have fg : BandLimit S Prod.snd (width C) := by
    right
    intro z
    unfold S
    rw [projectionFiberCard_vertex]
    exact pay ((card_le_univ _).trans (by simpa using hv)) (dc z)
  obtain ⟨T,sub,active,rr,rg,dr,dg⟩ :=
    exists_band_density_block Prod.fst Prod.snd hit fr fg
  let F := 1024*(Nat.log 2 (width C)+1)
  have transfer {a : ℕ} {f : Fin t × Fin v → Fin a} (d : BandDensity (width C) S T f) :
      (∑ i, (out i).length) * (T.image f).card ≤ F*T.card*a := by
    rw [← count]
    exact d.trans (Nat.mul_le_mul_left _ (by simpa using card_le_univ (S.image f)))
  obtain ⟨w,hw,q,hq,clean,simple,legal,lower,cap,caps⟩ :=
    regularization_list_output_average_of_density_block (k := k) true out nd ok pos T sub
      active rr rg (by unfold F; positivity : 0 < F) (transfer dr) (transfer dg)
  refine ⟨w,hw.trans hv,q,hq.trans ht,clean,simple,legal,?_,cap.trans (upper.trans under),caps⟩
  rw [densityLoss,mul_assoc]
  exact keep.trans (Nat.mul_le_mul_left _ lower)

end OnlineReachabilityPreservers.Orbit
