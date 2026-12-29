import LocalError.DemandFour
namespace LocalError.Pairwise
open Finset Ordered Network DP SimpleGraph
variable {V : Type} [DecidableEq V] [Fintype V] {vs : List V}

/-- The first term charges exactly one cached peak sweep per active ordered demand. -/
theorem pass_exact (G : SimpleGraph V) [DecidableRel G.Adj] (hv : ∀ v, v ∈ vs)
    (hd : vs.Nodup) (w : Sym2 V → ℚ) (P : Finset (V × V)) (d b m k : ℕ) :
    let n := Fintype.card V
    let H := seed G vs w d
    let f := memo vs P (classify G vs w H m k)
    let R := (hit vs P (fun z => (f z).large) d 6 (d*(k+1))).1
    let T := (hit vs P (fun z => (f z).right) b 12 (d*(m+1))).1
    (pass G vs w P d b m k).slots =
      (∑ z ∈ P, (peakSweep G vs w univ z.2 0 (n-1)).slots) +
        R.card*scans n 0 + T.card*scans n k := by
  have he : vs.toFinset = univ := by ext; simp [hv]
  have hl := (List.toFinset_card_of_nodup hd).symm
  rw [he,card_univ] at hl
  have len (S : Finset V) : (vs.filter fun v => decide (v ∈ S)).length = S.card := by
    rw [← List.toFinset_card_of_nodup (hd.filter _)]
    simp [List.toFinset_filter,he]
  intro n H f R T
  unfold pass
  dsimp only
  rw [active_length hv hd,
      gather_slots _ _ _ (scans n 0) (fun x => by
        simp [DP.tree,table,sweep_charge,hl,scans,n]),
      gather_slots _ _ _ (scans n k) (fun x => by
        simp [links,table,sweep_charge,hl,scans,n]),len,len]
  have h : (∑ z ∈ P, (peakSweep G vs w univ z.2 0 (n-1)).slots) =
      P.card*scans n 0 := by simp [peakSweep_charge,hl,scans,n]
  rw [h]

end LocalError.Pairwise
