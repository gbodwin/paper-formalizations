import LocalError.DemandPass
namespace LocalError.Pairwise
open Finset Ordered Network DP SimpleGraph
variable {V : Type} [DecidableEq V] [Fintype V] {vs : List V}

omit [Fintype V] in
theorem active_length (hv : ∀ v, v ∈ vs) (hd : vs.Nodup) (P : Finset (V × V)) :
    (active vs P).length = P.card := by
  have hn : (active vs P).Nodup := (hd.product hd).filter _
  rw [← List.toFinset_card_of_nodup hn]
  have he : (active vs P).toFinset = P := by ext ⟨x,y⟩; simp [active,hv]
  rw [he]

def ceiling (n p : ℕ) := (p+n)*scans n 0 + n*scans n n

theorem pass_slots (G : SimpleGraph V) [DecidableRel G.Adj] (hv : ∀ v, v ∈ vs)
    (hd : vs.Nodup) (w : Sym2 V → ℚ) (P : Finset (V × V)) (d b m k : ℕ)
    (hk : k ≤ Fintype.card V) :
    (pass G vs w P d b m k).slots ≤ ceiling (Fintype.card V) P.card := by
  have he : vs.toFinset = univ := by ext; simp [hv]
  have hl := (List.toFinset_card_of_nodup hd).symm
  rw [he,card_univ] at hl
  let n := Fintype.card V
  have aux (R S T : Finset V) (H : Finset (Sym2 V)) :
      (active vs P).length * scans n 0 + (gather vs R (DP.tree G vs w)).slots +
        (gather vs T (links G vs w H k S)).slots ≤ ceiling n P.card := by
    rw [active_length hv hd,
        gather_slots _ _ _ (scans n 0) (fun x => by
          simp [DP.tree,table,sweep_charge,hl,scans,n]),
        gather_slots _ _ _ (scans n k) (fun x => by
          simp [links,table,sweep_charge,hl,scans,n]),← add_mul]
    apply Nat.add_le_add
    · exact Nat.mul_le_mul_right _ (Nat.add_le_add_left ((List.length_filter_le _ _).trans hl.le) _)
    apply Nat.mul_le_mul ((List.length_filter_le _ _).trans hl.le)
    unfold scans
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ hk)))
  exact aux _ _ _ _

end LocalError.Pairwise
