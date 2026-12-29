import Spanning.NeighborDraw

namespace Spanning.Neighbor
open Random Memory Finset
variable {n j w : ℕ} {I : Input n} {v : Vertex n}

theorem test_bound (live : 0 < I.degree v) (width : n ≤ 2^w) (j : ℕ)
    (g : Option (Vertex n) → ℚ) (nn : ∀ u, 0 ≤ g u) (bad : g none = 1) :
    average (fun x : Rect j w => g (draw I v x).val) ≤
      (∑ u ∈ (I.neighbors v).toFinset, g (some u))/((I.neighbors v).toFinset.card:ℚ)+1/2^j := by
  rw [← neighbor_mean]
  apply le_trans _ (mean_error live j _ (fun i _ => nn _))
  rw [← choose_mean _ ((I.degree_small v).le.trans width)]
  apply le_of_eq
  apply average_congr
  intro x
  rw [(faithful ..).1]
  cases Random.choose (I.degree v) x with
  | none => exact bad
  | some i => rfl

theorem uniform (live : 0 < I.degree v) (width : n ≤ 2^w) (j : ℕ)
    (S : Finset (Vertex n)) :
    let N := (I.neighbors v).toFinset
    let p := ((N ∩ S).card:ℚ)/N.card
    let q := average fun x : Rect j w =>
      Single.successValue (fun u => if u ∈ S then 1 else 0) (draw I v x).val
    p-1/2^j ≤ q ∧ q ≤ p+1/2^j := by
  intro N p q
  have h : N.Nonempty := by
    apply card_pos.mp
    rw [List.toFinset_card_of_nodup (I.unique v)]
    exact live
  have r := Single.interval h (fun x : Rect j w => (draw I v x).val) _
    (test_bound live width j) (fun u => if u ∈ S then 1 else 0)
    (by intro u; split <;> norm_num)
  have e : (∑ u ∈ N, if u ∈ S then (1:ℚ) else 0) = ((N ∩ S).card:ℚ) := by
    rw [← sum_filter,filter_mem_eq_inter]
    simp
  dsimp only at r
  rw [e] at r
  exact r

theorem timeout (live : 0 < I.degree v) (width : n ≤ 2^w) (j : ℕ) :
    average (fun x : Rect j w => if (draw I v x).val = none then 1 else 0) ≤ 1/2^j := by
  simpa using test_bound live width j (fun z => if z = none then 1 else 0)
    (by intro z; split <;> norm_num) rfl

end Spanning.Neighbor
