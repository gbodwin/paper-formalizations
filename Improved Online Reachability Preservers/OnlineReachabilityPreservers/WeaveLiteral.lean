import OnlineReachabilityPreservers.WeaveIndex

/-! The two new asymptotic bounds and the earlier bounds with smaller
absolute constants all hold for the same literal cleaned witness. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ}

private theorem cap_transfer {a H W T c : ℕ} (r : ℕ) (pc : 0 < c) (pa : 0 < a)
    (upper : H^r ≤ a*(c*W)^r) (keep : min H W ≤ 18*392*T) :
    H^r ≤ a*((c*(18*392))*T)^r := by
  rw [mul_assoc c]
  rcases le_total H W with h|h
  · rw [min_eq_left h] at keep
    exact (Nat.pow_le_pow_left (keep.trans (Nat.le_mul_of_pos_left _ pc)) r).trans
      (Nat.le_mul_of_pos_left _ pa)
  · rw [min_eq_right h] at keep
    exact upper.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left c keep) _))

set_option exponentiation.threshold 300 in
theorem literal_half_three_maximum_four_bounds (hn : 0 < n) (hp : 0 < p)
    (feasible : ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3) :
    ∃ half : Fin p → List (Fin n), Function.Injective half ∧
      (∀ i, half i ≠ [] ∧ (half i).Nodup) ∧ HalfBridgeFree (Before half) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (half i).length) ∧
      ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
        BridgeFree (Before clean) 3 ∧ listOutputAverageCaps clean ∧
        let H := ∑ i, (half i).length
        let T := ∑ i, (clean i).length
        T ≤ H ∧ H^270 ≤ (max n p)^17*((5632*(18*392))*T)^270 ∧
        H^165 ≤ (min n p)^17*((5632*(18*392))*T)^165 ∧
        H^15 ≤ max n p*((704*(18*392))*T)^15 ∧ H^9 ≤ min n p*((704*(18*392))*T)^9 := by
  obtain ⟨half,dist,rows,legal,maximal,dense,long⟩ :=
    localOrderDistinctExtremal_isDense (k := 3) true hp feasible
  have pCap := distinctPathCount_le_square half dist (fun i => (rows i).1) (fun i => (rows i).2)
    (by decide : 2 ≤ 3) legal
  obtain ⟨full,simple,free,top,vd,rd⟩ := localOrderExtremal_isDense n p 3 false hn hp
  have both := full_three_controls_half_three hn hp top vd rd half (fun i => (rows i).2) legal
  have sharp := Weave.indexed hn hp top (max_le vd rd) half (fun i => (rows i).2) legal
  let H := ∑ i, (half i).length
  let W := ∑ i, (full i).length
  let L := min H W
  have vn : n ≤ L := le_min dense vd
  have rp : p ≤ L := le_min long rd
  obtain ⟨part,sp,all,total⟩ := full_three_cap_mass (L := L) full simple free (min_le_right ..)
  obtain ⟨v,hv,q,hq,clean,inj,ne,nd,ok,retain,under,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := false) (k := 3)
      (retention := 392) (by decide) hn hp vn rp pCap (by
        have result := regularization_list_output_average_short part sp false (k := 3) all le_rfl
          hn hp (vn.trans_eq total.symm) (rp.trans_eq total.symm)
        rwa [total] at result)
  exact ⟨half,dist,rows,legal,maximal,v,hv,q,hq,clean,inj,fun i => ⟨ne i,nd i⟩,
    ok,caps,under.trans (min_le_left ..),
    cap_transfer 270 (by decide : 0 < 5632) (pow_pos (hn.trans_le (le_max_left n p)) 17) sharp.1 retain,
    cap_transfer 165 (by decide : 0 < 5632) (pow_pos (lt_min hn hp) 17) sharp.2 retain,
    cap_transfer 15 (by decide : 0 < 704) (hn.trans_le (le_max_left n p)) both.1 retain,
    cap_transfer 9 (by decide : 0 < 704) (lt_min hn hp) both.2 retain⟩

end OnlineReachabilityPreservers
