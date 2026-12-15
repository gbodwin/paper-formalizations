import OnlineReachabilityPreservers.ZoneNectarRatio

/-! One cleaned literal witness, chosen before the scales. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Nectar
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M k r H A G a b h j q : ℕ}

theorem literal (hn : 0 < n) (hp : 0 < p)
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

        T ≤ H ∧ ∀ q A G : ℕ, 0 < q → 0 < G → G ≤ A → max n p ≤ q^A →
          q^G*max n p ≤ (min n p)^2 →
          let D := 4*A^2+2*G^2
          q^(3*(A*G^2))*(max n p)^D*H^(3*D) ≤
            ((min n p)^2)^D*(99*(18*392*T))^(3*D) := by
  obtain ⟨half,dist,rows,legal,maximal,dense,long⟩ :=
    localOrderDistinctExtremal_isDense (k := 3) true hp feasible
  have pCap := distinctPathCount_le_square half dist (fun i => (rows i).1) (fun i => (rows i).2)
    (by decide : 2 ≤ 3) legal
  obtain ⟨full,simple,free,top,vd,rd⟩ := localOrderExtremal_isDense n p 3 false hn hp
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

  refine ⟨half,dist,rows,legal,maximal,v,hv,q,hq,clean,inj,fun i => ⟨ne i,nd i⟩,
    ok,caps,under.trans (min_le_left ..),?_⟩
  intro z A G hz pos small size gap D
  unfold L at retain
  rcases le_total H W with low|high
  · rw [min_eq_left low] at retain
    exact Nat.mul_le_mul (factor hz gap feasibleFactor)
      (Nat.pow_le_pow_left (retain.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 99))) _)
  rw [min_eq_right high] at retain
  exact (indexed hn hp top (max_le vd rd) half (fun i => (rows i).2) legal hz pos small size gap).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ retain) _))

end OnlineReachabilityPreservers.Nectar
