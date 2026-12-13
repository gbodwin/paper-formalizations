import OnlineReachabilityPreservers.CrossingPacking

/-! A cover can pay for any used endpoint, including an interior
step. A maximal packing supplies a cover. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Crossing
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k h r : ℕ} {src : Fin p → List (Fin n)}

/-- A small set hitting all residual returns suffices. -/
theorem frozen_cover (ss : ∀ i, (src i).Nodup) (free : BridgeFree (Before src) k)
    (hn : 0 < n) (hp : 0 < p) (large : 2 ≤ h) (target : h+5 ≤ k)
    (pos : 0 < r) (budget : 2*r+7 ≤ k)
    (dense : scale r * max n p ≤ ∑ i, (src i).length)
    (room : (scale r)^7 * min n p ≤ 512*(∑ i, (src i).length) ∨
      (scale r)^42 * (n*p)^3 ≤ (512 * max n p)^7)
    (cover : let M := ∑ i, (src i).length
             ∃ U, 20 * Finset.card U ≤ M ∧
               ∀ F, Residual src (4*M/p) r h F → ¬Disjoint F U) :
    let M := ∑ i, (src i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
      Function.Injective out ∧ (∀ j, out j ≠ [] ∧ (out j).Nodup) ∧
      BridgeFree (Before out) (h+5) ∧
      M ≤ 16*(∑ j, (out j).length) ∧ (∑ j, (out j).length) ≤ M ∧ frozenListCaps n p M out := by
  intro M
  have high : 8*max n p ≤ M :=
    (Nat.mul_le_mul_right _ (show 8 ≤ scale r by rw [scale_eq];omega)).trans dense
  have dn : 8*n ≤ M := by omega
  have dp : 8*p ≤ M := by omega
  by_cases many : M ≤ 20*cost src (4*M/p) r
  · have size := heavy ss free hn hp budget pos (by change p ≤ M;omega) dense many
    have lattice := overlap (show 0 < M by omega) room size
    obtain ⟨v,hv,q,hq,out,d,s,f,keep,cap,caps⟩ :=
      exists_frozen_full_all_of_symmetric_density hn hp dn dp lattice
    exact ⟨v,hv,q,hq,out,d,s,fun j _ => f j,by omega,cap,caps⟩
  have ok : BridgeFree (Before src) (h+5) := fun _ le => free (le.trans target)
  obtain ⟨U,cheap,hit⟩ := cover
  obtain ⟨pieces,sub,allowed,total⟩ := erase_cover ss ok large hit
  have roomW : 3*M ≤ p*(4*M/p) := by
    have le := Nat.lt_mul_div_succ (4*M) hp
    rw [mul_add,mul_one] at le
    omega
  have width : 0 < 4*M/p := Nat.div_pos (by omega) hp
  have gain : 9*M ≤ 10*(∑ j, (pieces j).length) := by
    change M ≤ (∑ j, (pieces j).length) + cost src (4*M/p) r + U.card at total
    change 20*U.card ≤ M at cheap
    omega
  have upper : (∑ j, (pieces j).length) ≤ M :=
    (sum_le_sum fun j _ => (sub j).length_le).trans_eq (splitListPaths_size src ss _)
  obtain ⟨v,hv,q,hq,out,nd,f,keep,cap,caps⟩ :=
    Detour.Ledger.trim ss hn hp dn (by omega) le_rfl roomW pieces
      (fun j => (sub j).nodup (List.filter_sublist.nodup (ss j.fst))) allowed
      (fun j => (sub j).length_le.trans (localPathBlock_length _ (ss _) width _)) upper gain
  obtain ⟨inj,ne⟩ := frozen_length_distinct_of_large_mean nd f.halfFree (by omega) hp (by omega) caps
  exact ⟨v,hv,q,hq,out,inj,fun j => ⟨ne _,nd _⟩,f,keep,cap,caps⟩

/-- The only additional test at the original cutoff is on packings
of long returns in the blocks surviving short-start deletion. -/
theorem frozen_packing (src : Fin p → List (Fin n))
    (ss : ∀ i, (src i).Nodup) (free : BridgeFree (Before src) (h+5))
    (hn : 0 < n) (hp : 0 < p) (pos : 0 < r) (budget : 2*r+2 ≤ h)
    (dense : 491520*r*max n p ≤ ∑ i, (src i).length)
    (room : (491520*r)^42 ≤ max n p)
    (sparse : let M := ∑ i, (src i).length
              ∀ U, Packed src (4*M/p) r h U → 20*U.card ≤ M) :
    let M := ∑ i, (src i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
      Function.Injective out ∧ (∀ j, out j ≠ [] ∧ (out j).Nodup) ∧
      BridgeFree (Before out) (h+5) ∧
      M ≤ 16*(∑ j, (out j).length) ∧ (∑ j, (out j).length) ≤ M ∧ frozenListCaps n p M out := by
  let M := ∑ i, (src i).length
  obtain ⟨U,pack,hit⟩ := maximal src (4*M/p) r h
  exact frozen_cover ss free hn hp (by omega) le_rfl pos (by omega)
    (by rw [scale_eq];exact dense) (.inr (ample (by rw [scale_eq];exact room))) ⟨U,sparse _ pack,hit⟩

end OnlineReachabilityPreservers.Crossing
