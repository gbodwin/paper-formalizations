import OnlineReachabilityPreservers.QuayPrice

/-! Trim one legal class, charging its actual number of slots. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Quay
open River
open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p M K q D : ℕ}

theorem clean {I : Type*} [LinearOrder I] [Fintype I] {k : ℕ}
    (rows : I → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) k)
    (hn : 0 < n) (hp : 0 < p) (dense : 8*n ≤ M) (long : 8*p ≤ M)
    (cap : 2*(Fintype.card I*(4*M/p)) ≤ 7*M) (length : ∀ i, (rows i).length ≤ 4*M/p)
    (upper : (∑ i, (rows i).length) ≤ M) (share : 257*M + 68*(Fintype.card I*(4*M/p)) ≤ 1000*∑ i, (rows i).length) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
      (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) k ∧ M ≤ 512*∑ i, (out i).length ∧
      (∑ i, (out i).length) ≤ M ∧ frozenListCaps n p M out := by
  let D := 4*M/n
  let pieces := splitListVertices rows D
  have pos : 0 < D := Nat.div_pos (by omega) hn
  have nd (i) := splitListVertices_simple rows D i (simple i)
  have ok : localOrderAdmissible false k pieces :=
    free.split_list_vertices_any (·.fst) (fun {i _ _} => splitListVertices_step (simple i))
  have mass : (∑ i, (pieces i).length) = ∑ i, (rows i).length :=
    sum_congr rfl fun i _ => splitListVertices_length rows D i
  obtain ⟨full,filled,rest⟩ := splitListVertices_full_block_profile rows pos
  have bound (v : ListVertexBlockIndex rows D) :
      (occurrences (fun i => (pieces i).toFinset) v).card ≤ D := by
    simpa only [pieces,splitListVertices_toFinset] using
      splitVertices_degree (fun i => (rows i).toFinset) pos v
  have count := Nat.mul_le_mul_right (Fintype.card I) (floor_bound hp long)
  rw [show 8*(4*M/p*p)*Fintype.card I = 8*(Fintype.card I*(4*M/p))*p by ring] at count
  have fullCount : Fintype.card I ≤ p := by
    have t := Nat.mul_le_mul_right p cap
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 31*M)
    linarith only [t,count,Nat.zero_le (M*p)]
  refine regularization_list_frozen_trim_vertices_quadratic_of_width pieces nd ok hn hp
    (by omega) (by omega) (by decide : 0 < 512) full filled
    (rest.le.trans_eq (Fintype.card_fin n)) (by omega)
    (fun i => (splitListVertices_length rows D i).trans_le (length i)) bound (mass.trans_le upper) ?_
  dsimp only
  rw [mass]
  exact price hp (by omega) upper share (floor_bound hn dense) long cap

end OnlineReachabilityPreservers.Quay
