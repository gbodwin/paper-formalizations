import OnlineReachabilityPreservers.SynchronizedFullCleaning

/-! The lower path-length charge uses only the noninitial slots.
With at most 8p/31 slots, a 97/300 share suffices. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.River
open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p M K q D : ℕ}

theorem floor_bound (pos : 0 < p) (large : 8*p ≤ M) :
    31*M ≤ 8*(4*M/p*p) := by
  have := four_average_width_product pos (M:=M)
  omega

theorem slots (pos : 0 < p) (large : 8*p ≤ M) (cap : q*(4*M/p) ≤ M) :
    31*q ≤ 8*p := by
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < M)
  calc
    _ = q*(31*M) := by ring
    _ ≤ q*(8*(4*M/p*p)) := Nat.mul_le_mul_left _ (floor_bound pos large)
    _ = 8*p*(q*(4*M/p)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ cap

theorem score (hp : 0 < p) (hm : 0 < M) (upper : K ≤ M)
    (pay : 97*M ≤ 300*K) (cap : 31*M ≤ 8*D) (fit : 31*q ≤ 8*p) :
    (M:ℝ)/512 ≤ (K:ℝ) - (K:ℝ)^2/(4*(D:ℝ)) - (M:ℝ)/4 - (M:ℝ)/(4*(p:ℝ))*q := by
  have m : (0:ℝ) < M := by exact_mod_cast hm
  have pp : (0:ℝ) < p := by exact_mod_cast hp
  have maxK : (K:ℝ) ≤ M := by exact_mod_cast upper
  have minK : 97*(M:ℝ) ≤ 300*K := by exact_mod_cast pay
  have d : 31*(M:ℝ) ≤ 8*D := by exact_mod_cast cap
  have c : 31*(q:ℝ) ≤ 8*p := by exact_mod_cast fit
  have path : (M:ℝ)/(4*(p:ℝ))*q ≤ (2/31)*(M:ℝ) := by
    field_simp
    linarith only [c]
  have bound : (M:ℝ)/512 + (M:ℝ)/4 + (2/31)*(M:ℝ) ≤ (K:ℝ) - (K:ℝ)^2/(4*(D:ℝ)) := by
    rw [le_sub_comm]
    apply (div_le_iff₀ (by linarith : (0:ℝ)<4*D)).mpr
    have prod := mul_nonneg (show (0:ℝ) ≤ 300*K-97*M by linarith)
      (show (0:ℝ) ≤ (31:ℝ)*M-2*((K:ℝ)+97/300*M) by linarith)
    have charge := mul_le_mul_of_nonneg_right d
      (show (0:ℝ) ≤ (K:ℝ)-((M:ℝ)/512 + (M:ℝ)/4 + (2/31)*(M:ℝ)) by linarith)
    nlinarith only [prod,charge,sq_nonneg (M:ℝ)]
  linarith only [path,bound]

theorem clean {I : Type*} [LinearOrder I] [Fintype I] {k : ℕ}
    (rows : I → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) k)
    (hn : 0 < n) (hp : 0 < p) (dense : 8*n ≤ M) (long : 8*p ≤ M)
    (cap : Fintype.card I*(4*M/p) ≤ M) (length : ∀ i, (rows i).length ≤ 4*M/p)
    (upper : (∑ i, (rows i).length) ≤ M) (share : 97*M ≤ 300*∑ i, (rows i).length) :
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
  have count := slots hp long cap
  refine regularization_list_frozen_trim_vertices_quadratic_of_width pieces nd ok hn hp
    (by omega) (by omega) (by decide : 0 < 512) full filled
    (rest.le.trans_eq (Fintype.card_fin n)) (by omega)
    (fun i => (splitListVertices_length rows D i).trans_le (length i)) bound (mass.trans_le upper) ?_
  dsimp only
  rw [mass]
  exact score hp (by omega) upper share (floor_bound hn dense) count

end OnlineReachabilityPreservers.River
