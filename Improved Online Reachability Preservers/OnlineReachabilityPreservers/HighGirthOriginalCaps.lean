import OnlineReachabilityPreservers.FrozenDistinctCleaning
import OnlineReachabilityPreservers.HighGirthDegreePacking

namespace OnlineReachabilityPreservers

open Finset SimpleGraph
local notation "Before" => SourceAudit.BeforeIn

private theorem floor_mean_coverage {M q : ℕ} (positive : 0<q) (dense : 8*q≤M) :
    7*M≤8*(M/q*q) := by
  have close := (Nat.lt_mul_div_succ M positive).le
  rw [Nat.mul_succ,Nat.mul_comm q (M/q)] at close
  omega

private theorem floor_mean_ball_coverage {M q K ball : ℕ} (positive : 0<q) (dense : 8*q≤M)
    (room : 8*ball≤q) (kept : (M/q)*(q-ball)≤K) : 3*M≤4*K := by
  have almostAll : 7*q≤8*(q-ball) := by omega
  have fullMass : 7*(M/q*q)≤8*(M/q*(q-ball)) := calc
    _ = M/q*(7*q) := by ring
    _ ≤ M/q*(8*(q-ball)) := Nat.mul_le_mul_left _ almostAll
    _ = _ := by ring
  have rounded := floor_mean_coverage positive dense
  have used := Nat.mul_le_mul_left 8 kept
  omega

private theorem high_girth_mass_of_side_room {n p M K vertexBall rowBall : ℕ}
    (hn : 0<n) (hp : 0<p) (vertexDense : 8*n≤M) (rowDense : 8*p≤M)
    (kept : ((M/p)*p≤K ∨ (M/n)*(n-vertexBall)≤K) ∧
      ((M/n)*n≤K ∨ (M/p)*(p-rowBall)≤K))
    (room : 8*vertexBall≤n ∨ 8*rowBall≤p) : 3*M≤4*K := by
  rcases room with vertexRoom | rowRoom
  · rcases kept.1 with rows | vertices
    · have filled : 7*M≤8*K := (floor_mean_coverage hp rowDense).trans (Nat.mul_le_mul_left _ rows)
      omega
    · exact floor_mean_ball_coverage hn vertexDense vertexRoom vertices
  · rcases kept.2 with vertices | rows
    · have filled : 7*M≤8*K := (floor_mean_coverage hn vertexDense).trans (Nat.mul_le_mul_left _ vertices)
      omega
    · exact floor_mean_ball_coverage hp rowDense rowRoom rows

private theorem frozen_full_from_capped_high_girth_paths {n p M cutoff : ℕ}
    (hn : 0<n) (hp : 0<p) (two : 2≤cutoff) (vertexDense : 8*n≤M) (rowDense : 8*p≤M)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (length : ∀ i, (paths i).length≤M/p)
    (degrees : ∀ v, (occurrences (fun i => (paths i).toFinset) v).card≤M/n)
    (shortCycles : ((2*cutoff:ℕ):ℕ∞) < (pathIncidenceGraph paths).egirth)
    (plenty : 3*M≤4*(∑ i, (paths i).length)) :
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤4*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  have mass : (∑ i, (paths i).length)≤M := calc
    _ ≤ ∑ _i : Fin p, M/p := sum_le_sum fun i _ => length i
    _ = (M/p)*p := by simp [Nat.mul_comm]
    _ ≤ M := Nat.div_mul_le_self _ _
  have free : BridgeFree (Before paths) cutoff := by
    intro j short
    exact ⟨fun bridge => bridge.river_ne_arc 0
      ((bridge.owners_eq_river_of_egirth id (fun {_ _} on => on) short shortCycles 0).symm)⟩
  have allowed : localOrderAdmissible false cutoff paths := free
  have capRound (q : ℕ) : M/q≤4*M/q := Nat.div_le_div_right (by omega)
  obtain ⟨v,vFit,q,qFit,clean,cleanSimple,cleanAllowed,retained,upper,caps⟩ :=
    regularization_list_frozen_after_caps_with_ratios_of_mass (retention := 4)
      (vNum := 1) (vDen := 1) (pNum := 1) (pDen := 1) paths simple allowed
      hn hp (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
      (by simp) (by simp) (fun i => (length i).trans (capRound p)) (fun v => (degrees v).trans (capRound n))
      mass (by omega)
  have cleanFree : BridgeFree (Before clean) cutoff := cleanAllowed
  obtain ⟨distinct,nonempty⟩ := frozen_length_distinct_of_large_mean cleanSimple cleanFree.halfFree two hp (by omega) caps
  exact ⟨v,vFit,q,qFit,clean,distinct,fun i => ⟨nonempty i,cleanSimple i⟩,cleanFree,retained,upper,caps⟩

/-- If either original budget dominates the appropriate incidence walk ball,
the degree-capped high-girth construction and frozen peeling retain at
least a quarter of the mass, with the two budgets and all original caps. -/
theorem exists_frozen_full_of_girth_ball_room {n p M cutoff : ℕ}
    (hn : 0<n) (hp : 0<p) (two : 2≤cutoff) (vertexDense : 8*n≤M) (rowDense : 8*p≤M)
    (room : 8*(max (M/n) (M/p)+1)^(2*cutoff-1)≤max n p) :
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤4*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let radius := 2*cutoff-1
  let ball := (max (M/n) (M/p)+1)^radius
  obtain ⟨paths,simple,length,degrees,girth,kept⟩ :=
    exists_girth_degree_capped_paths n p (M/n) (M/p) radius (by dsimp [radius]; omega)
  have roomEither : 8*ball≤n ∨ 8*ball≤p := le_max_iff.mp room
  have noShort : ((2*cutoff:ℕ):ℕ∞) < ((radius+2:ℕ):ℕ∞) := by
    exact_mod_cast (show 2*cutoff<radius+2 by dsimp [radius]; omega)
  exact frozen_full_from_capped_high_girth_paths hn hp two vertexDense rowDense paths simple length degrees
    (noShort.trans_le girth) (high_girth_mass_of_side_room hn hp vertexDense rowDense kept roomEither)

/-- The two incidence degree caps can be charged separately. If either
opposite-side walk ball fits its budget, the full-free witness retains
at least a quarter of the mass at the original averages. -/
theorem exists_frozen_full_of_alternating_girth_ball_room {n p M cutoff : ℕ}
    (hn : 0<n) (hp : 0<p) (two : 2≤cutoff) (vertexDense : 8*n≤M) (rowDense : 8*p≤M)
    (room : let degree := M/n
            let width := M/p
            let pairs := (degree*width+1)^(cutoff-1)
            8*(width*pairs)≤n ∨ 8*(degree*pairs)≤p) :
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤4*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  obtain ⟨paths,simple,length,degrees,girth,kept⟩ :=
    exists_girth_degree_capped_paths_alternating n p (M/n) (M/p) (cutoff-1)
  have noShort : ((2*cutoff:ℕ):ℕ∞) < ((2*(cutoff-1)+3:ℕ):ℕ∞) := by
    exact_mod_cast (show 2*cutoff<2*(cutoff-1)+3 by omega)
  exact frozen_full_from_capped_high_girth_paths hn hp two vertexDense rowDense paths simple length degrees
    (noShort.trans_le girth) (high_girth_mass_of_side_room hn hp vertexDense rowDense kept room)

end OnlineReachabilityPreservers
