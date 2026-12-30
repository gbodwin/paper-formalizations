import OnlineReachabilityPreservers.LateIncidence
import OnlineReachabilityPreservers.LocalOrderExtremal

/-! One application after any finite iterate gives first exponent
three quarters, with the usual update of the second exponent. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Late
open Finset

universe u v
local notation "ListBefore" => SourceAudit.BeforeIn

theorem improved (k : ℕ) :
    ∃ C ≥ 1, OnlineListIncidenceBound.{u,v} (3/4) (onlineSecondExponent (k+1)) C := by
  obtain ⟨α, ⟨ha,hz⟩, _⟩ := theorem38_root
  obtain ⟨_, hsec, hfirst, _, _⟩ := theorem38_exponent_limits ha hz
  obtain ⟨C,hC,prior⟩ := theorem38_list_unique_iteration.{u,v} k
  have next : onlineSecondExponent (k+1) = onlineExponentStep (onlineSecondExponent k) :=
    Function.iterate_succ_apply' _ _ _
  have hβ := hsec (k+1)
  rw [next] at hβ ⊢
  have b := hsec k
  have a := hfirst k
  exact update hC ((by norm_num : (29/40:ℝ) ≤ 8/11).trans a.1) a.2
    b.1 (b.2.trans ha.2).le hβ.1 (hβ.2.trans ha.2).le prior

/-- Every finite iterate on arbitrary simple path lists. Pruning keeps the
arrival order and loses at most a factor two in incidence mass. -/
theorem lists (k : ℕ) :
    ∃ C ≥ 1, ∀ (V : Type u) [LinearOrder V] [Fintype V] (p : ℕ)
      (paths : Fin p → List V), (∀ i, (paths i).Nodup) → HalfBridgeFree (ListBefore paths) 4 →
      (∑ i, ((paths i).length : ℝ)) ≤
        C*onlineRate (3/4) (onlineSecondExponent (k+1)) (Fintype.card V) p := by
  obtain ⟨B, hB, bound⟩ := improved.{u,0} k
  refine ⟨2*B, by linarith, ?_⟩
  intro V _ _ p paths simple free
  let kept := removeOppositeIntersections paths
  have half := removeOppositeIntersections_mass simple free (by decide)
  have retained := bound V (Fin p) kept
    (fun i => (removeOppositeIntersections_sublist paths i).nodup (simple i))
    (fun ne a b c d => removeOppositeIntersections_unique simple free (by decide) ne a b c d)
    (removeOppositeIntersections_halfFree simple free)
  rw [Fintype.card_fin] at retained
  calc
    _ ≤ 2 * ∑ i, ((kept i).length : ℝ) := by exact_mod_cast half
    _ ≤ 2 * (B*onlineRate (3/4) (onlineSecondExponent (k+1)) (Fintype.card V) p) :=
      mul_le_mul_of_nonneg_left retained (by norm_num)
    _ = _ := by ring

theorem ordered (k : ℕ) :
    ∃ C ≥ 1, OnlineIncidenceBound.{u,v} (3/4) (onlineSecondExponent (k+1)) C := by
  obtain ⟨C,hC,prior⟩ := improved.{u,v} k
  refine ⟨C,hC,?_⟩
  intro V I _ _ _ _ paths free
  let rows i := (paths i).sort
  have simple (i) : (rows i).Nodup := sort_nodup _ _
  have one {i j : I} {x y : V} (ne : i ≠ j)
      (xi : x ∈ rows i) (xj : x ∈ rows j) (yi : y ∈ rows i) (yj : y ∈ rows j) : x = y :=
    path_intersection_unique (by decide : 2 ≤ 4) free ne
      ((mem_sort _).mp xi) ((mem_sort _).mp xj) ((mem_sort _).mp yi) ((mem_sort _).mp yj)
  have ok : HalfBridgeFree (ListBefore rows) 4 := by
    intro j hj b earlier
    exact free hj (b.mapPaths id Function.injective_id
      (fun _ _ _ step => listBefore_of_sorted_finset step)) earlier
  simpa only [rows,length_sort] using prior V I rows simple one ok

end OnlineReachabilityPreservers.Late
