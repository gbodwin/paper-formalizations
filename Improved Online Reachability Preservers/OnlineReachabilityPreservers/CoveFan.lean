import OnlineReachabilityPreservers.CoveBand

/-! Maximize the set of distinct distance bands subject to disjointness
of the external rows. Its rows and bands together meet every return. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cove
open Finset Detour HalfCrossing Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p W M k b h r : ℕ} {rows src sel : Family n p}
variable {i : Fin p} {z : Fin n} {T : Finset (Fin (n+1))}

def Packed (src sel : Family n p) (W k : ℕ) (i : Fin p) (z : Fin n)
    (T : Finset (Fin (n+1))) : Prop :=
  ∃ f : Fin (n+1) → List (Fin p), (∀ t ∈ T, Incident src sel W k i z t (f t)) ∧
    (↑T : Set (Fin (n+1))).PairwiseDisjoint fun t => (f t).toFinset

def Fan (src sel : Family n p) (W k b : ℕ) (i : Fin p) (z : Fin n) :=
  ∃ T, b < T.card ∧ Packed src sel W k i z T

theorem Packed.extend {f : Fin (n+1) → List (Fin p)}
    (good : ∀ t ∈ T, Incident src sel W k i z t (f t))
    (apart : (↑T : Set (Fin (n+1))).PairwiseDisjoint fun t => (f t).toFinset)
    {t : Fin (n+1)} {a : List (Fin p)} (new : Incident src sel W k i z t a)
    (fresh : t ∉ T) (off : ∀ j ∈ a, j ∉ T.biUnion fun s => (f s).toFinset) :
    Packed src sel W k i z (insert t T) := by
  let g (s) := if s = t then a else f s
  have eq {s} (m : s ∈ T) : g s = f s := by simp [g,ne_of_mem_of_not_mem m fresh]
  refine ⟨g,?_,?_⟩
  · intro s m
    rcases mem_insert.mp m with rfl|on
    · simpa [g] using new
    rw [eq on]
    exact good s on
  rw [coe_insert,Set.pairwiseDisjoint_insert]
  constructor
  · intro s hs u hu ne
    change Disjoint (g s).toFinset (g u).toFinset
    rw [eq hs,eq hu]
    exact apart hs hu ne
  intro s hs _
  rw [eq hs,show g t = a by simp [g]]
  exact Finset.disjoint_left.mpr fun j hj jm =>
    off _ (List.mem_toFinset.mp hj) (mem_biUnion.mpr ⟨s,hs,jm⟩)

theorem mask_of_no_fan (no : ¬ Fan src sel W k b i z) :
    ∃ B T, i ∉ B ∧ B.card ≤ b*(k-4) ∧ T.card ≤ b ∧ Mask src sel W k i z B T := by
  classical
  let pool := univ.filter (Packed src sel W k i z)
  have empty : ∅ ∈ pool := mem_filter.mpr ⟨mem_univ _,fun _ => [],by simp,by simp⟩
  obtain ⟨U,m,best⟩ := exists_max_image pool card ⟨_,empty⟩
  have ok := (mem_filter.mp m).2
  have small : U.card ≤ b := le_of_not_gt fun big => no ⟨U,big,ok⟩
  obtain ⟨f,good,apart⟩ := ok
  let B := U.biUnion fun s => (f s).toFinset
  have spec (s) (on : s ∈ U) : i ∉ f s ∧ (f s).length ≤ k-4 := by
    obtain ⟨_,_,_,_,_,ret,_⟩ := good s on
    exact ret.2.2.2.2
  refine ⟨B,U,?_,?_,small,?_⟩
  · intro mem
    obtain ⟨s,on,bad⟩ := mem_biUnion.mp mem
    exact (spec s on).1 (List.mem_toFinset.mp bad)
  · refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _s ∈ U, (k-4) := sum_le_sum fun s on =>
        (List.toFinset_card_le _).trans (spec s on).2
      _ = U.card*(k-4) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ small
  intro t a inc
  by_contra! bad
  have larger := Packed.extend good apart inc bad.1 bad.2
  have bound := best _ (mem_filter.mpr ⟨mem_univ _,larger⟩)
  rw [card_insert_of_notMem bad.1] at bound
  omega

end OnlineReachabilityPreservers.Cove
