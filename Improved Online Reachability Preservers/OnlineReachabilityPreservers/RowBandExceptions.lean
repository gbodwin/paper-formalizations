import OnlineReachabilityPreservers.RowBandCrossing

/-! Each occurrence may name its own bounded set of exceptional paths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RowBand
open Finset HalfCrossing Comparison
open scoped Classical
variable {n p k b r : ℕ} {rows core : Family n p}

/-- Every crossing from this occurrence requires an exceptional row.
All positions use the same width, but the set of exceptions can vary. -/
def Blocked (core : Family n p) (W k b : ℕ) (i : Fin p) (x : Fin n) : Prop :=
  ∃ B : Finset (Fin p), i ∉ B ∧ B.card ≤ b ∧
    ∀ y a, Detour.Route core x y a → a.Nodup → i ∉ a → a.length ≤ k-4 →
      y ∈ core i → block core W i y < block core W i x → ∃ j ∈ a, j ∈ B

noncomputable def targets (core : Family n p) (W k b : ℕ) (i : Fin p) : Finset (Fin n) :=
  (core i).toFinset.filter (Blocked core W k b i)

theorem isolate (ss : ∀ i, (rows i).Nodup)
    (inside : ∀ i, (core i).Sublist (rows i)) (one : Unique core) (pb : 0 < b)
    (many : mass rows ≤ r * ∑ i, (targets core (mass rows/p) k b i).card) :
    QuietCore rows k (r * (4*b)) := by
  let W := mass rows / p
  let T := targets core W k b
  let selected (i : Fin p) := (core i).filter fun x => decide (x ∈ T i)
  have simple (i) := (inside i).nodup (ss i)
  have nd (i) : (selected i).Nodup := List.filter_sublist.nodup (simple i)
  have mem (i x) : x ∈ selected i ↔ x ∈ T i := by
    simp only [selected,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun on => ⟨List.mem_toFinset.mp (mem_filter.mp on).1,on⟩⟩
  have total : mass selected = ∑ i, (T i).card := by
    refine sum_congr rfl fun i _ => ?_
    have eq : (selected i).toFinset = T i := by ext x; rw [List.mem_toFinset,mem]
    exact (List.toFinset_card_of_nodup (nd i)).symm.trans (congrArg card eq)
  have existsBad (i x) : ∃ B : Finset (Fin p), i ∉ B ∧ B.card ≤ b ∧
      (x ∈ T i → ∀ y a, Detour.Route core x y a → a.Nodup → i ∉ a → a.length ≤ k-4 →
        y ∈ core i → block core W i y < block core W i x → ∃ j ∈ a, j ∈ B) := by
    by_cases yes : x ∈ T i
    · obtain ⟨B,off,size,hit⟩ := (mem_filter.mp yes).2
      exact ⟨B,off,size,fun _ => hit⟩
    exact ⟨∅,by simp,by simp,fun h => (yes h).elim⟩
  choose bad off size hit using existsBad
  obtain ⟨kept,sub,pay,apart⟩ := Detour.cut_incidence Prod.fst nd pb
    (fun a => bad a.1 a.2) (fun a => off a.1 a.2) (fun a => size a.1 a.2)
  let active (i : Fin p) := if kept i = [] then [] else core i
  have back (i) : (active i).Sublist (core i) := by unfold active; split <;> simp
  have live {i x} (on : x ∈ kept i) : active i = core i := by
    simp only [active, List.ne_nil_of_mem on, ↓reduceIte]
  refine ⟨active,fun i => (back i).trans (inside i),?_,fun i => (kept i).toFinset,?_,?_,?_⟩
  · intro i j x y ne xi xj yi yj
    exact one ne ((back i).subset xi) ((back j).subset xj) ((back i).subset yi) ((back j).subset yj)
  · intro i x hx
    have on := List.mem_toFinset.mp hx
    rw [live on]
    exact (mem_filter.mp ((mem i x).mp ((sub i).subset on))).1
  · have eq (i) := List.toFinset_card_of_nodup ((sub i).nodup (nd i))
    simp only [eq]
    rw [mul_assoc r]
    exact many.trans (Nat.mul_le_mul_left _ (total.symm.trans_le pay))
  intro i x hx cross
  have on := List.mem_toFinset.mp hx
  obtain ⟨y,a,walk,distinct,avoid,short,loc,earlier⟩ := cross
  unfold block at earlier
  rw [live on] at loc earlier
  obtain ⟨j,here,conflict⟩ := hit i x ((mem i x).mp ((sub i).subset on))
    y a (walk.lift simple back) distinct avoid short loc earlier
  obtain ⟨u,hu⟩ := walk.active here
  have ne : kept j ≠ [] := by
    intro e
    simp [active,e] at hu
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ ne
  exact apart i x on j z hz conflict

end OnlineReachabilityPreservers.RowBand
