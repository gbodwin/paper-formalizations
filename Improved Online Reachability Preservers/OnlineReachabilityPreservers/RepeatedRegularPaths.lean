import OnlineReachabilityPreservers.RegularBridgeFreePaths
import OnlineReachabilityPreservers.LiteralFrozenFullLowMass

/-! Repeat a regular family using disjoint blocks of vertices and row labels. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Number the rows and vertices by a block and their labels in the
original family. Each copied row stays within its own vertex block. -/
def disjointListPathCopies {n : ℕ} (paths : Fin n → List (Fin n)) (count : ℕ)
    (i : Fin (count*n)) : List (Fin (count*n)) :=
  let label := (finProdFinEquiv.symm i : Fin count × Fin n)
  (paths label.2).map (fun v => finProdFinEquiv (label.1,v))

/-- Disjoint copies preserve full bridge exclusion, simple distinct
nonempty rows, and the common degree and length. -/
theorem disjointListPathCopies_regular {n width cutoff : ℕ} (paths : Fin n → List (Fin n))
    (distinct : Function.Injective paths) (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup)
    (free : BridgeFree (Before paths) cutoff) (length : ∀ i, (paths i).length=width)
    (degree : ∀ v, (occurrences (fun i => (paths i).toFinset) v).card=width) (count : ℕ) :
    let copied := disjointListPathCopies paths count
    Function.Injective copied ∧ (∀ i, copied i≠[] ∧ (copied i).Nodup) ∧
      BridgeFree (Before copied) cutoff ∧ (∀ i, (copied i).length=width) ∧
      ∀ v, (occurrences (fun i => (copied i).toFinset) v).card=width := by
  let code : Fin count × Fin n ≃ Fin (count*n) := finProdFinEquiv
  let block (i : Fin (count*n)) := (code.symm i).1
  let index (i : Fin (count*n)) := (code.symm i).2
  let insert (q : Fin count) : Fin n ↪ Fin (count*n) :=
    ⟨fun x => code (q,x),fun _ _ same => congrArg Prod.snd (code.injective same)⟩
  let copied := disjointListPathCopies paths count
  have row (i : Fin (count*n)) : copied i=(paths (index i)).map (insert (block i)) := rfl
  have blockInsert (q : Fin count) (x : Fin n) : block (insert q x)=q := by
    change (code.symm (code (q,x))).1=q
    rw [Equiv.symm_apply_apply]
  have indexInsert (q : Fin count) (x : Fin n) : index (insert q x)=x := by
    change (code.symm (code (q,x))).2=x
    rw [Equiv.symm_apply_apply]
  have recover {i j : Fin (count*n)} (hBlock : block i=block j) (hIndex : index i=index j) : i=j :=
    code.symm.injective (Prod.ext hBlock hIndex)
  have mem (i x : Fin (count*n)) : x∈copied i ↔ block x=block i ∧ index x∈paths (index i) := by
    rw [row,List.mem_map]
    constructor
    · rintro ⟨v,on,rfl⟩
      exact ⟨blockInsert _ _,by rwa [indexInsert]⟩
    · intro ⟨onBlock,onPath⟩
      exact ⟨index x,onPath,recover ((blockInsert _ _).trans onBlock.symm) (indexInsert _ _)⟩
  have project (i : Fin (count*n)) : (copied i).map index=paths (index i) := by
    rw [row,List.map_map,show index ∘ insert (block i)=id from funext (indexInsert (block i)),List.map_id_fun]
    rfl
  have copiedValid (i : Fin (count*n)) : copied i≠[] ∧ (copied i).Nodup := by
    rw [row]
    exact ⟨by simpa using (valid (index i)).1,(valid (index i)).2.map (insert (block i)).injective⟩
  have copiedDistinct : Function.Injective copied := by
    intro i j same
    obtain ⟨x,on⟩ := List.exists_mem_of_ne_nil (copied i) (copiedValid i).1
    have left := ((mem i x).mp on).1
    have right := ((mem j x).mp (same ▸ on)).1
    have projected := congrArg (List.map index) same
    rw [project,project] at projected
    exact recover (left.symm.trans right) (distinct projected)
  have step {i x y : Fin (count*n)} (before : Before copied i x y) : Before paths (index i) (index x) (index y) := by
    have mapped := listBefore_map index (show ((copied i).map index).Nodup by rw [project]; exact (valid (index i)).2) before
    change Before (fun j => (copied j).map index) i (index x) (index y) at mapped
    rw [show (fun j => (copied j).map index)=paths ∘ index from funext project] at mapped
    exact mapped
  have copiedFree : BridgeFree (Before copied) cutoff := by
    intro d short
    refine ⟨fun b => ?_⟩
    have vertexBlock (i : Fin (d+2)) : block (b.vertex i)=block b.river := by
      induction i using Fin.induction with
      | zero => exact ((mem _ _).mp b.riverStep.1).1
      | succ i previous =>
        have first := ((mem _ _).mp (b.arcStep i).1).1
        have last := ((mem _ _).mp (b.arcStep i).2.1).1
        exact last.trans (first.symm.trans previous)
    have arcBlock (i : Fin (d+1)) : block (b.arc i)=block b.river :=
      (((mem _ _).mp (b.arcStep i).1).1).symm.trans (vertexBlock i.castSucc)
    let old : Bridge (Before paths) d :=
      { vertex := index ∘ b.vertex
        arc := index ∘ b.arc
        river := index b.river
        distinctVertices := fun i j eq => b.distinctVertices (recover ((vertexBlock i).trans (vertexBlock j).symm) eq)
        distinctArcs := fun i j eq => b.distinctArcs (recover ((arcBlock i).trans (arcBlock j).symm) eq)
        river_ne_arc := fun i eq => b.river_ne_arc i (recover (arcBlock i).symm eq)
        riverStep := step b.riverStep
        arcStep := fun i => step (b.arcStep i) }
    exact (free short).false old
  have copiedDegree (x : Fin (count*n)) : (occurrences (fun i => (copied i).toFinset) x).card=width := by
    have exactSet : occurrences (fun i => (copied i).toFinset) x=
        (occurrences (fun i => (paths i).toFinset) (index x)).map (insert (block x)) := by
      ext i
      simp only [mem_occurrences,List.mem_toFinset,Finset.mem_map]
      rw [mem]
      constructor
      · rintro ⟨same,on⟩
        exact ⟨index i,on,recover ((blockInsert _ _).trans same) (indexInsert _ _)⟩
      · rintro ⟨j,on,rfl⟩
        exact ⟨(blockInsert _ _).symm,by rwa [indexInsert]⟩
    rw [exactSet,card_map,degree]
  have copiedLength (i : Fin (count*n)) : (copied i).length=width := by rw [row,List.length_map,length]
  exact ⟨copiedDistinct,copiedValid,copiedFree,copiedLength,copiedDegree⟩

/-- A sufficiently large pair of original budgets can host a uniform
bridge-free family of any compatible width. Integer copies of the
regular block retain at least one eighth of the given mass. -/
theorem exists_frozen_regular_paths_at_compatible_width (width cutoff : ℕ) (large : 2≤width) :
    ∃ size : ℕ, 0<size ∧ ∀ {n p M : ℕ}, size≤n → size≤p → width*size≤M →
      M≤4*width*min n p → width*max n p≤4*M →
      ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
        Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
        M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  obtain ⟨size,positive,base,distinct,valid,free,length,degree⟩ := exists_regular_fullFree_path_family width cutoff large
  refine ⟨size,positive,?_⟩
  intro n p M nFit pFit largeMass lower upper
  let limit := min (min n p) (M/width)
  let count := limit/size
  let used := count*size
  let clean := disjointListPathCopies base count
  have widthPos : 0<width := by omega
  have fits : size≤limit := le_min (le_min nFit pFit)
    ((Nat.le_div_iff_mul_le widthPos).mpr (by simpa only [Nat.mul_comm size] using largeMass))
  have countPos : 0<count := Nat.div_pos fits positive
  have usedFit : used≤limit := Nat.div_mul_le_self _ _
  have limitBound : limit≤2*used := calc
    _ ≤ (count+1)*size := (Nat.lt_mul_div_succ limit positive).le.trans_eq (by ring)
    _ ≤ (2*count)*size := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by dsimp only [used]; ring
  have quotientPos : 0<M/width := positive.trans_le (fits.trans (min_le_right _ _))
  have qSide : M≤4*width*(M/width) := calc
    _ ≤ width*(M/width+1) := (Nat.lt_mul_div_succ M widthPos).le
    _ ≤ width*(4*(M/width)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have paid : M≤4*width*limit := by
    rcases le_total (min n p) (M/width) with first | second
    · simpa only [limit,min_eq_left first] using lower
    · simpa only [limit,min_eq_right second] using qSide
  obtain ⟨cleanDistinct,cleanValid,cleanFree,cleanLen,cleanDegree⟩ :=
    disjointListPathCopies_regular base distinct valid free length degree count
  have cleanMass : (∑ i, (clean i).length)=width*used := by
    simp [clean,cleanLen,used,Nat.mul_comm]
  have mass : M≤8*(∑ i, (clean i).length) := by
    rw [cleanMass]
    exact (paid.trans (Nat.mul_le_mul_left (4*width) limitBound)).trans_eq (by ring)
  have massUpper : (∑ i, (clean i).length)≤M := by
    rw [cleanMass]
    exact (Nat.mul_le_mul_left width (usedFit.trans (min_le_right _ _))).trans
      (by simpa only [Nat.mul_comm width] using Nat.div_mul_le_self M width)
  have cap (q : ℕ) (pos : 0<q) (small : min n p≤q) (big : q≤max n p) :
      (M:ℝ)/(4*(q:ℝ))≤width ∧ (width:ℝ)≤4*(M:ℝ)/q := by
    have natLower : M≤width*(4*q) :=
      (lower.trans (Nat.mul_le_mul_left (4*width) small)).trans_eq (by ring)
    have natUpper : width*q≤4*M := (Nat.mul_le_mul_left width big).trans upper
    have qPos : (0:ℝ)<q := by exact_mod_cast pos
    exact ⟨(div_le_iff₀ (by positivity)).mpr (by exact_mod_cast natLower),
      (le_div_iff₀ qPos).mpr (by exact_mod_cast natUpper)⟩
  have degreeCap := cap n (positive.trans_le nFit) (min_le_left _ _) (le_max_left _ _)
  have lengthCap := cap p (positive.trans_le pFit) (min_le_right _ _) (le_max_right _ _)
  exact ⟨used,usedFit.trans ((min_le_left _ _).trans (min_le_left _ _)),
    used,usedFit.trans ((min_le_left _ _).trans (min_le_right _ _)),
    clean,cleanDistinct,cleanValid,cleanFree,mass,massUpper,
    fun v => by rw [show (occurrences (fun i => (clean i).toFinset) v).card=width from cleanDegree v]; exact degreeCap,
    fun i => by rw [show (clean i).length=width from cleanLen i]; exact lengthCap⟩

/-- At any fixed finite full cutoff, sufficiently large original
budgets allow both original averages to range up to 128. A simple
distinct witness meets the original caps and retains at least `M/8`. -/
theorem exists_large_budget_frozen_full_of_both_means_at_most_128 (cutoff : ℕ) :
    ∃ bound : ℕ, 0<bound ∧ ∀ {n p : ℕ} (paths : Fin p → List (Fin n)),
      Function.Injective paths → (∀ i, paths i≠[] ∧ (paths i).Nodup) → HalfBridgeFree (Before paths) 2 →
      bound≤n → bound≤p → n≤(∑ i, (paths i).length) → (∑ i, (paths i).length)≤128*min n p →
      let M := ∑ i, (paths i).length
      ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
        Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
        M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  obtain ⟨size,positive,regular⟩ := exists_frozen_regular_paths_at_compatible_width 32 cutoff (by decide)
  refine ⟨4*size,by omega,?_⟩
  intro n p paths distinct valid halfTwo nFit pFit dense means
  let M := ∑ i, (paths i).length
  have hn : 0<n := by omega
  have hp : 0<p := by omega
  by_cases low : M≤8*max n p
  · obtain ⟨v,vFit,q,qFit,clean,oneToOne,cleanValid,all,mass,upper,caps⟩ :=
      regularization_literal_half_full_all_of_low_mass paths distinct valid halfTwo (by decide) hn hp dense low
    exact ⟨v,vFit,q,qFit,clean,oneToOne,cleanValid,all cutoff,mass,upper,caps⟩
  have maxFit : 4*size≤max n p := nFit.trans (le_max_left _ _)
  exact regular (by omega : size≤n) (by omega : size≤p) (by omega : 32*size≤M)
    means (by omega : 32*max n p≤4*M)

end OnlineReachabilityPreservers
