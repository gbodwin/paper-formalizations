import OnlineReachabilityPreservers.RegularBridgeFreePaths
import OnlineReachabilityPreservers.LiteralFrozenFullLowMass

/-! Repeat a regular family using disjoint blocks of vertices and row labels. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Number vertices and rows of potentially different path families on
disjoint blocks of the same respective sizes. -/
def disjointRectangularPathLayers {count n p : ℕ}
    (layers : Fin count → Fin p → List (Fin n)) (i : Fin (count*p)) : List (Fin (count*n)) :=
  let label := (finProdFinEquiv.symm i : Fin count × Fin p)
  (layers label.1 label.2).map (fun v => finProdFinEquiv (label.1,v))

/-- Full exclusion and regularity survive the disjoint union of layers
with different path orders and supports. -/
theorem disjointRectangularPathLayers_regular {count n p degree width cutoff : ℕ}
    (layers : Fin count → Fin p → List (Fin n))
    (distinct : ∀ c, Function.Injective (layers c))
    (valid : ∀ c i, layers c i ≠ [] ∧ (layers c i).Nodup)
    (free : ∀ c, BridgeFree (Before (layers c)) cutoff)
    (length : ∀ c i, (layers c i).length = width)
    (degreeExact : ∀ c v, (occurrences (fun i => (layers c i).toFinset) v).card = degree) :
    let copied := disjointRectangularPathLayers layers
    Function.Injective copied ∧ (∀ i, copied i ≠ [] ∧ (copied i).Nodup) ∧
      BridgeFree (Before copied) cutoff ∧ (∀ i, (copied i).length = width) ∧
      ∀ v, (occurrences (fun i => (copied i).toFinset) v).card = degree := by
  let code (size : ℕ) : Fin count × Fin size ≃ Fin (count*size) := finProdFinEquiv
  let block (size : ℕ) (i : Fin (count*size)) := ((code size).symm i).1
  let index (size : ℕ) (i : Fin (count*size)) := ((code size).symm i).2
  let insert (size : ℕ) (q : Fin count) : Fin size ↪ Fin (count*size) :=
    ⟨fun x => code size (q,x),fun _ _ same => congrArg Prod.snd ((code size).injective same)⟩
  let copied := disjointRectangularPathLayers layers
  have row (i : Fin (count*p)) : copied i=(layers (block p i) (index p i)).map (insert n (block p i)) := rfl
  have blockInsert (size : ℕ) (q : Fin count) (x : Fin size) : block size (insert size q x)=q := by
    change ((code size).symm (code size (q,x))).1=q
    rw [Equiv.symm_apply_apply]
  have indexInsert (size : ℕ) (q : Fin count) (x : Fin size) : index size (insert size q x)=x := by
    change ((code size).symm (code size (q,x))).2=x
    rw [Equiv.symm_apply_apply]
  have recover {size : ℕ} {i j : Fin (count*size)} (hBlock : block size i=block size j)
      (hIndex : index size i=index size j) : i=j :=
    (code size).symm.injective (Prod.ext hBlock hIndex)
  have mem (i : Fin (count*p)) (x : Fin (count*n)) :
      x∈copied i ↔ block n x=block p i ∧ index n x∈layers (block p i) (index p i) := by
    rw [row,List.mem_map]
    constructor
    · rintro ⟨v,on,rfl⟩
      exact ⟨blockInsert _ _ _,by rwa [indexInsert]⟩
    · intro ⟨onBlock,onPath⟩
      exact ⟨index n x,onPath,recover ((blockInsert _ _ _).trans onBlock.symm) (indexInsert _ _ _)⟩
  have project (i : Fin (count*p)) : (copied i).map (index n)=layers (block p i) (index p i) := by
    rw [row,List.map_map,show index n ∘ insert n (block p i)=id from funext (indexInsert n (block p i)),List.map_id_fun]
    rfl
  have copiedValid (i : Fin (count*p)) : copied i≠[] ∧ (copied i).Nodup := by
    rw [row]
    exact ⟨by simpa using (valid (block p i) (index p i)).1,(valid (block p i) (index p i)).2.map (insert n (block p i)).injective⟩
  have copiedDistinct : Function.Injective copied := by
    intro i j same
    obtain ⟨x,on⟩ := List.exists_mem_of_ne_nil (copied i) (copiedValid i).1
    have left := ((mem i x).mp on).1
    have right := ((mem j x).mp (same ▸ on)).1
    have projected := congrArg (List.map (index n)) same
    rw [project,project] at projected
    have sameBlock := left.symm.trans right
    rw [sameBlock] at projected
    exact recover sameBlock (distinct _ projected)
  have step {i : Fin (count*p)} {x y : Fin (count*n)} (before : Before copied i x y) :
      Before (layers (block p i)) (index p i) (index n x) (index n y) := by
    have mapped := listBefore_map (index n)
      (show ((copied i).map (index n)).Nodup by rw [project]; exact (valid (block p i) (index p i)).2) before
    simpa only [SourceAudit.BeforeIn,project] using mapped
  have copiedFree : BridgeFree (Before copied) cutoff := by
    intro d short
    refine ⟨fun b => ?_⟩
    have vertexBlock (i : Fin (d+2)) : block n (b.vertex i)=block p b.river := by
      induction i using Fin.induction with
      | zero => exact ((mem _ _).mp b.riverStep.1).1
      | succ i previous =>
        have first := ((mem _ _).mp (b.arcStep i).1).1
        have last := ((mem _ _).mp (b.arcStep i).2.1).1
        exact last.trans (first.symm.trans previous)
    have arcBlock (i : Fin (d+1)) : block p (b.arc i)=block p b.river :=
      (((mem _ _).mp (b.arcStep i).1).1).symm.trans (vertexBlock i.castSucc)
    let old : Bridge (Before (layers (block p b.river))) d :=
      { vertex := index n ∘ b.vertex
        arc := index p ∘ b.arc
        river := index p b.river
        distinctVertices := fun i j eq => b.distinctVertices (recover ((vertexBlock i).trans (vertexBlock j).symm) eq)
        distinctArcs := fun i j eq => b.distinctArcs (recover ((arcBlock i).trans (arcBlock j).symm) eq)
        river_ne_arc := fun i eq => b.river_ne_arc i (recover (arcBlock i).symm eq)
        riverStep := step b.riverStep
        arcStep := fun i => by rw [← arcBlock i]; exact step (b.arcStep i) }
    exact (free (block p b.river) short).false old
  have copiedDegree (x : Fin (count*n)) : (occurrences (fun i => (copied i).toFinset) x).card=degree := by
    have exactSet : occurrences (fun i => (copied i).toFinset) x=
        (occurrences (fun i => (layers (block n x) i).toFinset) (index n x)).map (insert p (block n x)) := by
      ext i
      simp only [mem_occurrences,List.mem_toFinset,Finset.mem_map]
      rw [mem]
      constructor
      · rintro ⟨same,on⟩
        rw [← same] at on
        exact ⟨index p i,on,recover ((blockInsert _ _ _).trans same) (indexInsert _ _ _)⟩
      · rintro ⟨j,on,rfl⟩
        exact ⟨(blockInsert _ _ _).symm,by rwa [indexInsert,blockInsert]⟩
    rw [exactSet,card_map,degreeExact]
  have copiedLength (i : Fin (count*p)) : (copied i).length=width := by rw [row,List.length_map,length]
  exact ⟨copiedDistinct,copiedValid,copiedFree,copiedLength,copiedDegree⟩

/-- Label a new row by its block and original row index, and every
vertex on it by the same block and its original vertex index. -/
def disjointRectangularPathCopies {n p : ℕ} (paths : Fin p → List (Fin n)) (count : ℕ)
    (i : Fin (count*p)) : List (Fin (count*n)) :=
  disjointRectangularPathLayers (fun _ : Fin count => paths) i

/-- Disjoint rectangular copies preserve full exclusion and the
original common vertex degree and common row length. -/
theorem disjointRectangularPathCopies_regular {n p degree width cutoff : ℕ} (paths : Fin p → List (Fin n))
    (distinct : Function.Injective paths) (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup)
    (free : BridgeFree (Before paths) cutoff) (length : ∀ i, (paths i).length=width)
    (degreeExact : ∀ v, (occurrences (fun i => (paths i).toFinset) v).card=degree) (count : ℕ) :
    let copied := disjointRectangularPathCopies paths count
    Function.Injective copied ∧ (∀ i, copied i≠[] ∧ (copied i).Nodup) ∧
      BridgeFree (Before copied) cutoff ∧ (∀ i, (copied i).length=width) ∧
      ∀ v, (occurrences (fun i => (copied i).toFinset) v).card=degree :=
  disjointRectangularPathLayers_regular (fun _ : Fin count => paths) (fun _ => distinct)
    (fun _ => valid) (fun _ => free) (fun _ => length) (fun _ => degreeExact)

/-- Number the rows and vertices by a block and their labels in the
original family. Each copied row stays within its own vertex block. -/
def disjointListPathCopies {n : ℕ} (paths : Fin n → List (Fin n)) (count : ℕ)
    (i : Fin (count*n)) : List (Fin (count*n)) := disjointRectangularPathCopies paths count i

/-- Disjoint copies preserve full bridge exclusion, simple distinct
nonempty rows, and the common degree and length. -/
theorem disjointListPathCopies_regular {n width cutoff : ℕ} (paths : Fin n → List (Fin n))
    (distinct : Function.Injective paths) (valid : ∀ i, paths i≠[] ∧ (paths i).Nodup)
    (free : BridgeFree (Before paths) cutoff) (length : ∀ i, (paths i).length=width)
    (degree : ∀ v, (occurrences (fun i => (paths i).toFinset) v).card=width) (count : ℕ) :
    let copied := disjointListPathCopies paths count
    Function.Injective copied ∧ (∀ i, copied i≠[] ∧ (copied i).Nodup) ∧
      BridgeFree (Before copied) cutoff ∧ (∀ i, (copied i).length=width) ∧
      ∀ v, (occurrences (fun i => (copied i).toFinset) v).card=width :=
  disjointRectangularPathCopies_regular paths distinct valid free length degree count


/-- Repeat a compatible regular block within both budgets and the
original mass. If one block fits, rounding down the number of copies
keeps at least one eighth of the original mass. -/
theorem frozen_of_compatible_regular_path_block {n₀ p₀ n p M degree width cutoff : ℕ}
    (base : Fin p₀ → List (Fin n₀)) (distinct : Function.Injective base)
    (valid : ∀ i, base i≠[] ∧ (base i).Nodup) (free : BridgeFree (Before base) cutoff)
    (length : ∀ i, (base i).length=width)
    (degreeExact : ∀ v, (occurrences (fun i => (base i).toFinset) v).card=degree)
    (nv : 0<n₀) (np : 0<p₀) (widthPos : 0<width)
    (nFit : n₀≤n) (pFit : p₀≤p) (mFit : width*p₀≤M)
    (lowerV : M≤4*degree*n) (lowerI : M≤4*width*p)
    (upperV : degree*n≤4*M) (upperI : width*p≤4*M) :
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let blockMass := width*p₀
  have massPos : 0<blockMass := Nat.mul_pos widthPos np
  let count := min (n/n₀) (min (p/p₀) (M/blockMass))
  let clean := disjointRectangularPathCopies base count
  have byDegree : degree*n₀=blockMass := by
    have sum : (∑ v, (occurrences (fun i => (base i).toFinset) v).card)=∑ i, (base i).length := by
      rw [sum_occurrences]
      exact sum_congr rfl fun i _ => List.toFinset_card_of_nodup (valid i).2
    simpa [blockMass,degreeExact,length,Nat.mul_comm] using sum
  have keepsHalf {limit block : ℕ} (positive : 0<block) (fits : block≤limit) : limit≤2*(limit/block*block) := by
    have some : 0<limit/block := Nat.div_pos fits positive
    calc
      limit ≤ block*(limit/block+1) := (Nat.lt_mul_div_succ limit positive).le
      _ ≤ block*(2*(limit/block)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have byVertices : M≤8*((n/n₀)*blockMass) := calc
    M ≤ 4*degree*n := lowerV
    _ ≤ (4*degree)*(2*((n/n₀)*n₀)) := Nat.mul_le_mul_left _ (keepsHalf nv nFit)
    _ = 8*((n/n₀)*blockMass) := by rw [← byDegree]; ring
  have byRows : M≤8*((p/p₀)*blockMass) := calc
    M ≤ 4*width*p := lowerI
    _ ≤ (4*width)*(2*((p/p₀)*p₀)) := Nat.mul_le_mul_left _ (keepsHalf np pFit)
    _ = 8*((p/p₀)*blockMass) := by dsimp only [blockMass]; ring
  have byMass : M≤8*((M/blockMass)*blockMass) :=
    (keepsHalf massPos mFit).trans (Nat.mul_le_mul_right _ (by decide))
  have enough : M≤8*(count*blockMass) := by
    rcases le_total (n/n₀) (min (p/p₀) (M/blockMass)) with v | beyond
    · simpa only [count,min_eq_left v] using byVertices
    rcases le_total (p/p₀) (M/blockMass) with row | total
    · simpa only [count,min_eq_right beyond,min_eq_left row] using byRows
    · simpa only [count,min_eq_right beyond,min_eq_right total] using byMass
  have vertices : count*n₀≤n :=
    (Nat.mul_le_mul_right _ (min_le_left _ _)).trans (Nat.div_mul_le_self _ _)
  have rows : count*p₀≤p :=
    (Nat.mul_le_mul_right _ ((min_le_right _ _).trans (min_le_left _ _))).trans (Nat.div_mul_le_self _ _)
  have mass : count*blockMass≤M :=
    (Nat.mul_le_mul_right _ ((min_le_right _ _).trans (min_le_right _ _))).trans (Nat.div_mul_le_self _ _)
  obtain ⟨cleanDistinct,cleanValid,cleanFree,cleanLength,cleanDegree⟩ :=
    disjointRectangularPathCopies_regular base distinct valid free length degreeExact count
  have counted : (∑ i, (clean i).length)=count*blockMass := by
    simp [clean,cleanLength,blockMass,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  have cap {q h : ℕ} (positive : 0<q) (lower : M≤4*h*q) (upper : h*q≤4*M) :
      (M:ℝ)/(4*(q:ℝ))≤h ∧ (h:ℝ)≤4*(M:ℝ)/q := by
    have fitting : M≤h*(4*q) := lower.trans_eq (by ring)
    have real : (0:ℝ)<q := by exact_mod_cast positive
    exact ⟨(div_le_iff₀ (by positivity)).mpr (by exact_mod_cast fitting),
      (le_div_iff₀ real).mpr (by exact_mod_cast upper)⟩
  have vertexCap := cap (nv.trans_le nFit) lowerV upperV
  have rowCap := cap (np.trans_le pFit) lowerI upperI
  exact ⟨count*n₀,vertices,count*p₀,rows,clean,cleanDistinct,cleanValid,cleanFree,
    by rwa [counted],by rwa [counted],
    fun v => by rw [show (occurrences (fun i => (clean i).toFinset) v).card=degree from cleanDegree v]; exact vertexCap,
    fun i => by rw [show (clean i).length=width from cleanLength i]; exact rowCap⟩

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
  exact frozen_of_compatible_regular_path_block base distinct valid free length degree
    positive positive (by omega) nFit pFit largeMass
    (lower.trans (Nat.mul_le_mul_left _ (min_le_left _ _)))
    (lower.trans (Nat.mul_le_mul_left _ (min_le_right _ _)))
    ((Nat.mul_le_mul_left _ (le_max_left _ _)).trans upper)
    ((Nat.mul_le_mul_left _ (le_max_right _ _)).trans upper)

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
