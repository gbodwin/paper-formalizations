import OnlineReachabilityPreservers.FrozenCappedSubrowMargin
import OnlineReachabilityPreservers.RegularBridgeFreePaths

/-! Exact sequential clipping counts at the half-mass boundary and on dense inputs. -/

namespace OnlineReachabilityPreservers

open Finset

local notation "Before" => SourceAudit.BeforeIn

/-- Add one distinct singleton row at each newly supplied vertex. -/
def disjointSingletonPadding {n : ℕ} (rows : Fin n → List (Fin n)) (m : ℕ) :
    Fin (n + m) → List (Fin (n + m)) :=
  Fin.addCases (fun i => (rows i).map (Fin.castAdd m)) (fun i => [Fin.natAdd n i])

private theorem disjointSingletonPadding_left {n m : ℕ} (rows : Fin n → List (Fin n)) (i : Fin n) :
    disjointSingletonPadding rows m (Fin.castAdd m i) = (rows i).map (Fin.castAdd m) := by
  simp [disjointSingletonPadding]

private theorem disjointSingletonPadding_right {n m : ℕ} (rows : Fin n → List (Fin n)) (i : Fin m) :
    disjointSingletonPadding rows m (Fin.natAdd n i) = [Fin.natAdd n i] := by
  simp [disjointSingletonPadding]

private theorem disjointSingletonPadding_position {n m : ℕ} (i : Fin (n + m)) :
    (∃ a : Fin n, Fin.castAdd m a = i) ∨ (∃ b : Fin m, Fin.natAdd n b = i) :=
  Fin.addCases (fun a => Or.inl ⟨a,rfl⟩) (fun b => Or.inr ⟨b,rfl⟩) i

private theorem disjointSingletonPadding_apart {n m : ℕ} (a : Fin n) (b : Fin m) :
    Fin.castAdd m a ≠ Fin.natAdd n b := by
  intro same
  have values := congrArg Fin.val same
  have bound := a.isLt
  change a.val = n + b.val at values
  omega

private theorem disjointSingletonPadding_width {n m t : ℕ}
    (rows : Fin n → List (Fin n)) (length : ∀ i, (rows i).length = t) :
    (∑ i, (disjointSingletonPadding rows m i).length) = n * t + m := by
  rw [Fin.sum_univ_add]
  simp only [disjointSingletonPadding_left,disjointSingletonPadding_right,List.length_map,List.length_singleton,length,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one]

private theorem disjointSingletonPadding_degrees {n m t : ℕ} (rows : Fin n → List (Fin n))
    (positive : 0 < t) :
    (∀ v : Fin n, (occurrences (fun i => ((disjointSingletonPadding rows m i).take t).toFinset)
      (Fin.castAdd m v)).card = (occurrences (fun i => ((rows i).take t).toFinset) v).card) ∧
    ∀ v : Fin m, (occurrences (fun i => ((disjointSingletonPadding rows m i).take t).toFinset)
      (Fin.natAdd n v)).card = 1 := by
  classical
  constructor
  · intro v
    have extent :
        occurrences (fun i => ((disjointSingletonPadding rows m i).take t).toFinset) (Fin.castAdd m v) =
          (occurrences (fun i => ((rows i).take t).toFinset) v).image (Fin.castAdd m) := by
      ext i
      rcases disjointSingletonPadding_position i with ⟨a,rfl⟩ | ⟨b,rfl⟩
      · simp only [mem_occurrences,List.mem_toFinset,disjointSingletonPadding_left,← List.map_take,List.mem_map,
          Fin.castAdd_inj,mem_image,exists_eq_right]
      · simp only [mem_occurrences,List.mem_toFinset,disjointSingletonPadding_right,mem_image]
        constructor
        · intro hit
          exact (disjointSingletonPadding_apart v b (List.mem_singleton.mp (List.mem_of_mem_take hit))).elim
        · rintro ⟨a,_,equal⟩
          exact (disjointSingletonPadding_apart a b equal).elim
    rw [extent,card_image_of_injective _ (Fin.castAdd_injective n m)]
  · intro v
    have extent :
        occurrences (fun i => ((disjointSingletonPadding rows m i).take t).toFinset) (Fin.natAdd n v) =
          {Fin.natAdd n v} := by
      ext i
      rw [mem_occurrences,List.mem_toFinset,mem_singleton]
      rcases disjointSingletonPadding_position i with ⟨a,rfl⟩ | ⟨b,rfl⟩
      · rw [disjointSingletonPadding_left,← List.map_take]
        constructor
        · intro on
          obtain ⟨x,_,equal⟩ := List.mem_map.mp on
          exact (disjointSingletonPadding_apart x v equal).elim
        · exact fun equal => (disjointSingletonPadding_apart a v equal).elim
      · rw [disjointSingletonPadding_right]
        cases t with
        | zero => omega
        | succ t => simp [eq_comm]
    rw [extent,card_singleton]

end OnlineReachabilityPreservers

namespace OnlineReachabilityPreservers

open Finset

local notation "Before" => SourceAudit.BeforeIn

private theorem disjointSingletonPadding_fullFree {n m k : ℕ} (paths : Fin n → List (Fin n))
    (hn : 0 < n) (simple : ∀ i, (paths i).Nodup) (free : BridgeFree (Before paths) k) :
    BridgeFree (Before (disjointSingletonPadding paths m)) k := by
  intro d cutoff
  constructor
  intro b
  let project (x : Fin (n + m)) : Fin n := Fin.addCases id (fun _ => ⟨0,hn⟩) x
  have projectLeft (i : Fin n) : project (Fin.castAdd m i) = i := by simp [project]
  have projectRow (i : Fin n) : ((disjointSingletonPadding paths m (Fin.castAdd m i)).map project) = paths i := by
    rw [disjointSingletonPadding_left,List.map_map]
    have cancel : project ∘ Fin.castAdd m = id := funext projectLeft
    rw [cancel,List.map_id]
  have stepLeft {i x y : Fin (n + m)} (step : Before (disjointSingletonPadding paths m) i x y) :
      (∃ a : Fin n, Fin.castAdd m a = i) ∧ (∃ u : Fin n, Fin.castAdd m u = x) ∧
        (∃ v : Fin n, Fin.castAdd m v = y) ∧ Before paths (project i) (project x) (project y) := by
    rcases disjointSingletonPadding_position i with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · have here {v : Fin (n+m)} (on : v ∈ disjointSingletonPadding paths m (Fin.castAdd m a)) :
          ∃ u : Fin n, Fin.castAdd m u = v := by
        rw [disjointSingletonPadding_left] at on
        obtain ⟨u,_,eq⟩ := List.mem_map.mp on
        exact ⟨u,eq⟩
      have original := listBefore_map project ((projectRow a).symm ▸ simple a) step
      refine ⟨⟨a,rfl⟩,here step.1,here step.2.1,?_⟩
      unfold SourceAudit.BeforeIn at original
      simp only [projectRow] at original
      simpa only [projectLeft,SourceAudit.BeforeIn] using original
    · have one : x = Fin.natAdd n a := List.mem_singleton.mp ((disjointSingletonPadding_right paths a) ▸ step.1)
      have two : y = Fin.natAdd n a := List.mem_singleton.mp ((disjointSingletonPadding_right paths a) ▸ step.2.1)
      exact (listBefore_ne step (one.trans two.symm)).elim
  have injectOn {i j : Fin (n + m)} (onI : ∃ a : Fin n, Fin.castAdd m a = i)
      (onJ : ∃ b : Fin n, Fin.castAdd m b = j) (same : project i = project j) : i = j := by
    obtain ⟨a,rfl⟩ := onI
    obtain ⟨b,rfl⟩ := onJ
    simpa only [projectLeft,Fin.castAdd_inj] using same
  have vertexLeft (i : Fin (d+2)) : ∃ v : Fin n, Fin.castAdd m v = b.vertex i :=
    Fin.cases (stepLeft b.riverStep).2.1 (fun j => (stepLeft (b.arcStep j)).2.2.1) i
  have arcLeft (i : Fin (d+1)) : ∃ j : Fin n, Fin.castAdd m j = b.arc i :=
    (stepLeft (b.arcStep i)).1
  exact (free cutoff).false
    ⟨project ∘ b.vertex,project ∘ b.arc,project b.river,
      fun i j same => b.distinctVertices (injectOn (vertexLeft i) (vertexLeft j) same),
      fun i j same => b.distinctArcs (injectOn (arcLeft i) (arcLeft j) same),
      fun i same => b.river_ne_arc i (injectOn (stepLeft b.riverStep).1 (arcLeft i) same),
      (stepLeft b.riverStep).2.2.2,fun i => (stepLeft (b.arcStep i)).2.2.2⟩

end OnlineReachabilityPreservers

namespace OnlineReachabilityPreservers.SourceAudit

open Finset

/-- In a dense literal family, computing the degree loss after truncation
can save a linear fraction of the mass in the certificate. -/
theorem exists_dense_literal_sequential_clipping_separation (k : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∃ paths : Fin (n + 7 * n) → List (Fin (n + 7 * n)),
      Function.Injective paths ∧ (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ BridgeFree (BeforeIn paths) k ∧
      let M := ∑ i, (paths i).length
      let D := 4 * M / (n + 7 * n)
      let L := 4 * M / (n + 7 * n)
      M = 135 * n ∧ 8*(n + 7 * n) < M ∧ D = 67 ∧ L = 67 ∧
      listLengthExcess paths L = 61 * n ∧
      listDegreeExcess (fun i => (paths i).take L) D = 0 ∧
      listDegreeExcess paths D = 61 * n ∧
      2 * (listLengthExcess paths L + listDegreeExcess (fun i => (paths i).take L) D) ≤ M ∧
      M < 2 * (listLengthExcess paths L + listDegreeExcess paths D) := by
  obtain ⟨n,hn,_,core,unique,valid,free,width,degree,_,prefixDegree⟩ :=
    exists_regular_fullFree_path_family_with_regular_prefixes 128 k (by decide)
  let paths := disjointSingletonPadding core (7 * n)
  let M := ∑ i, (paths i).length
  have exactMass : M = 135 * n := by
    change (∑ i, (disjointSingletonPadding core (7 * n) i).length) = _
    rw [disjointSingletonPadding_width core width]
    omega
  have exactWidth : 4*M/(n + 7 * n) = 67 := by
    apply (Nat.div_eq_iff (show 0 < n + 7 * n by omega)).mpr
    omega
  have long (i : Fin n) : (paths (Fin.castAdd (7 * n) i)).length = 128 := by
    simp only [paths,disjointSingletonPadding_left,List.length_map,width]
  have short (i : Fin (7 * n)) : (paths (Fin.natAdd n i)).length = 1 := by
    simp only [paths,disjointSingletonPadding_right,List.length_singleton]
  have distinct : Function.Injective paths := by
    intro i j eq
    rcases disjointSingletonPadding_position i with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
    rcases disjointSingletonPadding_position j with ⟨b,rfl⟩ | ⟨b,rfl⟩
    · simp only [paths,disjointSingletonPadding_left] at eq
      exact congrArg (Fin.castAdd (7 * n))
        (unique ((List.map_injective_iff.mpr (Fin.castAdd_injective n (7 * n))) eq))
    · have lengths := congrArg List.length eq
      have impossible := (long a).symm.trans (lengths.trans (short b))
      omega
    · have lengths := congrArg List.length eq
      have impossible := (short a).symm.trans (lengths.trans (long b))
      omega
    · simpa only [paths,disjointSingletonPadding_right,List.cons.injEq,and_true] using eq
  have wellFormed (i : Fin (n + 7 * n)) : paths i ≠ [] ∧ (paths i).Nodup := by
    rcases disjointSingletonPadding_position i with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · refine ⟨List.length_pos_iff.mp (by rw [long]; decide),?_⟩
      simpa only [paths,disjointSingletonPadding_left] using
        (valid a).2.map (Fin.castAdd_injective n (7 * n))
    · simp [paths,disjointSingletonPadding_right]
  have lossLength : listLengthExcess paths 67 = 61 * n := by
    rw [listLengthExcess,Fin.sum_univ_add]
    simp only [long,short,show 128-67=61 by decide,show 1-67=0 by decide,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_id,mul_zero,add_zero]
    omega
  have prefixFits : listDegreeExcess (fun i => (paths i).take 67) 67 = 0 := by
    obtain ⟨old,new⟩ := disjointSingletonPadding_degrees (m := 7 * n) (t := 67) core (by decide)
    unfold listDegreeExcess
    rw [Fin.sum_univ_add]
    simp only [paths,old,new,prefixDegree 67 (by decide),show 1-67=0 by decide,sum_const_zero,add_zero]
  have allTake (i : Fin (n + 7 * n)) : (paths i).take 128 = paths i := by
    apply List.take_of_length_le
    rcases disjointSingletonPadding_position i with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · rw [long]
    · rw [short]; decide
  have degreeLoss : listDegreeExcess paths 67 = 61 * n := by
    obtain ⟨old,new⟩ := disjointSingletonPadding_degrees (m := 7 * n) (t := 128) core (by decide)
    change ∀ v : Fin n, (occurrences (fun i => ((paths i).take 128).toFinset) (Fin.castAdd (7 * n) v)).card = _ at old
    change ∀ v : Fin (7 * n), (occurrences (fun i => ((paths i).take 128).toFinset) (Fin.natAdd n v)).card = _ at new
    simp only [allTake,prefixDegree 128 (by decide)] at old new
    unfold listDegreeExcess
    rw [Fin.sum_univ_add]
    simp only [old,new,show 128-67=61 by decide,show 1-67=0 by decide,sum_const_zero,add_zero,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
    omega
  refine ⟨n,hn,paths,distinct,wellFormed,disjointSingletonPadding_fullFree core hn (fun i => (valid i).2) free,
    exactMass,?_,exactWidth,exactWidth,?_,?_,?_,?_,?_⟩
  · change 8*(n + 7 * n) < M
    omega
  · change listLengthExcess paths (4*M/(n + 7 * n)) = _
    rw [exactWidth]
    exact lossLength
  · change listDegreeExcess (fun i => (paths i).take (4*M/(n + 7 * n))) (4*M/(n + 7 * n)) = _
    rw [exactWidth]
    exact prefixFits
  · change listDegreeExcess paths (4*M/(n + 7 * n)) = _
    rw [exactWidth]
    exact degreeLoss
  · change 2 * (listLengthExcess paths (4 * M / (n + 7 * n)) +
      listDegreeExcess (fun i => (paths i).take (4 * M / (n + 7 * n))) (4 * M / (n + 7 * n))) ≤ M
    rw [exactWidth,lossLength,prefixFits]
    omega
  · change M < 2 * (listLengthExcess paths (4 * M / (n + 7 * n)) +
      listDegreeExcess paths (4 * M / (n + 7 * n)))
    rw [exactWidth,lossLength,degreeLoss]
    omega

end OnlineReachabilityPreservers.SourceAudit

namespace OnlineReachabilityPreservers.SourceAudit

open Finset

/-- The one long row and the fourteen two-vertex rows meet only at zero. -/
def literalClippingEqualityRows (i : Fin 15) : List (Fin 60) :=
  if i = 0 then ((List.finRange 45).map fun j => ⟨j.val + 1,by have := j.isLt; omega⟩) ++ [0]
  else [0, ⟨45 + i.val, by have := i.isLt; omega⟩]

set_option maxRecDepth 15000 in
theorem literalClippingEqualityRows_valid :
    Function.Injective literalClippingEqualityRows ∧
    ∀ i, (literalClippingEqualityRows i).Nodup ∧ literalClippingEqualityRows i ≠ [] := by
  decide +kernel

set_option maxRecDepth 15000 in
private theorem literalClippingEqualityRows_shared (i j : Fin 15) (x : Fin 60) :
    i ≠ j → x ∈ literalClippingEqualityRows i → x ∈ literalClippingEqualityRows j → x = 0 := by
  revert i j x
  decide +kernel

theorem literalClippingEqualityRows_fullFree (k : ℕ) :
    BridgeFree (BeforeIn literalClippingEqualityRows) k := by
  intro d _
  constructor
  intro b
  let last := Fin.last d
  have atStart : b.vertex 0 = 0 :=
    literalClippingEqualityRows_shared _ _ _ (b.river_ne_arc 0) b.riverStep.1 (b.arcStep 0).1
  have atEnd : b.vertex (Fin.last (d+1)) = 0 :=
    literalClippingEqualityRows_shared _ _ _ (b.river_ne_arc last) b.riverStep.2.1 (b.arcStep last).2.1
  have same := congrArg Fin.val (b.distinctVertices (atStart.trans atEnd.symm))
  change 0 = d+1 at same
  omega

set_option maxRecDepth 15000 in
theorem literalClippingEqualityRows_exact_loss :
    let M := ∑ i, (literalClippingEqualityRows i).length
    let L := 4 * M / 15
    let D := 4 * M / 60
    M = 74 ∧ D = 4 ∧ L = 19 ∧
    listLengthExcess literalClippingEqualityRows L = 27 ∧
    listDegreeExcess (fun i => (literalClippingEqualityRows i).take L) D = 10 ∧
    listDegreeExcess literalClippingEqualityRows D = 11 ∧
    2 * (listLengthExcess literalClippingEqualityRows L +
      listDegreeExcess (fun i => (literalClippingEqualityRows i).take L) D) = M ∧
    M < 2 * (listLengthExcess literalClippingEqualityRows L + listDegreeExcess literalClippingEqualityRows D) := by
  decide +kernel

end OnlineReachabilityPreservers.SourceAudit
