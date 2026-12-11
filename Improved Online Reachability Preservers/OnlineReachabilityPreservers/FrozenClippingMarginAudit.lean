import OnlineReachabilityPreservers.FrozenCappedSubrowMargin
import OnlineReachabilityPreservers.FrozenLocalizedClipping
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

private theorem disjointSingletonPadding_valid {n m w : ℕ}
    (core : Fin n → List (Fin n)) (distinct : Function.Injective core)
    (simple : ∀ i, (core i).Nodup) (width : ∀ i, (core i).length = w) (large : 2 ≤ w) :
    Function.Injective (disjointSingletonPadding core m) ∧
      ∀ i, disjointSingletonPadding core m i ≠ [] ∧ (disjointSingletonPadding core m i).Nodup := by
  let paths := disjointSingletonPadding core m
  have long (i : Fin n) : (paths (Fin.castAdd m i)).length = w := by
    simp only [paths,disjointSingletonPadding_left,List.length_map,width]
  have short (i : Fin m) : (paths (Fin.natAdd n i)).length = 1 := by
    simp only [paths,disjointSingletonPadding_right,List.length_singleton]
  refine ⟨?_,?_⟩
  · intro i j eq
    rcases disjointSingletonPadding_position i with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
    rcases disjointSingletonPadding_position j with ⟨b,rfl⟩ | ⟨b,rfl⟩
    · simp only [disjointSingletonPadding_left] at eq
      exact congrArg (Fin.castAdd m) (distinct ((List.map_injective_iff.mpr (Fin.castAdd_injective n m)) eq))
    · have impossible := (long a).symm.trans ((congrArg List.length eq).trans (short b))
      omega
    · have impossible := (short a).symm.trans ((congrArg List.length eq).trans (long b))
      omega
    · simpa only [paths,disjointSingletonPadding_right,List.cons.injEq,and_true] using eq
  · intro i
    rcases disjointSingletonPadding_position i with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · refine ⟨List.length_pos_iff.mp (by rw [long]; omega),?_⟩
      simpa only [paths,disjointSingletonPadding_left] using (simple a).map (Fin.castAdd_injective n m)
    · simp [disjointSingletonPadding_right]

private theorem disjointSingletonPadding_clipping_profile {n m w t : ℕ} (core : Fin n → List (Fin n))
    (width : ∀ i, (core i).length = w)
    (prefixDegree : ∀ s ≤ w, ∀ v, (occurrences (fun i => ((core i).take s).toFinset) v).card = s)
    (positive : 0 < t) (fits : t ≤ w) :
    let paths := disjointSingletonPadding core m
    listLengthExcess paths t = n * (w - t) ∧
      listDegreeExcess paths t = n * (w - t) ∧
      listDegreeExcess (fun i => (paths i).take t) t = 0 := by
  let paths := disjointSingletonPadding core m
  have long (i : Fin n) : (paths (Fin.castAdd m i)).length = w := by
    simp only [paths,disjointSingletonPadding_left,List.length_map,width]
  have short (i : Fin m) : (paths (Fin.natAdd n i)).length = 1 := by
    simp only [paths,disjointSingletonPadding_right,List.length_singleton]
  have one : 1 - t = 0 := by omega
  have allTake (i : Fin (n + m)) : (paths i).take w = paths i := by
    apply List.take_of_length_le
    rcases disjointSingletonPadding_position i with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · rw [long]
    · rw [short]; omega
  change listLengthExcess paths t = n * (w - t) ∧
    listDegreeExcess paths t = n * (w - t) ∧
    listDegreeExcess (fun i => (paths i).take t) t = 0
  refine ⟨?_,?_,?_⟩
  · rw [listLengthExcess,Fin.sum_univ_add]
    simp only [long,short,one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_zero,add_zero]
  · obtain ⟨old,new⟩ := disjointSingletonPadding_degrees (m := m) (t := w) core (positive.trans_le fits)
    change ∀ v : Fin n, (occurrences (fun i => ((paths i).take w).toFinset) (Fin.castAdd m v)).card = _ at old
    change ∀ v : Fin m, (occurrences (fun i => ((paths i).take w).toFinset) (Fin.natAdd n v)).card = _ at new
    simp only [allTake,prefixDegree w le_rfl] at old new
    rw [listDegreeExcess,Fin.sum_univ_add]
    simp only [old,new,one,sum_const_zero,add_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  · obtain ⟨old,new⟩ := disjointSingletonPadding_degrees (m := m) (t := t) core positive
    rw [listDegreeExcess,Fin.sum_univ_add]
    simp only [paths,old,new,prefixDegree t fits,Nat.sub_self,one,sum_const_zero,add_zero]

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
  obtain ⟨distinct,wellFormed⟩ :=
    disjointSingletonPadding_valid (m := 7 * n) core unique (fun i => (valid i).2) width (by decide)
  obtain ⟨lossLength,degreeLoss,prefixFits⟩ :=
    disjointSingletonPadding_clipping_profile (m := 7 * n) (t := 67) core width prefixDegree
      (by decide) (by decide)
  rw [show 128 - 67 = 61 by decide,Nat.mul_comm n 61] at lossLength degreeLoss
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

/-- On dense inputs both global clipping orders can fail the half-mass
test, while the regular core alone has positive margin at the original
widths. The localized theorem then gives a literal witness. -/
theorem exists_dense_literal_localized_clipping_separation (k : ℕ) (two : 2 ≤ k) :
    ∃ n : ℕ, 0 < n ∧ ∃ paths : Fin (n + 15 * n) → List (Fin (n + 15 * n)),
      Function.Injective paths ∧ (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ BridgeFree (BeforeIn paths) k ∧
      let q := n + 15 * n
      let M := ∑ i, (paths i).length
      let D := 4 * M / q
      let L := 4 * M / q
      M = 143 * n ∧ 8 * q < M ∧ D = 35 ∧ L = 35 ∧
      M < 2 * min (listLengthExcess paths L + listDegreeExcess (fun i => (paths i).take L) D)
        (listDegreeExcess paths D + listLengthExcess (clipListDegrees paths D) L) ∧
      ∃ v ≤ q, ∃ r ≤ q, ∃ clean : Fin r → List (Fin v),
        Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
        BridgeFree (BeforeIn clean) k ∧ M ≤ 8 * (∑ i, (clean i).length) ∧
        (∑ i, (clean i).length) ≤ M ∧ frozenListCaps q q M clean := by
  obtain ⟨n,hn,_,core,unique,valid,free,width,_,_,prefixDegree⟩ :=
    exists_regular_fullFree_path_family_with_regular_prefixes 128 k (by decide)
  let q := n + 15 * n
  let paths := disjointSingletonPadding core (15 * n)
  let M := ∑ i, (paths i).length
  have exactMass : M = 143 * n := by
    change (∑ i, (disjointSingletonPadding core (15 * n) i).length) = _
    rw [disjointSingletonPadding_width core width]
    omega
  have qPos : 0 < q := by dsimp [q]; omega
  have exactWidth : 4 * M / q = 35 := by
    apply (Nat.div_eq_iff qPos).mpr
    dsimp [q]
    omega
  obtain ⟨distinct,wellFormed⟩ :=
    disjointSingletonPadding_valid (m := 15 * n) core unique (fun i => (valid i).2) width (by decide)
  obtain ⟨lengthLoss,degreeLoss,_⟩ :=
    disjointSingletonPadding_clipping_profile (m := 15 * n) (t := 35) core width prefixDegree
      (by decide) (by decide)
  have dense : 8 * q < M := by dsimp [q]; omega
  refine ⟨n,hn,paths,distinct,wellFormed,disjointSingletonPadding_fullFree core hn (fun i => (valid i).2) free,
    exactMass,dense,exactWidth,exactWidth,?_,?_⟩
  · change M < 2 * min (listLengthExcess paths (4 * M / q) +
          listDegreeExcess (fun i => (paths i).take (4 * M / q)) (4 * M / q))
        (listDegreeExcess paths (4 * M / q) +
          listLengthExcess (clipListDegrees paths (4 * M / q)) (4 * M / q))
    rw [exactWidth]
    change listLengthExcess paths 35 = n * (128 - 35) at lengthLoss
    change listDegreeExcess paths 35 = n * (128 - 35) at degreeLoss
    have combined : 93 * n ≤ min (listLengthExcess paths 35 +
        listDegreeExcess (fun i => (paths i).take 35) 35)
      (listDegreeExcess paths 35 + listLengthExcess (clipListDegrees paths 35) 35) := by
      apply le_min <;> omega
    omega
  have coreMass : (∑ i, (core i).length) = 128 * n := by simp [width,Nat.mul_comm]
  have domain : n ≤ q := by dsimp [q]; omega
  have budget : q ≤ M := by omega
  have lowerCharge : (M - 1) / (4 * q) = 2 := by
    apply (Nat.div_eq_iff (by positivity : 0 < 4 * q)).mpr
    dsimp [q]
    omega
  have lossCore : listLengthExcess core 35 = 93 * n := by
    simp [listLengthExcess,width,show 128 - 35 = 93 by decide,Nat.mul_comm]
  have clippedDegree : listDegreeExcess (fun i => (core i).take 35) 35 = 0 := by
    simp [listDegreeExcess,prefixDegree 35 (by decide)]
  obtain ⟨v,vfit,r,rfit,clean,simple,safe,enough,atMost,caps⟩ :=
    regularization_list_frozen_of_localized_sequential_loss (half := false)
      core (fun i => (valid i).2) free qPos qPos budget budget domain domain
      (show (∑ i, (core i).length) ≤ M by omega) (by
        dsimp only
        rw [exactWidth,lowerCharge,coreMass,lossCore,clippedDegree]
        omega)
  have cutoffFree : BridgeFree (BeforeIn clean) k := safe
  obtain ⟨uniqueClean,nonempty⟩ := frozen_length_distinct_of_large_mean simple cutoffFree.halfFree
    two qPos (by omega) caps
  exact ⟨v,vfit,r,rfit,clean,uniqueClean,fun i => ⟨nonempty i,simple i⟩,cutoffFree,enough,atMost,caps⟩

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

private def tightClippingVertices : Finset (Fin 60) :=
  {0,1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33,35,37,47,49,51,53,55,59}

private def tightClippingRows : Finset (Fin 15) := {0,2,4,6,8,10,14}

set_option maxRecDepth 25000 in
/-- The exact localized ordered-pair certificate succeeds after
measuring the degree moment on the shortened rows. -/
theorem literal_clipping_rectangle_moment_margin :
    let paths := literalClippingEqualityRows
    let M := ∑ i, (paths i).length
    let L := 4 * M / 15
    let D := 4 * M / 60
    let A := 4 * L - 2
    let B := 4 * D - 2
    let rows := restrictListPaths paths tightClippingVertices tightClippingRows
    let K := ∑ i, (rows i).length
    let K' := ∑ i, ((rows i).take L).length
    let a := tightClippingVertices.card
    let b := tightClippingRows.card
    let charge := ((M - 1) / (4 * 60)) * a + ((M - 1) / (4 * 15)) * b
    a = 26 ∧ b = 7 ∧ K = 32 ∧ K' = 31 ∧ charge = 7 ∧
    charge * A * B + 2 * (a * a - a) * B + (b * b - b + 2 * K') * A < K * A * B ∧
    K * A * B ≤ charge * A * B + 2 * (a * a - a) * B + (b * b - b + 2 * K) * A := by
  decide +kernel


end OnlineReachabilityPreservers.SourceAudit

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Disjoint singleton padding preserves a regular core and adds one
incidence, one row, and one label on each new singleton. -/
theorem disjointSingletonPadding_regularCore {n m width k : ℕ}
    (rows : Fin n → List (Fin n)) (hn : 0 < n) (widthPos : 0 < width)
    (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : BridgeFree (Before rows) k)
    (length : ∀ i, (rows i).length = width)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card = width) :
    let padded := disjointSingletonPadding rows m
    Function.Injective padded ∧
    (∀ i, padded i ≠ [] ∧ (padded i).Nodup) ∧ BridgeFree (Before padded) k ∧
    (∀ i : Fin n, (padded (Fin.castAdd m i)).length = width) ∧
    (∀ i : Fin m, (padded (Fin.natAdd n i)).length = 1) ∧
    (∀ i : Fin n, (occurrences (fun j => (padded j).toFinset) (Fin.castAdd m i)).card = width) ∧
    (∀ i : Fin m, (occurrences (fun j => (padded j).toFinset) (Fin.natAdd n i)).card = 1) ∧
    (∑ i, (padded i).length) = n*width+m := by
  let padded := disjointSingletonPadding rows m
  have pleft (i : Fin n) : padded (Fin.castAdd m i) = (rows i).map (Fin.castAdd m) :=
    disjointSingletonPadding_left rows i
  have pright (i : Fin m) : padded (Fin.natAdd n i) = [Fin.natAdd n i] :=
    disjointSingletonPadding_right rows i
  have headMem (i : Fin n) : ∃ x : Fin n, Fin.castAdd m x ∈ padded (Fin.castAdd m i) := by
    obtain ⟨x,on⟩ := List.exists_mem_of_ne_nil (rows i) (valid i).1
    exact ⟨x, by rw [pleft]; exact List.mem_map_of_mem on⟩
  have different (i : Fin n) (j : Fin m) : padded (Fin.castAdd m i) ≠ padded (Fin.natAdd n j) := by
    intro equal
    obtain ⟨x,on⟩ := headMem i
    rw [equal,pright] at on
    exact disjointSingletonPadding_apart x j (List.mem_singleton.mp on)
  have inj : Function.Injective padded := by
    intro i j equal
    rcases disjointSingletonPadding_position i with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
      rcases disjointSingletonPadding_position j with ⟨b,rfl⟩ | ⟨b,rfl⟩
    · rw [pleft,pleft] at equal
      exact congrArg (Fin.castAdd m)
        (distinct (List.map_injective_iff.mpr (Fin.castAdd_injective n m) equal))
    · exact (different a b equal).elim
    · exact (different b a equal.symm).elim
    · rw [pright,pright] at equal
      exact List.singleton_inj.mp equal
  have leftLength (i : Fin n) : (padded (Fin.castAdd m i)).length = width := by
    rw [pleft,List.length_map,length]
  have rightLength (i : Fin m) : (padded (Fin.natAdd n i)).length = 1 := by
    rw [pright,List.length_singleton]
  have unchanged (j : Fin (n+m)) :
      (disjointSingletonPadding rows m j).take width = disjointSingletonPadding rows m j := by
    apply List.take_of_length_le
    change (padded j).length ≤ width
    rcases disjointSingletonPadding_position j with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact (leftLength i).le
    · rw [rightLength]
      exact widthPos
  have unchangedBase (j : Fin n) : (rows j).take width = rows j :=
    List.take_of_length_le (length j).le
  obtain ⟨leftDegree,rightDegree⟩ := disjointSingletonPadding_degrees (m := m) rows widthPos
  simp only [unchanged,unchangedBase] at leftDegree rightDegree
  refine ⟨inj,?_,disjointSingletonPadding_fullFree rows hn (fun i => (valid i).2) free,
    leftLength,rightLength,fun i => (leftDegree i).trans (degree i),rightDegree,disjointSingletonPadding_width rows length⟩
  intro i
  change padded i ≠ [] ∧ (padded i).Nodup
  rcases disjointSingletonPadding_position i with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · have lengthPos : 0 < (padded (Fin.castAdd m j)).length := (leftLength j).symm ▸ widthPos
    refine ⟨List.length_pos_iff.mp lengthPos,?_⟩
    rw [pleft]
    exact (valid j).2.map (Fin.castAdd_injective n m)
  · rw [pright]
    simp

end OnlineReachabilityPreservers
