import OnlineReachabilityPreservers.HalfFiveFittedDenseCrop
import OnlineReachabilityPreservers.OppositePruningGain

/-! Reversed pairs force many supported returns at fixed consecutive cuts. -/

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex

local notation "Before" => SourceAudit.BeforeIn

private theorem mappedLongReversePair_length {n : ℕ} (f : Fin 120 ↪ Fin n) (side : Fin 2) :
    ((oppositeRows 120 side).map f).length=120 := by
  unfold oppositeRows
  split <;> simp only [List.length_map,List.length_finRange,List.length_ofFn]

private theorem mappedLongReversePair_idx {n : ℕ} (f : Fin 120 ↪ Fin n) (side : Fin 2) (x : Fin 120) :
    ((oppositeRows 120 side).map f).idxOf (f x) = if side=0 then x.val else x.rev.val := by
  have simple := (oppositeRows_simple 120 side).map f.injective
  by_cases first : side=0
  · have bound : x.val<((oppositeRows 120 side).map f).length := by
      rw [mappedLongReversePair_length]
      exact x.isLt
    have idx := simple.idxOf_getElem x.val bound
    have value : ((oppositeRows 120 side).map f)[x.val] = f x := by
      simp only [oppositeRows,first,ite_true,List.getElem_map,List.getElem_finRange]
      exact congrArg f (Fin.ext rfl)
    rw [value] at idx
    simpa only [first,ite_true] using idx
  · have bound : x.rev.val<((oppositeRows 120 side).map f).length := by
      rw [mappedLongReversePair_length]
      exact x.rev.isLt
    have idx := simple.idxOf_getElem x.rev.val bound
    have value : ((oppositeRows 120 side).map f)[x.rev.val] = f x := by
      simpa only [oppositeRows,first,ite_false,List.getElem_map,List.getElem_ofFn] using
        congrArg f (Fin.rev_rev x)
    rw [value] at idx
    simpa only [first,ite_false] using idx

private theorem longReversePair_mem {n : ℕ} (f : Fin 120 ↪ Fin n) (side : Fin 2) (x : Fin 120) :
    f x∈(oppositeRows 120 side).map f := by
  apply List.mem_map_of_mem
  fin_cases side
  · simp [oppositeRows]
  · exact List.mem_ofFn.mpr ⟨x.rev,Fin.rev_rev x⟩

/-- Choose one of the two nonempty pieces of a simple length-120 row at width 80. -/
def longReversePairBlock {n p : ℕ} (paths : Fin p → List (Fin n)) (i : Fin p)
    (simple : (paths i).Nodup) (length : (paths i).length=120) (block : Fin 2) :
    ListBlockIndex paths 80 :=
  ⟨i,⟨block.val,by
    have full : blockCount (paths i).toFinset 80=2 := by
      rw [blockCount,List.toFinset_card_of_nodup simple,length]
    exact full.symm ▸ block.isLt⟩⟩

theorem longReversePairBlock_length {n p : ℕ} (paths : Fin p → List (Fin n)) (i : Fin p)
    (simple : (paths i).Nodup) (length : (paths i).length=120) (block : Fin 2) :
    (splitListPaths paths 80 (longReversePairBlock paths i simple length block)).length =
      (if block=0 then 80 else 40) := by
  let positions := List.finRange 120
  have chars : List.ofFn (fun j : Fin 120 => (paths i)[j.val]'(by rw [length]; exact j.isLt)) =
      paths i := by
    apply List.ext_getElem
    · simp only [List.length_ofFn,length]
    · intro j h k
      exact List.getElem_ofFn h
  have same : (splitListPaths paths 80 (longReversePairBlock paths i simple length block)).length =
      (localPathBlock positions 80 block.val).length := by
    let atPos (v : Fin 120) := (paths i)[v.val]'(by rw [length]; exact v.isLt)
    have mapEq : positions.map atPos=paths i := by
      change (List.ofFn id).map atPos=paths i
      rw [List.map_ofFn]
      exact chars
    have idx (v : Fin 120) : (paths i).idxOf (atPos v)=v.val :=
      simple.idxOf_getElem v.val (by rw [length]; exact v.isLt)
    let keep (v : Fin n) := decide ((paths i).idxOf v/80=block.val)
    change ((paths i).filter keep).length = _
    calc
      _ = ((positions.map atPos).filter keep).length := congrArg (fun l => (l.filter keep).length) mapEq.symm
      _ = (positions.filter (keep ∘ atPos)).length := by rw [List.filter_map,List.length_map]
      _ = _ := by
        congr 1
        apply List.filter_congr
        intro x _
        simp only [keep,Function.comp_apply,idx,List.idxOf_finRange,positions]
  rw [same]
  fin_cases block <;> decide +kernel

/-- The four occupied cells at one position in each of the first two
forties of an oppositely traversed length-120 pair. -/
def longReversePairReturnCells {n p : ℕ} {paths : Fin p → List (Fin n)}
    (forward reverseFirst reverseLast : ListBlockIndex paths 80) (f : Fin 120 ↪ Fin n)
    (point : Fin 40 × Fin 40) : Finset (ListBlockIndex paths 80 × Fin n) :=
  let x := f ⟨point.1.val,by omega⟩
  let v := f ⟨40+point.2.val,by omega⟩
  {(forward,v),(reverseFirst,v),(forward,x),(reverseLast,x)}

/-- For forward and reverse rows on the same ordered 120 labels, keeping
their forward first piece and both reverse pieces gives at least 1600
different supported path returns at width 80. -/
theorem longReversePair_return_cells {n p : ℕ} (paths : Fin p → List (Fin n))
    (earlier later : Fin p) (arrival : earlier<later) (f : Fin 120 ↪ Fin n)
    (forwardRow : paths earlier=(oppositeRows 120 0).map f)
    (reverseRow : paths later=(oppositeRows 120 1).map f)
    (B : Finset (ListBlockIndex paths 80)) (D : ℕ) :
    let forward := longReversePairBlock paths earlier
      (forwardRow.symm ▸ (oppositeRows_simple 120 0).map f.injective)
      (forwardRow.symm ▸ mappedLongReversePair_length f 0) 0
    let reverseFirst := longReversePairBlock paths later
      (reverseRow.symm ▸ (oppositeRows_simple 120 1).map f.injective)
      (reverseRow.symm ▸ mappedLongReversePair_length f 1) 0
    let reverseLast := longReversePairBlock paths later
      (reverseRow.symm ▸ (oppositeRows_simple 120 1).map f.injective)
      (reverseRow.symm ▸ mappedLongReversePair_length f 1) 1
    forward∈B → reverseFirst∈B → reverseLast∈B →
    let cells := longReversePairReturnCells forward reverseFirst reverseLast f
    Function.Injective cells ∧
    ∀ point, cells point∈supportedWidthReturnSets paths D 80 B (pieceIncidences (splitListPaths paths 80) B) := by
  classical
  dsimp only
  let forward := longReversePairBlock paths earlier
    (forwardRow.symm ▸ (oppositeRows_simple 120 0).map f.injective)
    (forwardRow.symm ▸ mappedLongReversePair_length f 0) 0
  let reverseFirst := longReversePairBlock paths later
    (reverseRow.symm ▸ (oppositeRows_simple 120 1).map f.injective)
    (reverseRow.symm ▸ mappedLongReversePair_length f 1) 0
  let reverseLast := longReversePairBlock paths later
    (reverseRow.symm ▸ (oppositeRows_simple 120 1).map f.injective)
    (reverseRow.symm ▸ mappedLongReversePair_length f 1) 1
  let cells := longReversePairReturnCells forward reverseFirst reverseLast f
  change forward∈B → reverseFirst∈B → reverseLast∈B →
    Function.Injective cells ∧
    ∀ point, cells point∈supportedWidthReturnSets paths D 80 B (pieceIncidences (splitListPaths paths 80) B)
  intro onForward onFirst onLast
  have acrossFirst : forward≠reverseFirst := fun h => arrival.ne (congrArg Sigma.fst h)
  have acrossLast : forward≠reverseLast := fun h => arrival.ne (congrArg Sigma.fst h)
  have reverseApart : reverseFirst≠reverseLast := by
    intro eq
    exact (by decide : ¬ (0:ℕ)=1) (congrArg (fun b : ListBlockIndex paths 80 => b.snd.val) eq)
  have names (point : Fin 40 × Fin 40) :
      f (⟨point.1.val,by omega⟩ : Fin 120) ≠ f ⟨40+point.2.val,by omega⟩ := by
    intro eq
    have vals := congrArg Fin.val (f.injective eq)
    change point.1.val=40+point.2.val at vals
    omega
  constructor
  · intro i j eq
    have low : (reverseLast,f (⟨i.1.val,by omega⟩ : Fin 120))∈cells j := by
      rw [← eq]
      simp [cells,longReversePairReturnCells]
    have high : (reverseFirst,f (⟨40+i.2.val,by omega⟩ : Fin 120))∈cells j := by
      rw [← eq]
      simp [cells,longReversePairReturnCells]
    simp [cells,longReversePairReturnCells,Prod.mk.injEq,acrossFirst.symm,acrossLast.symm,
      reverseApart,reverseApart.symm] at low high
    exact Prod.ext (Fin.ext low) (Fin.ext high)
  · intro point
    let x : Fin 120 := ⟨point.1.val,by omega⟩
    let v : Fin 120 := ⟨40+point.2.val,by omega⟩
    let a := (forward,f v)
    let b := (reverseFirst,f v)
    let c := (forward,f x)
    let d := (reverseLast,f x)
    have lateX : (paths later).idxOf (f x)=119-x.val := by
      rw [reverseRow,mappedLongReversePair_idx]
      simp [Fin.val_rev]
    have lateV : (paths later).idxOf (f v)=119-v.val := by
      rw [reverseRow,mappedLongReversePair_idx]
      simp [Fin.val_rev]
    have earlyX : (paths earlier).idxOf (f x)=x.val := by
      rw [forwardRow,mappedLongReversePair_idx]
      rfl
    have earlyV : (paths earlier).idxOf (f v)=v.val := by
      rw [forwardRow,mappedLongReversePair_idx]
      rfl
    have memEarly (u : Fin 120) : f u∈paths earlier := by
      rw [forwardRow]
      exact longReversePair_mem f 0 u
    have memLate (u : Fin 120) : f u∈paths later := by
      rw [reverseRow]
      exact longReversePair_mem f 1 u
    have inA : f v∈splitListPaths paths 80 forward := by
      refine mem_localPathBlock.mpr ⟨memEarly v,?_⟩
      change (paths earlier).idxOf (f v)/80=0
      rw [earlyV]
      exact Nat.div_eq_of_lt (show v.val<80 from by dsimp [v]; omega)
    have inC : f x∈splitListPaths paths 80 forward := by
      refine mem_localPathBlock.mpr ⟨memEarly x,?_⟩
      change (paths earlier).idxOf (f x)/80=0
      rw [earlyX]
      exact Nat.div_eq_of_lt (show x.val<80 from by dsimp [x]; omega)
    have inB : f v∈splitListPaths paths 80 reverseFirst := by
      refine mem_localPathBlock.mpr ⟨memLate v,?_⟩
      change (paths later).idxOf (f v)/80=0
      rw [lateV]
      dsimp [v]
      omega
    have inD : f x∈splitListPaths paths 80 reverseLast := by
      refine mem_localPathBlock.mpr ⟨memLate x,?_⟩
      change (paths later).idxOf (f x)/80=1
      rw [lateX]
      dsimp [x]
      omega
    have before : Before paths earlier (f x) (f v) := by
      refine ⟨memEarly x,memEarly v,?_⟩
      rw [earlyX,earlyV]
      dsimp [x,v]
      omega
    have after : Before paths later (f v) (f x) := by
      refine ⟨memLate v,memLate x,?_⟩
      rw [lateX,lateV]
      dsimp [x,v]
      omega
    have simple : (paths earlier).Nodup :=
      forwardRow.symm ▸ (oppositeRows_simple 120 0).map f.injective
    have rawBefore : Before (splitListPaths paths 80) forward (f x) (f v) :=
      (listBefore_sublist_iff (paths := fun j : ListBlockIndex paths 80 => paths j.fst)
        (cut := splitListPaths paths 80) simple List.filter_sublist inC inA).mpr before
    have different : f x≠f v := names point
    have four : ({a,b,c,d} : Finset (ListBlockIndex paths 80 × Fin n)).card=4 := by
      simp [a,b,c,d,Prod.mk.injEq,acrossFirst,acrossLast,reverseApart,different.symm]
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,four⟩,a,?_,b,?_,Or.inl ?_⟩
    · change ({a,b,c,d} : Finset (ListBlockIndex paths 80 × Fin n)) ⊆ _
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_pieceIncidences.mpr ⟨onForward,inA⟩,mem_pieceIncidences.mpr ⟨onFirst,inB⟩,
        mem_pieceIncidences.mpr ⟨onForward,inC⟩,mem_pieceIncidences.mpr ⟨onLast,inD⟩⟩
    · change a∈({a,b,c,d} : Finset _)
      simp
    · change b∈({a,b,c,d} : Finset _)
      simp
    · exact ⟨rfl,arrival,f x,Or.inr ⟨reverseLast,reverseApart.symm,rfl,inD,inB,rawBefore,after,
        by change c∈({a,b,c,d} : Finset _); simp,by change d∈({a,b,c,d} : Finset _); simp⟩⟩

/-- A specified pair of opposite, simple rows on 120 labels. -/
structure LongReverseWidthPair {n p : ℕ} (paths : Fin p → List (Fin n)) where
  earlier : Fin p
  later : Fin p
  arrival : earlier<later
  embed : Fin 120 ↪ Fin n
  forwardRow : paths earlier=(oppositeRows 120 0).map embed
  reverseRow : paths later=(oppositeRows 120 1).map embed

namespace LongReverseWidthPair

variable {n p : ℕ} {paths : Fin p → List (Fin n)}

def forward (pair : LongReverseWidthPair paths) : ListBlockIndex paths 80 :=
  longReversePairBlock paths pair.earlier
    (pair.forwardRow.symm ▸ (oppositeRows_simple 120 0).map pair.embed.injective)
    (pair.forwardRow.symm ▸ mappedLongReversePair_length pair.embed 0) 0

def reverseFirst (pair : LongReverseWidthPair paths) : ListBlockIndex paths 80 :=
  longReversePairBlock paths pair.later
    (pair.reverseRow.symm ▸ (oppositeRows_simple 120 1).map pair.embed.injective)
    (pair.reverseRow.symm ▸ mappedLongReversePair_length pair.embed 1) 0

def reverseLast (pair : LongReverseWidthPair paths) : ListBlockIndex paths 80 :=
  longReversePairBlock paths pair.later
    (pair.reverseRow.symm ▸ (oppositeRows_simple 120 1).map pair.embed.injective)
    (pair.reverseRow.symm ▸ mappedLongReversePair_length pair.embed 1) 1

def returns (pair : LongReverseWidthPair paths) (point : Fin 40 × Fin 40) :
    Finset (ListBlockIndex paths 80 × Fin n) :=
  longReversePairReturnCells pair.forward pair.reverseFirst pair.reverseLast pair.embed point

def parent (pair : LongReverseWidthPair paths) (choice : Fin 2) : Fin p :=
  if choice=0 then pair.earlier else pair.later

theorem returns_parents (pair : LongReverseWidthPair paths) {point : Fin 40 × Fin 40}
    {cell : ListBlockIndex paths 80 × Fin n} (on : cell∈pair.returns point) :
    cell.1.fst=pair.earlier ∨ cell.1.fst=pair.later := by
  simp only [returns,longReversePairReturnCells,mem_insert,mem_singleton] at on
  rcases on with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

end LongReverseWidthPair

/-- For row-disjoint long pairs, the number of supported returns and
the loss to the row-piece crop jointly account for all pairs. -/
theorem width_eighty_returns_of_disjoint_long_reverse_pairs {n p m : ℕ}
    (paths : Fin p → List (Fin n)) (pairs : Fin m → LongReverseWidthPair paths)
    (separate : Function.Injective (fun gx : Fin m × Fin 2 => (pairs gx.1).parent gx.2))
    (D : ℕ) (B : Finset (ListBlockIndex paths 80)) :
    1600*m ≤ (supportedWidthReturnSets paths D 80 B (pieceIncidences (splitListPaths paths 80) B)).card
      +40*(∑ i ∈ univ \ B, (splitListPaths paths 80 i).length) := by
  classical
  let intact := (univ : Finset (Fin m)).filter fun g =>
    (pairs g).forward∈B ∧ (pairs g).reverseFirst∈B ∧ (pairs g).reverseLast∈B
  let missing := univ \ intact
  let family := supportedWidthReturnSets paths D 80 B (pieceIncidences (splitListPaths paths 80) B)
  have sameOwner {g h : Fin m} {i j : Fin p}
      (left : i=(pairs g).earlier ∨ i=(pairs g).later)
      (right : j=(pairs h).earlier ∨ j=(pairs h).later) (eq : i=j) : g=h := by
    have name {g : Fin m} {i : Fin p} (on : i=(pairs g).earlier ∨ i=(pairs g).later) :
        ∃ choice : Fin 2, (pairs g).parent choice=i := by
      rcases on with rfl | rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    obtain ⟨a,ha⟩ := name left
    obtain ⟨b,hb⟩ := name right
    exact congrArg Prod.fst (@separate (g,a) (h,b) (ha.trans (eq.trans hb.symm)))
  have returns (g : intact) : Function.Injective (pairs g.val).returns ∧
      ∀ point, (pairs g.val).returns point∈family := by
    obtain ⟨onF,onR,onS⟩ := (mem_filter.mp g.property).2
    exact longReversePair_return_cells paths (pairs g.val).earlier (pairs g.val).later
      (pairs g.val).arrival (pairs g.val).embed (pairs g.val).forwardRow (pairs g.val).reverseRow
      B D onF onR onS
  let collect (data : intact × (Fin 40 × Fin 40)) := (pairs data.1.val).returns data.2
  have collectIn (data : intact × (Fin 40 × Fin 40)) : collect data∈family := (returns data.1).2 data.2
  have collectInj : Function.Injective collect := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    let point := ((pairs i.val).forward,(pairs i.val).embed ⟨x.1.val,by omega⟩)
    have left : point∈(pairs i.val).returns x := by
      simp [point,LongReverseWidthPair.returns,longReversePairReturnCells]
    change (pairs i.val).returns x = (pairs j.val).returns y at eq
    have right : point∈(pairs j.val).returns y := eq ▸ left
    have gEq : i=j := Subtype.ext (sameOwner ((pairs i.val).returns_parents left)
      ((pairs j.val).returns_parents right) rfl)
    subst j
    exact Prod.ext rfl ((returns i).1 eq)
  have many : 1600*intact.card≤family.card := by
    have card := Fintype.card_le_of_injective (fun t => (⟨collect t,collectIn t⟩ : family))
      (fun _ _ eq => collectInj (congrArg Subtype.val eq))
    simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.mul_comm] using card
  have findOmitted (g : missing) : ∃ i : ListBlockIndex paths 80, i∉B ∧
      (i.fst=(pairs g.val).earlier ∨ i.fst=(pairs g.val).later) ∧
      40≤(splitListPaths paths 80 i).length := by
    have absent := (mem_sdiff.mp g.property).2
    have tooFew : ¬ ((pairs g.val).forward∈B ∧ (pairs g.val).reverseFirst∈B ∧ (pairs g.val).reverseLast∈B) :=
      fun all => absent (mem_filter.mpr ⟨mem_univ _,all⟩)
    let pair := pairs g.val
    by_cases onF : pair.forward∈B
    · by_cases onR : pair.reverseFirst∈B
      · have noLast : pair.reverseLast∉B := fun on => tooFew ⟨onF,onR,on⟩
        refine ⟨pair.reverseLast,noLast,Or.inr rfl,?_⟩
        rw [LongReverseWidthPair.reverseLast,longReversePairBlock_length]
        decide
      · refine ⟨pair.reverseFirst,onR,Or.inr rfl,?_⟩
        rw [LongReverseWidthPair.reverseFirst,longReversePairBlock_length]
        decide
    · refine ⟨pair.forward,onF,Or.inl rfl,?_⟩
      rw [LongReverseWidthPair.forward,longReversePairBlock_length]
      decide
  let omitted (g : missing) := (findOmitted g).choose
  have omittedInj : Function.Injective omitted := by
    intro g h eq
    apply Subtype.ext
    exact sameOwner (findOmitted g).choose_spec.2.1 (findOmitted h).choose_spec.2.1 (congrArg Sigma.fst eq)
  have loss : 40*missing.card ≤ ∑ i ∈ univ \ B, (splitListPaths paths 80 i).length := by
    calc
      _ = ∑ g : missing, (40:ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ g : missing, (splitListPaths paths 80 (omitted g)).length :=
        sum_le_sum (fun g _ => (findOmitted g).choose_spec.2.2)
      _ = ∑ i ∈ (univ : Finset missing).image omitted, (splitListPaths paths 80 i).length := by
        rw [sum_image (fun _ _ _ _ eq => omittedInj eq)]
      _ ≤ _ := sum_le_sum_of_subset (by
        intro i member
        obtain ⟨g,_,rfl⟩ := mem_image.mp member
        exact mem_sdiff.mpr ⟨mem_univ _,(findOmitted g).choose_spec.1⟩)
  have partition : missing.card+intact.card=m := by
    rw [show missing = univ \ intact from rfl,card_sdiff_add_card_eq_card (subset_univ intact)]
    simp
  change 1600*m ≤ family.card+40*(∑ i ∈ univ \ B, (splitListPaths paths 80 i).length)
  omega

/-- At the specified total mass and path budget, sufficiently many long
opposite pairs rule out the fixed-cut return budget. -/
theorem not_fittedPathReturnBudget_of_long_reverse_pairs {n p m : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (pairs : Fin m → LongReverseWidthPair paths)
    (separate : Function.Injective (fun gx : Fin m × Fin 2 => (pairs gx.1).parent gx.2))
    (positive : 0<m) (rowCount : p=22*m) (mass : (∑ i, (paths i).length)=440*m) :
    ¬ FittedPathReturnBudget paths := by
  let M := ∑ i, (paths i).length
  let D := 4*M/n
  have width : 4*M/p=80 := by
    change 4*(∑ i, (paths i).length)/p=80
    rw [mass,rowCount,show 4*(440*m)=80*(22*m) by ring,
      Nat.mul_div_cancel _ (by omega : 0<22*m)]
  intro guard
  change ∃ B : Finset (ListBlockIndex paths (4*M/p)), B.card≤p ∧
    29*M≤31*(∑ i ∈ B, (splitListPaths paths (4*M/p) i).length) ∧
    10*(supportedWidthReturnSets paths D (4*M/p) B
      (pieceIncidences (splitListPaths paths (4*M/p)) B)).card≤7*M at guard
  rw [width] at guard
  obtain ⟨B,_,kept,small⟩ := guard
  have partition : (∑ i ∈ univ \ B, (splitListPaths paths 80 i).length)
      +(∑ i ∈ B, (splitListPaths paths 80 i).length)=M := by
    rw [sum_sdiff (subset_univ B),splitListPaths_size paths simple 80]
  have large := width_eighty_returns_of_disjoint_long_reverse_pairs paths pairs separate D B
  change M=440*m at mass
  omega

end OnlineReachabilityPreservers
