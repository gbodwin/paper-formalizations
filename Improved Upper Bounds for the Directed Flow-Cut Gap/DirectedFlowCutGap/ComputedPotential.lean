import DirectedFlowCutGap.PotentialBandDraw
import DirectedFlowCutGap.EdgeFactorReversal
import DirectedFlowCutGap.RetainedPathSearch
import DirectedFlowCutGap.BinaryNaturalView

/-! Recover conservative vertex coordinates from retained undirected paths.
Every component selects its least vertex as origin. A final exact check
guards the result. -/
namespace DirectedFlowCutGap.ComputedPotential

open scoped BigOperators NNReal
open BinaryArithmetic
open BinaryFractionalWalkOracle (graph)
open RationalEdgeThresholds (Weights weights)
open PotentialBandCut (valid)
open IntegralNetworkFlow IntegralNetworkFlow.Tabulated

variable {n : Nat}

def undirected (A : Vector (Vector Bool n) n) : Digraph (Fin n) :=
  ⟨fun u v => (A[u.val][v.val] || A[v.val][u.val]) = true⟩

private instance (A : Vector (Vector Bool n) n) : DecidableRel (undirected A).Adj :=
  fun u v => inferInstanceAs (Decidable ((A[u.val][v.val] || A[v.val][u.val]) = true))

private def path (A : Vector (Vector Bool n) n) (s t : Fin n) :
    RetainedPathSearch.Result (undirected A) s t :=
  RetainedPathSearch.search (ResidualSearch.Enumeration.fin n) (fun _ _ => (inferInstance,2)) s t

private def reachable (A : Vector (Vector Bool n) n) (s t : Fin n) : Bool :=
  match (path A s t).result with
  | .found _ => true
  | .stopped _ => false

private theorem reachable_iff (A : Vector (Vector Bool n) n) (s t : Fin n) :
    reachable A s t = true ↔ Nonempty (SimplePath (undirected A) s t) := by
  unfold reachable
  cases (path A s t).result with
  | found p => exact ⟨fun _ => ⟨p⟩,fun _ => rfl⟩
  | stopped noPath => exact ⟨fun h => by contradiction,fun present => (noPath present).elim⟩

private def roots (A : Vector (Vector Bool n) n) (t : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun s => reachable A s t = true)

private theorem roots_nonempty (A : Vector (Vector Bool n) n) (t : Fin n) : (roots A t).Nonempty :=
  ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(reachable_iff A t t).mpr ⟨SimplePath.refl _ t⟩⟩⟩

private def origin (A : Vector (Vector Bool n) n) (t : Fin n) : Fin n :=
  (roots A t).min' (roots_nonempty A t)

private theorem origin_reached (A : Vector (Vector Bool n) n) (t : Fin n) :
    Nonempty (SimplePath (undirected A) (origin A t) t) := by
  apply (reachable_iff A _ t).mp
  exact (Finset.mem_filter.mp (Finset.min'_mem (roots A t) (roots_nonempty A t))).2

private theorem roots_of_adj {A : Vector (Vector Bool n) n} {u v : Fin n}
    (arc : (undirected A).Adj u v) : roots A u = roots A v := by
  by_cases same : u=v
  · rw [same]
  have reverse : (undirected A).Adj v u := by simpa only [undirected,Bool.or_comm] using arc
  ext r
  simp only [roots,Finset.mem_filter,Finset.mem_univ,true_and,reachable_iff]
  constructor
  · rintro ⟨p⟩
    obtain ⟨q,_⟩ := p.exists_composition (SimplePath.edge arc same)
    exact ⟨q⟩
  · rintro ⟨p⟩
    obtain ⟨q,_⟩ := p.exists_composition (SimplePath.edge reverse (Ne.symm same))
    exact ⟨q⟩

def signedStep (A : Vector (Vector Bool n) n) (size : Fin n × Fin n → Nat)
    (e : Fin n × Fin n) : Int :=
  if A[e.1.val][e.2.val] then size e else -(size e.swap : Int)

private theorem signedStep_eq {A : Vector (Vector Bool n) n} {size : Fin n × Fin n → Nat}
    (p : Fin n → Int)
    (certified : ∀ e ∈ graphEdges (graph A), (size e : Int) = p e.2-p e.1)
    {u v : Fin n} (arc : (undirected A).Adj u v) :
    signedStep A size (u,v) = p v-p u := by
  unfold signedStep
  by_cases present : A[u.val][v.val] = true
  · simp only [present,ite_true]
    exact certified (u,v) ((mem_graphEdges _ _).mpr present)
  · rw [ite_eq_right present]
    have reverse : A[v.val][u.val] = true := by
      change (A[u.val][v.val] || A[v.val][u.val]) = true at arc
      simpa [present] using arc
    have backward : (size (v,u) : Int) = p u-p v := certified (v,u) ((mem_graphEdges _ _).mpr reverse)
    change -(size (v,u) : Int) = _
    omega

private theorem sum_path (p : Fin n → Int) {A : Vector (Vector Bool n) n}
    {size : Fin n × Fin n → Nat}
    (certified : ∀ e ∈ graphEdges (graph A), (size e : Int) = p e.2-p e.1)
    {s t : Fin n} (q : SimplePath (undirected A) s t) :
    ((FlowTable.edgeList q).map (signedStep A size)).sum = p t-p s := by
  have telescope (k : Nat) (vs : Fin (k+1) → Fin n) :
      (∑ i : Fin k, (p (vs i.succ)-p (vs i.castSucc))) = p (vs (Fin.last k))-p (vs 0) := by
    induction k with
    | zero =>
      rw [Fin.sum_univ_zero]
      simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      have pre := ih (fun v => vs v.castSucc)
      simp only [Fin.succ_castSucc,Fin.castSucc_zero] at pre ⊢
      rw [pre]
      have last : (Fin.last k).succ = Fin.last (k+1) := rfl
      rw [last]
      omega
  simp only [FlowTable.edgeList,List.map_ofFn,List.sum_ofFn]
  calc
    _ = ∑ i : Fin q.edgeLength, (p (q.vertex i.succ)-p (q.vertex i.castSucc)) :=
      Finset.sum_congr rfl fun i _ => signedStep_eq p certified (q.adjacent i)
    _ = p t-p s := by rw [telescope q.edgeLength q.vertex,q.source_eq,q.target_eq]

private def translation (A : Vector (Vector Bool n) n) (size : Fin n × Fin n → Nat)
    (t : Fin n) : Int :=
  (((path A (origin A t) t).edges).map (signedStep A size)).sum

private theorem translation_eq {A : Vector (Vector Bool n) n} {size : Fin n × Fin n → Nat}
    (p : Fin n → Int)
    (certified : ∀ e ∈ graphEdges (graph A), (size e : Int) = p e.2-p e.1) (t : Fin n) :
    translation A size t = p t-p (origin A t) := by
  unfold translation
  let r := path A (origin A t) t
  have correct := r.correct
  cases result : r.result with
  | stopped unreachable => exact (unreachable (origin_reached A t)).elim
  | found q =>
    change (r.edges.map (signedStep A size)).sum = _
    rw [result] at correct
    rw [correct]
    exact sum_path p certified q

def coordinates (A : Vector (Vector Bool n) n) (size : Fin n × Fin n → Nat) : Fin n → Nat :=
  let steps := Vector.ofFn (translation A size)
  let offset := ∑ v : Fin n, steps[v.val].natAbs
  fun t => ((offset : Int)+steps[t.val]).toNat

private theorem coordinates_cast (A : Vector (Vector Bool n) n) (size : Fin n × Fin n → Nat) (t : Fin n) :
    (coordinates A size t : Int) = ((∑ v : Fin n, (translation A size v).natAbs : Nat) : Int) +
      translation A size t := by
  have grows : (translation A size t).natAbs ≤ ∑ v : Fin n, (translation A size v).natAbs :=
    Finset.single_le_sum (f := fun v => (translation A size v).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  simp only [coordinates,Vector.getElem_ofFn,Fin.eta]
  omega

theorem coordinates_preserve {A : Vector (Vector Bool n) n} {size : Fin n × Fin n → Nat}
    (p : Fin n → Int)
    (certified : ∀ e ∈ graphEdges (graph A), (size e : Int) = p e.2-p e.1)
    (e : Fin n × Fin n) (actual : e ∈ graphEdges (graph A)) :
    coordinates A size e.1 ≤ coordinates A size e.2 ∧
      coordinates A size e.2-coordinates A size e.1 = size e := by
  have present : A[e.1.val][e.2.val] = true := (mem_graphEdges _ _).mp actual
  have edge : (undirected A).Adj e.1 e.2 := by simp [undirected,present]
  have root : origin A e.1 = origin A e.2 := by
    unfold origin
    congr 1
    exact roots_of_adj edge
  have a := (coordinates_cast A size e.1).trans (by rw [translation_eq p certified e.1])
  have b := (coordinates_cast A size e.2).trans (by rw [translation_eq p certified e.2,← root])
  have delta : (size e : Int) = p e.2-p e.1 := certified e actual
  omega

/-- Work reported by the retained path searches used to obtain the row of
each signed translation. This excludes signed arithmetic and dense lookups. -/
def searchWork (A : Vector (Vector Bool n) n) : Nat :=
  ∑ t : Fin n, ((∑ r : Fin n, (path A r t).work)+(path A (origin A t) t).work)

theorem searchWork_paid (A : Vector (Vector Bool n) n) :
    searchWork A ≤ n*(n+1)*RetainedPathSearch.searchBound n 2 := by
  let budget := RetainedPathSearch.searchBound n 2
  have paid (r t : Fin n) : (path A r t).work ≤ budget := by
    unfold path
    simpa only [budget,Fintype.card_fin] using
      (RetainedPathSearch.search_bound (G:=undirected A) (ResidualSearch.Enumeration.fin n)
        (fun _ _ => (inferInstance,2)) 2 (fun _ _ => le_rfl) r t)
  calc
    searchWork A ≤ ∑ _ : Fin n, (n*budget+budget) := by
      apply Finset.sum_le_sum
      intro t _
      refine Nat.add_le_add ?_ (paid _ _)
      exact (Finset.sum_le_sum (fun r _ => paid r t)).trans_eq (by simp)
    _ = n*(n+1)*budget := by
      simp [Finset.sum_const,Nat.add_mul,Nat.mul_add,Nat.mul_assoc]


private def binaryMin (a b : Fin n) : Fin n × Nat :=
  let left := BinaryNaturalView.encode a.val
  let right := BinaryNaturalView.encode b.val
  let compared := lessEqual left.1 right.1
  (if compared.1 then a else b,left.2+right.2+compared.2+5)

private theorem binaryMin_value (a b : Fin n) : (binaryMin a b).1 = min a b := by
  have correct := (lessEqual_spec (BinaryNaturalView.encode a.val).1 (BinaryNaturalView.encode b.val).1).1
  rw [BinaryNaturalView.encode_value,BinaryNaturalView.encode_value] at correct
  change ((lessEqual (BinaryNaturalView.encode a.val).1 (BinaryNaturalView.encode b.val).1).1 = true ↔ a ≤ b) at correct
  simp only [binaryMin,correct,min_def]

private def comparisonBudget (n : Nat) : Nat := 32*(n.size+1)^2+17*(n.size+1)+5

private theorem binaryMin_paid (a b : Fin n) : (binaryMin a b).2 ≤ comparisonBudget n := by
  let aa := BinaryNaturalView.encode a.val
  let bb := BinaryNaturalView.encode b.val
  have ha := Nat.size_le_size a.isLt.le
  have hb := Nat.size_le_size b.isLt.le
  have left : aa.2 ≤ 16*(n.size+1)^2 :=
    (BinaryNaturalView.encode_paid a.val).trans (by gcongr)
  have right : bb.2 ≤ 16*(n.size+1)^2 :=
    (BinaryNaturalView.encode_paid b.val).trans (by gcongr)
  have fitsA : aa.1.length ≤ n.size := by
    dsimp only [aa]
    rwa [BinaryNaturalView.encode_bits,Nat.size_eq_bits_len]
  have fitsB : bb.1.length ≤ n.size := by
    dsimp only [bb]
    rwa [BinaryNaturalView.encode_bits,Nat.size_eq_bits_len]
  have compare : (lessEqual aa.1 bb.1).2 ≤ 17*(n.size+1) :=
    ((lessEqual_spec _ _).2).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (max_le fitsA fitsB)))
  change aa.2+bb.2+(lessEqual aa.1 bb.1).2+5 ≤ comparisonBudget n
  unfold comparisonBudget
  omega

private def lowest {G : Digraph (Fin n)} {t : Fin n} (best : Fin n) :
    List (ResidualSearch.Entry G t) → Fin n × Nat
  | [] => (best,1)
  | candidate::rest =>
    let next := binaryMin best candidate.1
    let lowered := lowest next.1 rest
    (lowered.1,next.2+lowered.2+4)

private theorem lowest_spec {G : Digraph (Fin n)} {t : Fin n}
    (entries : List (ResidualSearch.Entry G t)) (best : Fin n) :
    let observed := (lowest best entries).1
    (observed = best ∨ observed ∈ ResidualSearch.keys entries) ∧
      observed ≤ best ∧ (∀ u ∈ ResidualSearch.keys entries, observed ≤ u) := by
  induction entries generalizing best with
  | nil => simp [lowest]
  | cons candidate rest ih =>
    have advanced := ih (min best candidate.1)
    dsimp only at advanced
    simp only [lowest,binaryMin_value,ResidualSearch.keys_cons]
    refine ⟨?_,advanced.2.1.trans (min_le_left _ _),?_⟩
    · rcases advanced.1 with equal | member
      · rcases min_choice best candidate.1 with stays | picked
        · exact Or.inl (equal.trans stays)
        · exact Or.inr (Finset.mem_insert.mpr (Or.inl (equal.trans picked)))
      · exact Or.inr (Finset.mem_insert_of_mem member)
    · intro u listed
      rcases Finset.mem_insert.mp listed with rfl | member
      · exact advanced.2.1.trans (min_le_right _ _)
      · exact advanced.2.2 u member

private theorem lowest_paid {G : Digraph (Fin n)} {t : Fin n}
    (entries : List (ResidualSearch.Entry G t)) (best : Fin n) :
    (lowest best entries).2 ≤ entries.length*(comparisonBudget n+4)+1 := by
  induction entries generalizing best with
  | nil => simp [lowest]
  | cons candidate rest ih =>
    have paid := binaryMin_paid best candidate.1
    have recursive := ih (binaryMin best candidate.1).1
    simp only [lowest,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private def table (A : Vector (Vector Bool n) n) (t : Fin n) :
    RetainedPathSearch.State (undirected A) t × Nat :=
  RetainedPathSearch.rounds (ResidualSearch.Enumeration.fin n)
    (fun _ _ => (inferInstance,2)) (Fintype.card (Fin n))

private theorem table_complete (A : Vector (Vector Bool n) n) (t r : Fin n)
    (present : SimplePath (undirected A) r t) : r ∈ ResidualSearch.keys (table A t).1.legacy.entries := by
  unfold table
  rw [RetainedPathSearch.rounds_legacy,CountedSearch.rounds_value]
  exact ResidualSearch.searchTable_complete (ResidualSearch.Enumeration.fin n) present

private theorem table_keys (A : Vector (Vector Bool n) n) (t : Fin n) :
    ResidualSearch.keys (table A t).1.legacy.entries = roots A t := by
  ext r
  simp only [roots,Finset.mem_filter,Finset.mem_univ,true_and,reachable_iff]
  constructor
  · intro present
    obtain ⟨entry,_,label⟩ := ResidualSearch.mem_keys.mp present
    exact ⟨label ▸ entry.2⟩
  · rintro ⟨present⟩
    exact table_complete A t r present

private theorem extract_lowest (A : Vector (Vector Bool n) n) (t : Fin n) :
    (lowest t (table A t).1.legacy.entries).1 = origin A t := by
  let entries := (table A t).1.legacy.entries
  let candidate := (lowest t entries).1
  have looks := lowest_spec entries t
  have keys : ResidualSearch.keys entries = roots A t := table_keys A t
  have self : t ∈ roots A t := keys ▸ table_complete A t t (SimplePath.refl _ _)
  rw [keys] at looks
  have member : candidate ∈ roots A t := by
    rcases looks.1 with equal | listed
    · exact equal ▸ self
    · exact listed
  unfold origin
  exact le_antisymm (looks.2.2 _ (Finset.min'_mem _ _)) (Finset.min'_le _ _ member)

/-- Construct the backward table once for a target, find the least
retained source and extract just that path. The fee covers table operations
and binary root selection. -/
def cachedPath (A : Vector (Vector Bool n) n) (t : Fin n) : List (Fin n × Fin n) × Nat :=
  let retained := table A t
  let root := lowest t retained.1.legacy.entries
  let found := RetainedPathSearch.extract retained.1 (table_complete A t) root.1
  (found.edges,retained.2+root.2+found.work+8)

theorem cachedPath_value (A : Vector (Vector Bool n) n) (t : Fin n) :
    (cachedPath A t).1 = (path A (origin A t) t).edges := by
  unfold cachedPath
  dsimp only
  rw [extract_lowest]
  rfl

def cachedPathBudget (n : Nat) : Nat :=
  n*(n*(RetainedPathSearch.visitBound n 2+4)+5)+16+
    (n*(comparisonBudget n+4)+1)+(17*n+13)+8

theorem cachedPath_paid (A : Vector (Vector Bool n) n) (t : Fin n) :
    (cachedPath A t).2 ≤ cachedPathBudget n := by
  let retained := table A t
  let root := lowest t retained.1.legacy.entries
  have compute : retained.2 ≤ n*(n*(RetainedPathSearch.visitBound n 2+4)+5)+16 := by
    simpa only [retained,table,Fintype.card_fin] using
      (RetainedPathSearch.rounds_bound (G:=undirected A) (t:=t) (ResidualSearch.Enumeration.fin n)
        (fun _ _ => (inferInstance,2)) 2 (fun _ _ => le_rfl) (Fintype.card (Fin n)))
  have count : retained.1.legacy.entries.length ≤ n := by
    simpa only [Fintype.card_fin] using retained.1.legacy.length_le_card
  have search : root.2 ≤ n*(comparisonBudget n+4)+1 :=
    (lowest_paid retained.1.legacy.entries t).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ count) 1)
  have read : (RetainedPathSearch.extract retained.1 (table_complete A t) root.1).work ≤ 17*n+13 := by
    simpa only [Fintype.card_fin] using
      RetainedPathSearch.extract_bound retained.1 (table_complete A t) root.1
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add compute search) read) 8

/-- The search tables each run once. Signed arithmetic is still separate
from the measured path and root-selection fee. -/
def cachedCoordinates (A : Vector (Vector Bool n) n) (size : Fin n × Fin n → Nat) :
    (Fin n → Nat) × Nat :=
  let paths := Vector.ofFn (cachedPath A)
  let steps := Vector.ofFn fun t => (paths[t.val].1.map (signedStep A size)).sum
  let offset := ∑ v : Fin n, steps[v.val].natAbs
  (fun t => ((offset : Int)+steps[t.val]).toNat,(∑ v : Fin n, (paths[v.val].2+4))+4)

theorem cachedCoordinates_value (A : Vector (Vector Bool n) n) (size : Fin n × Fin n → Nat) :
    (cachedCoordinates A size).1 = coordinates A size := by
  simp only [cachedCoordinates,coordinates,Vector.getElem_ofFn,Fin.eta,cachedPath_value,translation]

theorem cachedCoordinates_paid (A : Vector (Vector Bool n) n) (size : Fin n × Fin n → Nat) :
    (cachedCoordinates A size).2 ≤ n*(cachedPathBudget n+4)+4 := by
  have bound : (∑ t : Fin n, ((cachedPath A t).2+4)) ≤ n*(cachedPathBudget n+4) := by
    calc
      _ ≤ ∑ _t : Fin n, (cachedPathBudget n+4) :=
        Finset.sum_le_sum (fun t _ => Nat.add_le_add_right (cachedPath_paid A t) 4)
      _ = _ := by simp
  simpa only [cachedCoordinates,Vector.getElem_ofFn,Fin.eta] using Nat.add_le_add_right bound 4

end DirectedFlowCutGap.ComputedPotential
