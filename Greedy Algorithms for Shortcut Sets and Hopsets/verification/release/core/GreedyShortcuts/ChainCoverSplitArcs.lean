import GreedyShortcuts.ChainCoverSplitNetwork

/-! Executable sparse layout of the split network on supplied packed
vertices and original edges. The mathematical capacity of absent arcs is
zero, so the flow contract can use a table without requiring a dense input. -/
namespace GreedyShortcuts.ChainCoverFlow

open Vertex
variable {V : Type*}

private def localPairs (v : V) : List (Vertex V × Vertex V) :=
  [(.source,entry v),(entry v,bypass v),(bypass v,exit v),
    (entry v,mark v),(mark v,exit v),(exit v,.sink)]

def edgePairs (vertices : List V) (edges : List (V × V)) : List (Vertex V × Vertex V) :=
  (.source,.sink) :: (vertices.flatMap localPairs ++ edges.map (fun (u,v) => (exit u,entry v)))

theorem edgePairs_length (vertices : List V) (edges : List (V × V)) :
    (edgePairs vertices edges).length = edges.length+6*vertices.length+1 := by
  have h (vs : List V) : (vs.flatMap localPairs).length = 6*vs.length := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.flatMap_cons,List.length_append,localPairs,List.length_cons,List.length_nil,ih]
      omega
  simp only [edgePairs,List.length_cons,List.length_append,List.length_map,h]
  omega

theorem edgePairs_mem (G : V → V → Prop) (vertices : List V) (edges : List (V × V))
    (hv : ∀ v, v ∈ vertices)
    (he : ∀ u v, (u,v) ∈ edges ↔ u ≠ v ∧ G u v) (x y : Vertex V) :
    (x,y) ∈ edgePairs vertices edges ↔ edge G x y := by
  have hx : (x,y) ∈ edges.map (fun (u,v) => (exit u,entry v)) ↔
      ∃ u v, x=exit u ∧ y=entry v ∧ u ≠ v ∧ G u v := by
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨u,v⟩,h,hxy⟩
      exact ⟨u,v,(congrArg Prod.fst hxy).symm,(congrArg Prod.snd hxy).symm,(he u v).mp h⟩
    · rintro ⟨u,v,rfl,rfl,h⟩
      exact ⟨(u,v),(he u v).mpr h,rfl⟩
  simp only [edgePairs,List.mem_cons,List.mem_append,List.mem_flatMap,hx,hv,true_and]
  have hlocal (v : V) : (x,y) ∈ localPairs v ↔
      (x=.source ∧ y=entry v) ∨ (x=entry v ∧ y=bypass v) ∨
      (x=bypass v ∧ y=exit v) ∨ (x=entry v ∧ y=mark v) ∨
      (x=mark v ∧ y=exit v) ∨ (x=exit v ∧ y=.sink) := by
    simp [localPairs]
  simp only [hlocal,Prod.mk.injEq]
  cases x with
  | source =>
    cases y with
    | source | sink => simp [edge,entry,exit,bypass,mark]
    | part v a => cases a <;> simp [edge,entry,exit,bypass,mark]
  | sink =>
    cases y with
    | source | sink => simp [edge,entry,exit,bypass,mark]
    | part v a => cases a <;> simp [edge,entry,exit,bypass,mark]
  | part u a =>
    cases y with
    | source | sink => cases a <;> simp [edge,entry,exit,bypass,mark]
    | part v b => cases a <;> cases b <;> simp [edge,entry,exit,bypass,mark,eq_comm]

private def localOwner (e : Vertex V × Vertex V) : Option V :=
  match e with
  | (.part v _,_) | (.source,.part v _) => some v
  | _ => none

private theorem owner_of_local {v : V} {a : Vertex V × Vertex V} (ha : a ∈ localPairs v) :
    localOwner a = some v := by
  simp only [localPairs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem edgePairs_nodup (vertices : List V) (edges : List (V × V))
    (hv : vertices.Nodup) (he : edges.Nodup) : (edgePairs vertices edges).Nodup := by
  unfold edgePairs
  apply List.nodup_cons.mpr
  constructor
  · simp [List.mem_flatMap,List.mem_map,localPairs,entry,exit,bypass,mark]
  · apply List.nodup_append.mpr
    refine ⟨?_,?_,?_⟩
    · apply List.nodup_flatMap.mpr
      refine ⟨fun u _ => by simp [localPairs,entry,exit,bypass,mark],?_⟩
      apply hv.imp
      intro u v hne a ha hb
      exact hne (Option.some.inj ((owner_of_local ha).symm.trans (owner_of_local hb)))
    · apply he.map
      intro e f h
      exact Prod.ext ((Vertex.part.inj (congrArg Prod.fst h)).1)
        ((Vertex.part.inj (congrArg Prod.snd h)).1)
    · intro e hl f hr h
      subst f
      obtain ⟨v,_,hv'⟩ := List.mem_flatMap.mp hl
      obtain ⟨⟨u,w⟩,_,rfl⟩ := List.mem_map.mp hr
      simp [localPairs,entry,exit,bypass,mark] at hv'

structure Arc (V : Type*) where
  tail : Vertex V
  head : Vertex V
  limit : ℕ
  price : ℤ

variable [DecidableEq V]

private def intoMark : Vertex V → Vertex V → Bool
  | .part u .entry, .part v .mark => decide (u=v)
  | _, _ => false

private def outOfMark : Vertex V → Vertex V → Bool
  | .part u .mark, .part v .exit => decide (u=v)
  | _, _ => false

private theorem intoMark_spec (x y : Vertex V) : intoMark x y = true ↔ markInput x y := by
  cases x <;> cases y <;> try simp [intoMark,markInput,entry,mark]
  rename_i _ a _ b
  cases a <;> cases b <;> dsimp [intoMark,markInput,entry,mark] <;> simp [eq_comm]

private theorem outOfMark_spec (x y : Vertex V) : outOfMark x y = true ↔ markOutput x y := by
  cases x <;> cases y <;> try simp [outOfMark,markOutput,mark,exit]
  rename_i _ a _ b
  cases a <;> cases b <;> dsimp [outOfMark,markOutput,mark,exit] <;> simp [eq_comm]

def toArc (k : ℕ) (e : Vertex V × Vertex V) : Arc V where
  tail := e.1
  head := e.2
  limit := if intoMark e.1 e.2 || outOfMark e.1 e.2 then 1 else k
  price := if intoMark e.1 e.2 then -1 else 0

def arcs (k : ℕ) (vertices : List V) (edges : List (V × V)) : List (Arc V) :=
  (edgePairs vertices edges).map (toArc k)

theorem arcs_length (k : ℕ) (vertices : List V) (edges : List (V × V)) :
    (arcs k vertices edges).length = edges.length+6*vertices.length+1 := by
  simp only [arcs,List.length_map,edgePairs_length]

theorem arcs_cost_abs_le (k : ℕ) (vertices : List V) (edges : List (V × V)) (a : Arc V)
    (ha : a ∈ arcs k vertices edges) : a.price.natAbs ≤ 1 := by
  obtain ⟨⟨x,y⟩,_,rfl⟩ := List.mem_map.mp ha
  change (if intoMark x y then (-1 : ℤ) else 0).natAbs ≤ 1
  split <;> decide

theorem arcs_limit_le (k bound : ℕ) (hk : k ≤ bound) (hb : 1 ≤ bound)
    (vertices : List V) (edges : List (V × V)) (a : Arc V)
    (ha : a ∈ arcs k vertices edges) : a.limit ≤ bound := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  unfold toArc
  split
  · exact hb
  · exact hk

theorem arc_spec (G : V → V → Prop) (k : ℕ) {x y : Vertex V} (he : edge G x y) :
    (toArc k (x,y)).limit = capacity G k x y ∧ (toArc k (x,y)).price = cost x y := by
  classical
  simp only [toArc,capacity,ite_eq_left he,cost,Bool.or_eq_true,intoMark_spec,outOfMark_spec,and_self]

theorem arcs_spec (G : V → V → Prop) (k : ℕ) (vertices : List V) (edges : List (V × V))
    (hv : ∀ v, v ∈ vertices)
    (he : ∀ u v, (u,v) ∈ edges ↔ u ≠ v ∧ G u v) (a : Arc V) :
    a ∈ arcs k vertices edges ↔
      edge G a.tail a.head ∧ a.limit = capacity G k a.tail a.head ∧ a.price = cost a.tail a.head := by
  rw [arcs,List.mem_map]
  constructor
  · rintro ⟨⟨x,y⟩,hm,rfl⟩
    have hh := (edgePairs_mem G vertices edges hv he x y).mp hm
    exact ⟨hh,arc_spec G k hh⟩
  · rintro ⟨hh,hlimit,hprice⟩
    have ha := arc_spec G k hh
    refine ⟨(a.tail,a.head),(edgePairs_mem G vertices edges hv he _ _).mpr hh,?_⟩
    cases a
    simp only [toArc] at ha ⊢
    simp only [ha.1.trans hlimit.symm,ha.2.trans hprice.symm]

theorem arcs_endpoints_nodup (k : ℕ) (vertices : List V) (edges : List (V × V))
    (hv : vertices.Nodup) (he : edges.Nodup) :
    ((arcs k vertices edges).map (fun a => (a.tail,a.head))).Nodup := by
  have hfun : (fun e : Vertex V × Vertex V => (e.1,e.2)) = id := by
    funext e
    cases e
    rfl
  simpa only [arcs,List.map_map,Function.comp_def,toArc,hfun,List.map_id] using
    edgePairs_nodup vertices edges hv he


/-- Count the traversals of the tail-recursive flat map. The charge
includes each outer step, appending each produced list, and the final
conversion of the accumulating array to a list. -/
def flatMapWithPackingVisits {α β : Type*} (f : α → List β) (xs : List α) : List β × ℕ :=
  go xs #[]
where
  go : List α → Array β → List β × ℕ
    | [], acc => (acc.toList,acc.size+2)
    | x::rest, acc =>
      let block := f x
      let next := go rest (acc ++ block)
      (next.1,next.2+block.length+2)

private theorem flatMapWithPackingVisits_go_spec {α β : Type*} (f : α → List β) (xs : List α) (acc : Array β) :
    (flatMapWithPackingVisits.go f xs acc).1 = acc.toList++xs.flatMap f ∧
      (flatMapWithPackingVisits.go f xs acc).2 = acc.size+2*xs.length+2*(xs.flatMap f).length+2 := by
  induction xs generalizing acc with
  | nil => simp [flatMapWithPackingVisits.go]
  | cons x xs ih =>
    obtain ⟨hResult,hCount⟩ := ih (acc ++ f x)
    simp only [flatMapWithPackingVisits.go,List.flatMap_cons,List.length_cons,List.length_append,hResult,hCount]
    constructor
    · simp [List.append_assoc]
    · have hSize : (acc ++ f x).size = acc.size+(f x).length := by
        rw [Array.size_eq_length_toList,Array.toList_appendList,List.length_append,← Array.size_eq_length_toList]
      rw [hSize]
      omega

theorem flatMapWithPackingVisits_spec {α β : Type*} (f : α → List β) (xs : List α) :
    (flatMapWithPackingVisits f xs).1 = xs.flatMap f ∧
      (flatMapWithPackingVisits f xs).2 = 2*xs.length+2*(xs.flatMap f).length+2 := by
  simpa [flatMapWithPackingVisits] using flatMapWithPackingVisits_go_spec f xs #[]


/-- Split arc generation with charges for the exact list layout.
The list-map and append passes include the second scans used by the
tail-recursive library versions. The six local rows cost one slot each. -/
def edgePairsWithPackingVisits (vertices : List V) (edges : List (V × V)) :
    List (Vertex V × Vertex V) × ℕ :=
  let localRows := flatMapWithPackingVisits localPairs vertices
  let between := edges.map (fun (u,v) => (exit u,entry v))
  ((.source,.sink)::(localRows.1++between),
    localRows.2+6*vertices.length+(2*edges.length+2)+(2*localRows.1.length+2)+1)

omit [DecidableEq V] in
theorem edgePairsWithPackingVisits_spec (vertices : List V) (edges : List (V × V)) :
    (edgePairsWithPackingVisits vertices edges).1 = edgePairs vertices edges ∧
      (edgePairsWithPackingVisits vertices edges).2 = 32*vertices.length+2*edges.length+7 := by
  have hLocal : (vertices.flatMap localPairs).length = 6*vertices.length := by
    have hSize := edgePairs_length vertices []
    simp only [edgePairs,List.map_nil,List.append_nil,List.length_cons,List.length_nil,zero_add] at hSize
    omega
  have hs := flatMapWithPackingVisits_spec localPairs vertices
  simp only [edgePairsWithPackingVisits,edgePairs,hs.1,hs.2,hLocal,true_and]
  omega

def arcsWithPackingVisits (cap : ℕ) (vertices : List V) (edges : List (V × V)) :
    List (Arc V) × ℕ :=
  let pairs := edgePairsWithPackingVisits vertices edges
  (pairs.1.map (toArc cap),pairs.2+2*pairs.1.length+2)

theorem arcsWithPackingVisits_spec (cap : ℕ) (vertices : List V) (edges : List (V × V)) :
    (arcsWithPackingVisits cap vertices edges).1 = arcs cap vertices edges ∧
      (arcsWithPackingVisits cap vertices edges).2 = 44*vertices.length+4*edges.length+11 := by
  have hs := edgePairsWithPackingVisits_spec vertices edges
  simp only [arcsWithPackingVisits,arcs,hs.1,hs.2,edgePairs_length,true_and]
  omega

/-- Generate the exact split arc list together with the compact vertex
enumeration that each packed request uses. -/
def packedArcsWithPackingVisits {n : ℕ} (cap : ℕ) (edges : List (Fin n × Fin n)) :
    List (Arc (Fin n)) × ℕ :=
  let built := arcsWithPackingVisits cap (List.finRange n) edges
  (built.1,built.2+n+1)

theorem packedArcsWithPackingVisits_spec {n : ℕ} (cap : ℕ) (edges : List (Fin n × Fin n)) :
    (packedArcsWithPackingVisits cap edges).1 = arcs cap (List.finRange n) edges ∧
      (packedArcsWithPackingVisits cap edges).2 = 45*n+4*edges.length+12 := by
  have h := arcsWithPackingVisits_spec cap (List.finRange n) edges
  simp only [packedArcsWithPackingVisits,h.1,h.2,List.length_finRange,true_and]
  omega

end GreedyShortcuts.ChainCoverFlow
