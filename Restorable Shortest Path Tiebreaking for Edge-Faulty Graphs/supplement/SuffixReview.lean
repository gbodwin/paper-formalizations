import RestorableShortestPaths.AppendixRank

/-! External consumer for the authorized reading of Lemma 38(2). -/
namespace SuffixReview
open RestorableShortestPaths RestorableShortestPaths.AppendixTree
variable {ds : List Nat} {d : Nat}

def leaves : (ds : List Nat) → List (Leaf ds)
  | [] => [.stop]
  | d::ds => (List.finRange d).flatMap fun k => (leaves ds).map (Leaf.branch k)

theorem covers (p : Leaf ds) : p ∈ leaves ds := by
  induction p with
  | stop => simp [leaves]
  | branch k p ih =>
    exact List.mem_flatMap.mpr ⟨k,List.mem_finRange _,List.mem_map.mpr ⟨p,ih,rfl⟩⟩

def suffix (j : Fin d) (q : Leaf ds) :=
  ((leaves ds).filter (fun p => decide (q.rank + 1 ≤ p.rank + 1))).map (Leaf.branch j) ++
    ((List.finRange d).filter fun k => decide (j.val + 1 < k.val + 1)).flatMap
      (fun k => (leaves ds).map (Leaf.branch k))

theorem in_suffix (j k : Fin d) (q p : Leaf ds) :
    Leaf.branch k p ∈ suffix j q ↔
      k.val + 1 > j.val + 1 ∨ (k.val + 1 = j.val + 1 ∧ p.rank + 1 ≥ q.rank + 1) := by
  simp only [suffix,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_filter,covers,
    List.mem_finRange,decide_eq_true_eq,Leaf.branch.injEq,true_and]
  simp only [exists_eq_right_right,exists_eq_right]
  omega

def failed (j : Fin d) (q : Leaf ds) : Route Node := (suffix j q).flatMap Leaf.faults

theorem labels_exact (j : Fin d) (q : Leaf ds) (e : Arc Node) :
    e ∈ failed j q ↔ ∃ k : Fin d, ∃ p : Leaf ds,
      (k.val + 1 > j.val + 1 ∨ (k.val + 1 = j.val + 1 ∧ p.rank + 1 ≥ q.rank + 1)) ∧
      e ∈ (Leaf.branch k p).faults := by
  rw [failed,List.mem_flatMap]
  constructor
  · rintro ⟨x,hx,he⟩
    cases x with
    | branch k p => exact ⟨k,p,(in_suffix j k q p).mp hx,he⟩
  · rintro ⟨k,p,h,he⟩
    exact ⟨_,(in_suffix j k q p).mpr h,he⟩

theorem admissible (j : Fin d) (q : Leaf ds) :
    ∀ p ∈ suffix j q, ¬ p.before (Leaf.branch j q) := by
  intro p hp
  cases p with
  | branch k p =>
    rw [in_suffix] at hp
    rw [Leaf.before,rank_before]
    omega

theorem valid (j : Fin d) (q : Leaf ds) : Valid (Comb.restricted (d::ds)) (failed j q) := by
  intro e he
  obtain ⟨p,_,h⟩ := List.mem_flatMap.mp he
  exact Comb.label_edges p _ h

/-- Collapse all repeated and oppositely presented failures to an undirected set. -/
def erase {V : Type} [DecidableEq V] (G : Graph V) (F : Route V) : Graph V where
  adj x y := G.adj x y ∧ s(x,y) ∉ (F.map undirected).toFinset
  symm h := ⟨G.symm h.1,by simpa only [Sym2.eq_swap] using h.2⟩
  loopless h := G.loopless h.1

theorem erase_eq {V : Type} [DecidableEq V] (G : Graph V) (F : Route V) :
    erase G F = G.without F := by
  ext x y
  change G.adj x y ∧ undirected (x,y) ∉ (F.map undirected).toFinset ↔ _
  rw [Graph.without_adj]
  apply and_congr_right'
  simp only [List.mem_toFinset,List.mem_map,not_exists,not_and]
  exact forall_congr' fun a => forall_congr' fun _ => not_congr (undirected_eq (a:=a) (b:=(x,y)))

theorem on_tree (j : Fin d) (q : Leaf ds) :
    let z := Leaf.branch j q
    let G := erase (Comb.restricted (d::ds)) (failed j q)
    Walk G [] z.word.reverse z.path ∧ Reach G [] z.word.reverse := by
  dsimp only
  rw [erase_eq]
  exact ⟨(Comb.lex_union _ _).mpr (admissible j q),
    (Comb.lex_reachable _ _).mpr (admissible j q)⟩

theorem on_finite_tree (j : Fin d) (q : Leaf ds) :
    let z := Leaf.branch j q
    let F := (failed j q).map (Comb.promote z)
    let G := erase (Comb.finite (d::ds)) F
    Valid (Comb.finite (d::ds)) F ∧
    Walk G (Comb.bound z []) (Comb.bound z z.word.reverse) (z.path.map (Comb.promote z)) ∧
    Reach G (Comb.bound z []) (Comb.bound z z.word.reverse) := by
  dsimp only
  rw [erase_eq]
  have h := Comb.physical_finite (Leaf.branch j q) (suffix j q)
  exact ⟨h.2.1,Comb.lift_walk _ (valid j q) ((Comb.lex_union _ _).mpr (admissible j q)),
    h.2.2.mpr (admissible j q)⟩

-- Fixed finite examples for the inclusive boundary and transitions between copies.
#guard (suffix (1 : Fin 3) (Leaf.branch (1 : Fin 3) .stop)).map Leaf.rank == [4,5,6,7,8]
#guard (suffix (1 : Fin 3) (Leaf.branch (2 : Fin 3) .stop)).map Leaf.rank == [5,6,7,8]
#guard (suffix (2 : Fin 3) (Leaf.branch (2 : Fin 3) .stop)).map Leaf.rank == [8]
#guard (suffix (0 : Fin 3) (Leaf.branch (0 : Fin 3) .stop)).map Leaf.rank == List.range 9

#check Comb.lex_reachable
#check Comb.physical_finite
#print axioms Comb.lex_reachable
#print axioms Comb.physical_finite
#print axioms in_suffix
#print axioms labels_exact
#print axioms on_tree
#print axioms on_finite_tree
end SuffixReview
