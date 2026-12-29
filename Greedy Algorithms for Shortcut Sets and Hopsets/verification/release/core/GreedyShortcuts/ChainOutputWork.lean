import GreedyShortcuts.PathDedupWork

/-! The counted path preprocessing can be relabelled along supplied disjoint
chains. Its output list contains each legal edge once. The bound includes
one charge for each supplied chain header. -/
namespace GreedyShortcuts.PathOutput

open Finset PathFour ChainUnion DirectedPaths
open LinearDistancePreservers.ConsistentTiebreaking

private theorem distinct_bounds (m : ℕ) {e : ℕ × ℕ} (he : e ∈ distinctOutput m) :
    e.1 < e.2 ∧ e.2 < m := by
  apply generate_forward m
  apply List.mem_toFinset.mp
  rw [← (distinctOutput_spec m).2]
  exact List.mem_toFinset.mpr he

private def indexPair (m : ℕ) (e : ℕ × ℕ) (h : e.1 < e.2 ∧ e.2 < m) : Fin m × Fin m :=
  (⟨e.1,h.1.trans h.2⟩,⟨e.2,h.2⟩)

def indexedOutput (m : ℕ) : List (Fin m × Fin m) :=
  (distinctOutput m).pmap (indexPair m) (fun _ h => distinct_bounds m h)

theorem indexedOutput_length (m : ℕ) : (indexedOutput m).length = (distinctOutput m).length :=
  List.length_pmap

theorem indexedOutput_nodup (m : ℕ) : (indexedOutput m).Nodup := by
  apply List.Nodup.pmap _ (distinctOutput_spec m).1
  intro e _ f _ he
  exact Prod.ext (congrArg (fun p : Fin m × Fin m => p.1.val) he)
    (congrArg (fun p : Fin m × Fin m => p.2.val) he)

theorem indexedOutput_mem (m : ℕ) (e : Fin m × Fin m) :
    e ∈ indexedOutput m ↔ (e.1.val,e.2.val) ∈ (generate m).output.toFinset := by
  unfold indexedOutput
  rw [List.mem_pmap,← (distinctOutput_spec m).2,List.mem_toFinset]
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact hq
  · intro he
    refine ⟨(e.1.val,e.2.val),he,?_⟩
    exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)

theorem indexedOutput_card (m : ℕ) :
    (indexedOutput m).toFinset.card ≤ (1140*(height m+1))*m := by
  rw [List.toFinset_card_of_nodup (indexedOutput_nodup m),indexedOutput_length,
    ← List.toFinset_card_of_nodup (distinctOutput_spec m).1,(distinctOutput_spec m).2]
  by_cases hm : m=0
  · simp [hm,generate]
  · have hs := generate_size m
    have hm' : 1 ≤ m := by omega
    have hp : 1 ≤ m*(height m+1) := hm'.trans (by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left m (Nat.succ_pos (height m)))
    nlinarith

def countedWitness (m : ℕ) : PathWitness m (1140*(height m+1)) where
  edges := (indexedOutput m).toFinset
  forward := by
    intro e he
    have hp := (indexedOutput_mem m _).mp (List.mem_toFinset.mp he)
    exact (generate_forward m (List.mem_toFinset.mp hp)).1
  card_le := indexedOutput_card m
  short := by
    intro i j hij
    obtain ⟨p,hp,hp4⟩ := four_hop_path m i j hij
    refine ⟨p,allowed_mono ?_ hp,hp4⟩
    intro u v huv
    exact List.mem_toFinset.mpr ((indexedOutput_mem m _).mpr huv)

section Chains
variable {V : Type*} [Fintype V] [DecidableEq V] {G : V → V → Prop}

def mappedOutput (C : Chain G) : List (V × V) :=
  (indexedOutput C.length).map (fun e => (C.node e.1,C.node e.2))

omit [Fintype V] [DecidableEq V] in
theorem mappedOutput_length (C : Chain G) :
    (mappedOutput C).length = (distinctOutput C.length).length := by
  rw [mappedOutput,List.length_map,indexedOutput_length]

omit [Fintype V] [DecidableEq V] in
theorem mappedOutput_nodup (C : Chain G) : (mappedOutput C).Nodup :=
  (indexedOutput_nodup C.length).map (fun _ _ h =>
    Prod.ext (C.injective (congrArg Prod.fst h)) (C.injective (congrArg Prod.snd h)))

omit [Fintype V] in
theorem mappedOutput_eq (C : Chain G) :
    (mappedOutput C).toFinset = mappedEdges C (countedWitness C.length) := by
  ext e
  simp only [mappedOutput,List.mem_toFinset,List.mem_map,mappedEdges,DirectedMap.edges,
    Finset.mem_image,countedWitness]

omit [Fintype V] in
private theorem mappedOutput_support (C : Chain G) {e : V × V} (h : e ∈ mappedOutput C) :
    e.1 ∈ C.support := by
  obtain ⟨ij,_,rfl⟩ := List.mem_map.mp h
  exact Finset.mem_image.mpr ⟨ij.1,Finset.mem_univ _,rfl⟩

/-- The union is listed by chain. Disjointness of the supplied chains will
make the concatenated list duplicate-free. -/
def chainOutput : List (Chain G) → List (V × V)
  | [] => []
  | C::cs => mappedOutput C ++ chainOutput cs

/-- Count the local path generator and removal of duplicate records, two
bounded lookups per relabelled edge, and the copy of that chain's prefix
in the concatenation. Each chain header costs a constant. -/
def chainWork : List (Chain G) → ℕ
  | [] => 1
  | C::cs => 32+distinctWork C.length+16*(mappedOutput C).length+chainWork cs

omit [Fintype V] [DecidableEq V] in
theorem chainOutput_mem (cs : List (Chain G)) (e : V × V) :
    e ∈ chainOutput cs ↔ ∃ C ∈ cs,e ∈ mappedOutput C := by
  induction cs with
  | nil => simp [chainOutput]
  | cons C cs ih =>
    simp only [chainOutput,List.mem_append,ih,List.mem_cons]
    constructor
    · rintro (h | ⟨D,hD,h⟩)
      · exact ⟨C,Or.inl rfl,h⟩
      · exact ⟨D,Or.inr hD,h⟩
    · rintro ⟨D,rfl | hD,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨D,hD,h⟩

omit [Fintype V] in
theorem chainOutput_nodup (cs : List (Chain G))
    (hc : cs.Pairwise (fun C D => Disjoint C.support D.support)) : (chainOutput cs).Nodup := by
  induction cs with
  | nil => simp [chainOutput]
  | cons C cs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hc
    apply List.nodup_append.mpr
    refine ⟨mappedOutput_nodup C,ih htail,?_⟩
    intro e he e' he' h
    subst e'
    obtain ⟨D,hD,heD⟩ := (chainOutput_mem cs e).mp he'
    exact (Finset.disjoint_left.mp (hhead D hD)) (mappedOutput_support C he) (mappedOutput_support D heD)

theorem chainOutput_correct (cs : List (Chain G)) :
    (chainOutput cs).toFinset ⊆ candidates G ∧
      ∀ C ∈ cs, ∀ i j : Fin C.length, i ≤ j →
        hopDist (augment G (chainOutput cs).toFinset) (C.node i) (C.node j) ≤ 4 := by
  have sub (C : Chain G) (hc : C ∈ cs) :
      mappedEdges C (countedWitness C.length) ⊆ (chainOutput cs).toFinset := by
    intro e he
    rw [← mappedOutput_eq] at he
    exact List.mem_toFinset.mpr ((chainOutput_mem cs e).mpr ⟨C,hc,List.mem_toFinset.mp he⟩)
  constructor
  · intro e he
    obtain ⟨C,_,he⟩ := (chainOutput_mem cs e).mp (List.mem_toFinset.mp he)
    exact mappedEdges_subset C (countedWitness _) (mappedOutput_eq C ▸ (List.mem_toFinset.mpr he))
  · intro C hc i j hij
    have hr : Reachable G (C.node i) (C.node j) := by
      rcases hij.lt_or_eq with h | rfl
      · exact C.forward _ _ h
      · exact reachable_refl _ _
    exact (hopDist_augment_antitone G (sub C hc) hr).trans (mappedEdges_hop C (countedWitness _) i j hij)

theorem chainOutput_reachable_iff (cs : List (Chain G)) (u v : V) :
    Reachable (augment G (chainOutput cs).toFinset) u v ↔ Reachable G u v :=
  reachable_augment_iff _ _ (chainOutput_correct cs).1 u v

private def coveredList : List (Chain G) → Finset V
  | [] => ∅
  | C::cs => C.support ∪ coveredList cs

omit [Fintype V] in
private theorem coveredList_mem (cs : List (Chain G)) (v : V) :
    v ∈ coveredList cs ↔ ∃ C ∈ cs,v ∈ C.support := by
  induction cs with
  | nil => simp [coveredList]
  | cons C cs ih =>
    simp only [coveredList,Finset.mem_union,ih,List.mem_cons]
    aesop

private theorem coveredList_card (cs : List (Chain G))
    (hc : cs.Pairwise (fun C D => Disjoint C.support D.support)) :
    (coveredList cs).card = (cs.map Chain.length).sum := by
  induction cs with
  | nil => simp [coveredList]
  | cons C cs ih =>
    obtain ⟨hC,hrest⟩ := List.pairwise_cons.mp hc
    have hd : Disjoint C.support (coveredList cs) := by
      apply Finset.disjoint_left.mpr
      intro v hv hv'
      obtain ⟨D,hD,hvD⟩ := (coveredList_mem cs v).mp hv'
      exact (Finset.disjoint_left.mp (hC D hD)) hv hvD
    rw [coveredList,card_union_of_disjoint hd,Chain.support_card,ih hrest,List.map_cons,List.sum_cons]

theorem chainOutput_size (cs : List (Chain G))
    (hc : cs.Pairwise (fun C D => Disjoint C.support D.support)) :
    (chainOutput cs).toFinset.card ≤ 1140*(height (Fintype.card V)+1)*Fintype.card V := by
  let K := 1140*(height (Fintype.card V)+1)
  rw [List.toFinset_card_of_nodup (chainOutput_nodup cs hc)]
  have hbound : ∀ cs : List (Chain G), (chainOutput cs).length ≤ K*(cs.map Chain.length).sum := by
    intro cs
    induction cs with
    | nil => simp [chainOutput]
    | cons C cs ih =>
      have hp : (mappedOutput C).length ≤ 1140*(height C.length+1)*C.length := by
        rw [mappedOutput_length,← indexedOutput_length C.length,
          ← List.toFinset_card_of_nodup (indexedOutput_nodup C.length)]
        exact indexedOutput_card C.length
      have hh : height C.length ≤ height (Fintype.card V) :=
        height_min (C.length_le.trans (height_spec _))
      have hp' : (mappedOutput C).length ≤ K*C.length := hp.trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ hh)))
      simpa only [chainOutput,List.length_append,List.map_cons,List.sum_cons,Nat.mul_add] using
        Nat.add_le_add hp' ih
  exact (hbound cs).trans (Nat.mul_le_mul_left _ (coveredList_card cs hc ▸ Finset.card_le_univ _))

omit [Fintype V] in
theorem chainWork_output_linear (cs : List (Chain G))
    (hc : cs.Pairwise (fun C D => Disjoint C.support D.support)) :
    chainWork cs ≤ 1+80100*cs.length+341000*(chainOutput cs).toFinset.card := by
  rw [List.toFinset_card_of_nodup (chainOutput_nodup cs hc)]
  clear hc
  induction cs with
  | nil => simp [chainWork,chainOutput]
  | cons C cs ih =>
    have hw := (distinctWork_spec C.length).2
    rw [← mappedOutput_length C] at hw
    simp only [chainWork,chainOutput,List.length_append,List.length_cons]
    omega

omit [Fintype V] in
/-- When nontrivial chains are supplied directly, each header is already
paid for by at least one edge in the distinct output. -/
theorem chainWork_nontrivial (cs : List (Chain G))
    (hc : cs.Pairwise (fun C D => Disjoint C.support D.support))
    (hlength : ∀ C ∈ cs, 2 ≤ C.length) :
    chainWork cs ≤ 1+421100*(chainOutput cs).toFinset.card := by
  have hheaders : cs.length ≤ (chainOutput cs).toFinset.card := by
    rw [List.toFinset_card_of_nodup (chainOutput_nodup cs hc)]
    clear hc
    induction cs with
    | nil => simp [chainOutput]
    | cons C cs ih =>
      have hcard := generate_card_lower C.length
      rw [← (distinctOutput_spec C.length).2,List.toFinset_card_of_nodup (distinctOutput_spec C.length).1,
        ← mappedOutput_length C] at hcard
      have hC := hlength C List.mem_cons_self
      have hcs := ih (fun C hC => hlength C (List.mem_cons_of_mem _ hC))
      simp only [List.length_cons,chainOutput,List.length_append]
      omega
  have hw := chainWork_output_linear cs hc
  omega

end Chains
end GreedyShortcuts.PathOutput
