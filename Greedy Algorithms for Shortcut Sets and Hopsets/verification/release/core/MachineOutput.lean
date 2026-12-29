import FamilyCost
namespace ShortcutRAM.Fast
open GreedyShortcuts Pre Cache E Cmd Queue ShortcutRAM.Dense
variable {c : Config} {m t u : Mem} {d i j k a l b : ℕ} {xs ys : List Pair} {x : Pair}

open PathBlocks PathFour
open PathOutput (count_le_size)

open ChainUnion ChainNormalization DirectedPaths
open LinearDistancePreservers.ConsistentTiebreaking
variable {G : Fin c.n → Fin c.n → Prop} {C : Fin l → Chain G}

theorem encode_iff (P : Encodes m C) (u v : Fin c.n) :
    (∃ d < slots m c, oneRow m c d u v) ↔ (u,v) ∈ output C := by
  rw [P.count]
  have le (d : Fin l) : (C d).length ≤ c.n := by simpa using (C d).length_le
  constructor
  · rintro ⟨a,ha,i,j,he,hi,hj⟩
    let d : Fin l := ⟨a,ha⟩
    rw [P.lengths d] at he
    have h := PathOutput.generate_forward _ ((Queue.emits_iff _ _ (le d) _).mp he)
    let x : Fin (C d).length := ⟨i,h.1.trans h.2⟩
    let y : Fin (C d).length := ⟨j,h.2⟩
    have eq : ((C d).node x,(C d).node y) = (u,v) :=
      Prod.ext (Fin.ext ((P.cells d x).symm.trans hi)) (Fin.ext ((P.cells d y).symm.trans hj))
    exact Finset.mem_biUnion.mpr ⟨d,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨(x,y),(witness_exact _ _ (le d) x y).mpr he,eq⟩⟩
  intro h
  obtain ⟨d,_,he⟩ := Finset.mem_biUnion.mp h
  obtain ⟨⟨x,y⟩,hxy,eq⟩ := Finset.mem_image.mp he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  refine ⟨d.val,d.isLt,x.val,y.val,?_,P.cells d x,P.cells d y⟩
  rw [P.lengths d]
  exact (witness_exact _ _ (le d) x y).mp hxy

theorem super_shortcuts (P : Encodes m C) (hl : l ≤ c.n)
    (empty : ∀ u v : Fin c.n, ¬ selectedAt c m u v)
    (dis : Pairwise (fun i j => Disjoint (C i).support (C j).support)) :
    (∀ u v : Fin c.n, selectedAt c (act c scan m) u v ↔ (u,v) ∈ output C) ∧
    time c scan m ≤ 1000000011*(1+l+(output C).card) ∧
    output C ⊆ candidates G ∧ (output C).card ≤ rate c.n*c.n ∧
    ∀ d (i j : Fin (C d).length), i ≤ j →
      hopDist (DirectedPaths.augment G (output C)) ((C d).node i) ((C d).node j) ≤ 4 := by
  obtain ⟨h,cost⟩ := scan_exact (P.range hl) empty
  refine ⟨fun u v => (h u v).trans (encode_iff P u v),?_,union_subset C _,?_,?_⟩
  · rw [← output_card P dis,P.count] at cost;exact cost
  · simpa [output] using union_card_le C dis (fun d => witnessFor (C d))
  intro d i j hij
  have hr : Reachable G ((C d).node i) ((C d).node j) := by
    rcases hij.lt_or_eq with h | rfl
    · exact (C d).forward i j h
    exact reachable_refl _ _
  exact (hopDist_augment_antitone G (local_subset C (fun d => witnessFor (C d)) d) hr).trans
    (mappedEdges_hop (C d) _ i j hij)

theorem nontrivial_cost (P : Encodes m C)
    (empty : ∀ u v : Fin c.n, ¬ selectedAt c m u v)
    (dis : Pairwise (fun i j => Disjoint (C i).support (C j).support))
    (long : ∀ d, 2 ≤ (C d).length) :
    time c scan m ≤ 2000000022*(1+(output C).card) := by
  have hl : l ≤ c.n := by
    have h := disjoint_length_sum C dis
    rw [Fintype.card_fin] at h
    have hi := Finset.sum_le_sum (s:=Finset.univ) (fun d _ =>
      show 1 ≤ (C d).length from le_trans (by decide) (long d))
    simpa using hi.trans h
  have h := (super_shortcuts P hl empty dis).2.1
  have lo : l ≤ (output C).card := by
    rw [output_card P dis,P.count,←Fin.sum_univ_eq_sum_range]
    have ok (d : Fin l) : 1 ≤ nEdges (rowLength m c d.val) := by
      rw [P.lengths d];exact le_trans (by have := long d;omega) (PathOutput.generate_card_lower _)
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun d _ => ok d)
  omega

end ShortcutRAM.Fast
