import ScanMeter
namespace ShortcutRAM.Fast
open GreedyShortcuts Pre Cache E Cmd Queue ShortcutRAM.Dense
variable {c : Config} {m t u : Mem} {d i j k a l b : ℕ} {xs ys : List Pair} {x : Pair}

open PathBlocks PathFour
open PathOutput (count_le_size)

open ChainUnion ChainNormalization DirectedPaths
open LinearDistancePreservers.ConsistentTiebreaking
variable {G : Fin c.n → Fin c.n → Prop} {C : Fin l → Chain G}

structure Encodes (m : Mem) (C : Fin l → Chain G) : Prop where
  count : slots m c = l
  lengths : ∀ d : Fin l, rowLength m c d.val = (C d).length
  cells : ∀ d : Fin l, ∀ j : Fin (C d).length, item m c d.val j.val = ((C d).node j).val

theorem Encodes.range (P : Encodes m C) (hl : l ≤ c.n) : RangeOK m c := by
  refine ⟨P.count.le.trans hl,?_,?_⟩
  · intro d hd
    rw [P.count] at hd
    rw [P.lengths ⟨d,hd⟩]
    simpa using (C ⟨d,hd⟩).length_le
  intro d hd i hi
  rw [P.count] at hd
  rw [P.lengths ⟨d,hd⟩] at hi
  rw [P.cells ⟨d,hd⟩ ⟨i,hi⟩];exact Fin.isLt _

noncomputable def witnessFor (D : Chain G) :=
  pathWitness c.n D.length (by simpa using D.length_le)

noncomputable def output (C : Fin l → Chain G) :=
  unionEdges C (fun d => witnessFor (C d))

theorem row_card (D : Chain G) :
    (mappedEdges D (witnessFor D)).card = nEdges D.length := by
  let E := (PathOutput.generate D.length).output.toFinset
  let f : Fin D.length × Fin D.length → Pair := fun e => (e.1.val,e.2.val)
  have inj : Function.Injective f := fun _ _ e =>
    Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e))
  have eq : (finEdges E D.length).image f = E := by
    ext e
    constructor
    · intro h
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hq).2
    intro h
    have p := PathOutput.generate_forward D.length (List.mem_toFinset.mp h)
    exact Finset.mem_image.mpr ⟨(⟨e.1,p.1.trans p.2⟩,⟨e.2,p.2⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  unfold mappedEdges DirectedMap.edges
  rw [Finset.card_image_of_injective _ (fun _ _ h =>
    Prod.ext (D.injective (congrArg Prod.fst h)) (D.injective (congrArg Prod.snd h)))]
  exact (Finset.card_image_of_injective _ inj).symm.trans (congrArg Finset.card eq)

theorem output_card (P : Encodes m C)
    (dis : Pairwise (fun i j => Disjoint (C i).support (C j).support)) :
    (output C).card = ∑ d ∈ Finset.range (slots m c),nEdges (rowLength m c d) := by
  unfold output unionEdges
  rw [Finset.card_biUnion,P.count,←Fin.sum_univ_eq_sum_range]
  · exact Finset.sum_congr rfl (fun d _ => (row_card (C d)).trans
      (congrArg nEdges (P.lengths d).symm))
  intro i _ j _ ne
  apply Finset.disjoint_left.mpr
  intro e hi hj
  have support (D : Chain G) (h : e ∈ mappedEdges D (witnessFor D)) : e.1 ∈ D.support := by
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨p.1,Finset.mem_univ _,rfl⟩
  exact Finset.disjoint_left.mp (dis ne) (support (C i) hi) (support (C j) hj)

end ShortcutRAM.Fast
