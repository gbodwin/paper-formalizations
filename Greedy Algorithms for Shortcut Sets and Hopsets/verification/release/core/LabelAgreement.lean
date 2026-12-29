import ColorWitness
import GreedyShortcuts.ChainFirst

namespace ShortcutRAM.Pre
open GreedyShortcuts ChainFirst ChainUnion
variable {c : Config} {l : ℕ} {G' : Fin c.n → Fin c.n → Prop}

/-- Use with Packed.ranges, Packed.count, Packed.lens, Packed.items, T.disjoint.
The color encoding is zero for an uncovered vertex and one plus the chain index otherwise. -/
theorem label_agreement (h : Room c) (R : RangeOK c)
    (C : Fin l → Chain G')
    (disjoint : Pairwise (fun i j => Disjoint (C i).support (C j).support))
    (count : slots c = l) (lens : ∀ d : Fin l, size c d.val = (C d).length)
    (items : ∀ d : Fin l, ∀ j : Fin (C d).length, item c d.val j.val = ((C d).node j).val)
    (v : Fin c.n) :
    word c (rd (start c) 10 v.val) = (match label C v with
      | none => 0
      | some i => i.val+1) := by
  have p := color_witness h R v.val
  rw [count] at p
  rcases p with ⟨z,no⟩|⟨i,hi,col,j,hj,eq⟩
  · cases e : label C v with
    | none => exact z
    | some d =>
      obtain ⟨j,_,e'⟩ := Finset.mem_image.mp (mem_of_label C e)
      exact (no _ d.isLt j.val (by rw [lens];exact j.isLt)
        ((items d j).trans (congrArg Fin.val e'))).elim
  · let d : Fin l := ⟨i,hi⟩
    rw [lens d] at hj
    have mem : v ∈ (C d).support := Finset.mem_image.mpr
      ⟨⟨j,hj⟩,Finset.mem_univ _,Fin.ext ((items d ⟨j,hj⟩).symm.trans eq)⟩
    rw [label_of_mem C disjoint mem]
    exact col
end ShortcutRAM.Pre
