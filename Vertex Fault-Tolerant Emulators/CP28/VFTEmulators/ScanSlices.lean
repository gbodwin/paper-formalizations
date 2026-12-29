import VFTEmulators.ScanLaw
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p d b : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

section
variable {V : Type} [DecidableEq V] [Fintype V] {k : ℕ}
def alter (t : Length.Tape V d k) (i : Fin k) (j : Length.Idx V i.val) (z : Fin (d^i.val)) :=
  Function.update t i (Function.update (t i) j z)
theorem countZero (hd : 0 < d) (i : Fin k) (j : Length.Idx V i.val)
    (P : Length.Tape V d k → Prop) (free : ∀ t z, P (alter t i j z) = P t) :
    d^i.val * cutCount (fun t => P t ∧ (t i j).val = 0) = cutCount P := by
  let zero : Fin (d^i.val) := ⟨0,pow_pos hd _⟩
  let A := fun a => univ.filter fun t => P t ∧ t i j = a
  have eq (a : Fin (d^i.val)) : (A a).card = (A zero).card := by
    apply card_bij' (fun t _ => alter t i j zero) (fun t _ => alter t i j a)
    · intro t h
      exact mem_filter.mpr ⟨mem_univ _,(free t _).symm ▸ (mem_filter.mp h).2.1,
        by simp [alter]⟩
    · intro t h
      exact mem_filter.mpr ⟨mem_univ _,(free t _).symm ▸ (mem_filter.mp h).2.1,
        by simp [alter]⟩
    · intro t h
      rw [← (mem_filter.mp h).2.2];simp [alter]
    intro t h
    rw [← (mem_filter.mp h).2.2];simp [alter]
  have count := sum_card_fiberwise_eq_card_filter (s := univ.filter P) (t := univ) (fun t => t i j)
  simp only [mem_univ,and_true,filter_filter] at count
  change ∑ a, (A a).card = cutCount P at count
  rw [sum_congr rfl (fun a _ => eq a),sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at count
  rw [← count]
  congr 1
  apply congrArg Finset.card
  ext t
  simp [A,zero,Fin.ext_iff]

omit [Fintype V] in
theorem unrelated (hd : 0 < d) (t : Length.Tape V d k) (i : Fin k)
    (j : Length.Idx V i.val) (z : Fin (d^i.val)) (e : Sym2 V) (l : List V)
    (ne : l ≠ j.2.toList) :
    Length.full hd (alter t i j z) e l = Length.full hd t e l := by
  unfold alter
  rw [Length.replace,Length.plug]
  split
  · rename_i h
    have diff : (e,(⟨l,h⟩ : List.Vector V (i.val+2))) ≠ j :=
      fun eq => ne (congrArg (fun y => y.2.val) eq)
    erw [Function.update_of_ne diff]
    exact Fin.ext (Length.readCoin hd t i e ⟨l,h⟩).symm
  rfl
end

end
end VFTEmulators.Gadget
