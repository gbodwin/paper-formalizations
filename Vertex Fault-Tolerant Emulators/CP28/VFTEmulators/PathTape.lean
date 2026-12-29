import VFTEmulators.LocalTail
namespace VFTEmulators.Length
open Live Finset
open scoped ENNReal Classical
noncomputable section
variable {V : Type} {d k : ℕ}
abbrev Tape (V : Type) (d k : ℕ) := (j : Fin k) → Slice V d j.val

def full (hd : 0 < d) (t : Tape V d k) : PathCoins V d :=
  fun e p => if h : 2 ≤ p.length ∧ p.length-2 < k then
    t ⟨p.length-2,h.2⟩ (e,⟨p,by dsimp;omega⟩)
    else ⟨0,pow_pos hd _⟩

theorem readCoin (hd : 0 < d) (t : Tape V d k) (i : Fin k)
    (e : Sym2 V) (p : List.Vector V (i.val+2)) :
    (full hd t e p.toList).val = (t i (e,p)).val := by
  have m := p.toList_length
  unfold full
  rw [dite_eq_left (show 2 ≤ p.toList.length ∧ p.toList.length-2 < k by omega)]
  have aux (j : Fin k) (eq : j.val = i.val) (h : p.toList.length = j.val+2) :
      (t j (e,⟨p.toList,h⟩)).val = (t i (e,p)).val := by
    cases Fin.ext eq
    rfl
  exact aux _ (by simp) _

theorem replace (hd : 0 < d) (t : Tape V d k) (i : Fin k) (a : Slice V d i.val) :
    full hd (Function.update t i a) = plug (full hd t) a := by
  funext e p
  by_cases h : p.length = i.val+2
  · apply Fin.ext
    rw [show (full hd (Function.update t i a) e p).val =
        (Function.update t i a i (e,⟨p,h⟩)).val from
      readCoin hd (Function.update t i a) i e ⟨p,h⟩,Function.update_self]
    unfold plug
    rw [dite_eq_left h]
    rfl
  unfold plug
  rw [dite_eq_right h]
  unfold full
  split
  · rename_i H
    have ne : (⟨p.length-2,H.2⟩ : Fin k) ≠ i := by
      intro eq
      have v := congrArg Fin.val eq
      dsimp at v
      omega
    rw [Function.update_of_ne ne]
  rfl

theorem restore (hd : 0 < d) (t : Tape V d k) (i : Fin k) :
    plug (full hd t) (t i) = full hd t := by
  rw [← replace hd t i,Function.update_eq_self]

variable [DecidableEq V] [Fintype V]
theorem integrateSlice (hd : 0 < d) (i : Fin k) (bad : Finset (Tape V d k)) {x y : ℕ}
    (bound : ∀ t, x*(univ.filter (fun a => Function.update t i a ∈ bad)).card ≤
        y*Fintype.card (Slice V d i.val)) :
    x*bad.card ≤ y*Fintype.card (Tape V d k) := by
  let swap := fun p : Tape V d k × Slice V d i.val => (Function.update p.1 i p.2,p.1 i)
  have inv : Function.Involutive swap := by intro p; simp [swap]
  have eq := Equiv.sum_comp (Equiv.ofBijective swap inv.bijective)
    (fun p : Tape V d k × Slice V d i.val => if p.1 ∈ bad then (1:ℕ) else 0)
  change ∑ p : Tape V d k × Slice V d i.val, (if Function.update p.1 i p.2 ∈ bad then (1:ℕ) else 0) = _ at eq
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  simp only [sum_boole,Nat.cast_id] at eq
  have e := sum_le_sum (s := univ) (fun t _ => bound t)
  rw [← mul_sum,eq,sum_const,card_univ,smul_eq_mul] at e
  have same (t : Tape V d k) :
      (univ.filter fun _ : Slice V d i.val => t ∈ bad).card =
        Fintype.card (Slice V d i.val)*(if t ∈ bad then 1 else 0) := by
    by_cases h : t ∈ bad <;> simp [h]
  simp_rw [same] at e
  rw [← mul_sum,sum_boole,Nat.cast_id,filter_mem_eq_inter,univ_inter] at e
  have p : 0 < Fintype.card (Slice V d i.val) :=
    Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0,pow_pos hd _⟩⟩
  apply Nat.le_of_mul_le_mul_left _ p
  convert e using 1 <;> ring
end
end VFTEmulators.Length
