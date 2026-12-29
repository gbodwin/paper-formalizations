import VFTEmulators.ScanSlices
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p d b : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

def depth {V : Type} (q : Coin V) : Fin 3 := if q.2.2.2.isSome then 2 else 1
theorem width {V : Type} (q : Coin V) : (word q).length = (depth q).val+2 := by
  obtain ⟨_,_,_,_|_⟩ := q <;> rfl
theorem rate {V : Type} (q : Coin V) (s : ℕ) :
    s^84 = slots s q * (s^42)^(depth q).val := by
  obtain ⟨_,_,_,_|_⟩ := q
  · change _ = s^42*(s^42)^1;ring
  change _ = s^0*(s^42)^2;ring
theorem productLaw {V : Type} [DecidableEq V] [Fintype V] {s : ℕ} (hd : 0 < s^42)
    (r : Sym2 V → ℕ) :
    trialLaw (s^84) (slots s) (fun t : Length.Tape V (s^42) 3 => winsAt r (Length.full hd t)) := by
  intro i P free
  let j : Length.Idx V (depth i).val := (lastOf r i,⟨word i,width i⟩)
  have agreeP : ∀ t z, P (alter t (depth i) j z) = P t := by
    intro t z
    apply free
    intro q ne
    dsimp only [winsAt]
    rw [unrelated hd t (depth i) j z _ _ (fun eq => ne (wordInj eq))]
  have agreeQ : (fun t : Length.Tape V (s^42) 3 => P t ∧ winsAt r (Length.full hd t) i) =
      fun t => P t ∧ (t (depth i) j).val = 0 := by
    funext t;unfold winsAt
    rw [show (Length.full hd t (lastOf r i) (word i)).val = (t (depth i) j).val from
      Length.readCoin hd t _ _ j.2]
  rw [agreeQ,rate i,mul_assoc,countZero hd _ _ P agreeP]

theorem slotLaw {I : Type} [Fintype I] {D : ℕ} (a : I → ℕ) (le : ∀ q, a q ≤ D) :
    trialLaw D a (fun z : FilterFan.Tape I D => fun i => FilterFan.wins a i z) := by
  intro i P free
  have eq : ∀ x y, (∀ j, j ≠ i → x j = y j) → P x = P y := by
    intro x y h
    exact free x y fun j ne => by dsimp only [FilterFan.wins];rw [h j ne]
  have t := FilterFan.sliceCount P i eq _ (le i)
  unfold cutCount
  convert t using 2
  apply congrArg Finset.card
  ext;simp [FilterFan.wins]

end
end VFTEmulators.Gadget
