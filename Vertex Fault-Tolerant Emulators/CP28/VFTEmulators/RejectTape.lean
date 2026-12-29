import VFTEmulators.RejectMiss
namespace VFTEmulators.Reject
open Finset VFTEmulators.Inter Chrono FilterFan
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] {S : Graph V}
  {d f τ : ℕ} {x y u v z : V}

open Gadget
variable [Fintype V]
def actual (hd : 0 < d) (r : Sym2 V → ℕ) (t : Length.Tape V d 3) :=
  winsAt r (Length.full hd t)

theorem slice (hd : 0 < d) (r : Sym2 V → ℕ) (i : Coin V) (P : Length.Tape V d 3 → Prop)
    (free : ∀ t s, (∀ j, j ≠ i → (actual hd r t j ↔ actual hd r s j)) → P t = P s) :
    d^(depth i).val * cutCount (fun t => P t ∧ actual hd r t i) = cutCount P := by
  let j : Length.Idx V (depth i).val := (lastOf r i,⟨word i,width i⟩)
  have agreeP : ∀ t z, P (alter t (depth i) j z) = P t := by
    intro t z
    apply free
    intro q ne
    dsimp only [actual,winsAt]
    rw [unrelated hd t (depth i) j z _ _ (fun eq => ne (wordInj eq))]
  have agreeQ : (fun t => P t ∧ actual hd r t i) = fun t => P t ∧ (t (depth i) j).val = 0 := by
    funext t;unfold actual winsAt
    rw [show (Length.full hd t (lastOf r i) (word i)).val = (t (depth i) j).val from
      Length.readCoin hd t _ _ j.2]
  rw [agreeQ,countZero hd _ _ P agreeP]

def off (hd : 0 < d) (r : Sym2 V → ℕ) (Q : Finset (Coin V)) :=
  cutCount (pattern (actual hd r) Q ∅)

theorem multiply (hd : 0 < d) (r : Sym2 V → ℕ) (Q B : Finset (Coin V))
    {n : ℕ} (dis : Disjoint Q B) (rate : ∀ i ∈ Q, d^(depth i).val = n) :
    n^Q.card * off hd r (Q ∪ B) = (n-1)^Q.card * off hd r B := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert i Q m ih =>
    have law := slice hd r i (pattern (actual hd r) (Q ∪ B) ∅) (by
      intro a b e
      unfold pattern
      have new : i ∉ Q ∪ B := by
        simp [m,disjoint_left.mp dis (mem_insert_self ..)]
      exact propext (forall_congr' fun j => forall_congr' fun g =>
        by rw [e j (fun eq => new (eq ▸ g))]))
    rw [rate i (mem_insert_self ..)] at law
    have z : n*off hd r (insert i (Q ∪ B)) = (n-1)*off hd r (Q ∪ B) := by
      have eq : pattern (actual hd r) (insert i (Q ∪ B)) ∅ =
          fun t => pattern (actual hd r) (Q ∪ B) ∅ t ∧ ¬actual hd r t i := by
        funext t;simp [pattern,and_comm]
      unfold off
      rw [eq,Nat.sub_mul,one_mul]
      have split := congrArg (n * ·) (splitCount (pattern (actual hd r) (Q ∪ B) ∅) (fun t => actual hd r t i))
      rw [mul_add] at split
      omega
    have h := ih (dis.mono_left (subset_insert ..)) (fun j hj => rate j (mem_insert_of_mem hj))
    rw [insert_union,card_insert_of_notMem m,pow_succ,mul_assoc,z,← mul_assoc,mul_comm _ (n-1),
      mul_assoc,h,pow_succ',mul_assoc]

end
end VFTEmulators.Reject
