import VFTEmulators.RejectTape
namespace VFTEmulators.Reject
open Finset VFTEmulators.Inter Chrono FilterFan
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] {S : Graph V}
  {d f τ : ℕ} {x y u v z : V}

open Gadget
variable [Fintype V] (hd : 0 < d) (r : Sym2 V → ℕ)
theorem fraction (Q B : Finset (Coin V)) {n : ℕ} (hn : 2 ≤ n)
    (dis : Disjoint Q B) (size : Q.card = 2*n) (rate : ∀ i ∈ Q, d^(depth i).val = n) :
    off hd r B ≤ 64 * off hd r (Q ∪ B) := by
  have bound := multiply hd r Q B dis rate
  rw [size] at bound
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (by omega : 0 < n-1) _ : 0 < (n-1)^(2*n))
  calc
    _ = n^(2*n) * off hd r (Q ∪ B) := bound.symm
    _ ≤ (64*(n-1)^(2*n))*off hd r (Q ∪ B) := Nat.mul_le_mul_right _ (constant hn)
    _ = _ := by ring

theorem mass (Q B : Finset (Coin V)) (two : 2 ≤ d)
    (dis : Disjoint Q B) (qs : Q.card = 2*d) (bs : B.card = 2*d^2)
    (qa : ∀ i ∈ Q, depth i = 1) (ba : ∀ i ∈ B, depth i = 2) :
    Fintype.card (Length.Tape V d 3) ≤ 4096 * off hd r (Q ∪ B) := by
  have x := fraction hd r Q B two dis qs (by intro i h;rw [qa i h];simp)
  have y := fraction hd r B ∅ (by nlinarith : 2 ≤ d^2) (by simp) bs
    (by intro i h;rw [ba i h];rfl)
  rw [union_empty] at y
  have z : off hd r ∅ = Fintype.card (Length.Tape V d 3) := by
    unfold off cutCount
    rw [filter_true_of_mem (by intro t _ i h; simp at h),card_univ]
  omega

theorem lower (Q B : Finset (Coin V)) (two : 2 ≤ d)
    (dis : Disjoint Q B) (qs : Q.card = 2*d) (bs : B.card = 2*d^2)
    (qa : ∀ i ∈ Q, depth i = 1) (ba : ∀ i ∈ B, depth i = 2)
    (risk : Finset (Length.Tape V d 3)) (small : 8192*risk.card ≤ Fintype.card (Length.Tape V d 3))
    (P : Length.Tape V d 3 → Prop)
    (safe : ∀ t ∉ risk, (∀ i ∈ Q ∪ B, ¬actual hd r t i) → P t) :
    Fintype.card (Length.Tape V d 3) ≤ 8192 * cutCount P := by
  have x := mass hd r Q B two dis qs bs qa ba
  have sub : univ.filter (pattern (actual hd r) (Q ∪ B) ∅) ⊆ risk ∪ univ.filter P := by
    intro t h
    by_cases b : t ∈ risk
    · exact mem_union_left _ b
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,safe t b fun i hi yes =>
      notMem_empty i (((mem_filter.mp h).2 i hi).mp yes)⟩)
  have y : off hd r (Q ∪ B) ≤ risk.card + cutCount P :=
    (card_le_card sub).trans (card_union_le ..)
  omega

end
end VFTEmulators.Reject
