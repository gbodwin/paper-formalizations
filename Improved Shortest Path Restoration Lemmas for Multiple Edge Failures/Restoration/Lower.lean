import Restoration.Half

/-! Section 3. Half-arcs have length 2*span in the new graph.
Boundary indices need not be even. A cut within a protected
two-edge link is handled by the same induction as any other cut. -/

namespace Restoration
namespace Gadget
open Finset
variable {k r f t q : ℕ}

/-- Lemma 14 for every interval containing an entire half-arc. -/
theorem lemma14 {x y z : ℕ} (hz : z < 2*k) (hx : x ≤ z*(2*span r))
    (hy : (z+1)*(2*span r) ≤ y) (top : y ≤ (net k r).outer.n)
    (rep : (net k r).outer.Replacement t x y) : r ≤ t+1 := by
  obtain ⟨D, card, valid⟩ := rep
  have eq : (z+1)*(2*span r) = z*(2*span r)+2*span r := by
    rw [Nat.add_mul, Nat.one_mul]
  have hv := valid.sub hx (by omega : z*(2*span r) ≤ (z+1)*(2*span r)) hy top
  let i : Fin k := ⟨z/2,by omega⟩
  have hi : i.val = z/2 := rfl
  have half : first i D ∨ second i D := by
    rcases show z = 2*i.val ∨ z = 2*i.val+1 by omega with h | h
    · left
      have h0 : z*(2*span r) = 2*start r i := by
        rw [h, start, ← Nat.mul_assoc, Nat.mul_comm (2*i.val) 2, Nat.mul_assoc]
      rw [eq,h0,← Nat.mul_add] at hv
      exact hv
    · right
      have h0 : z*(2*span r) = 2*(start r i + span r) := by
        rw [h, Nat.add_mul, Nat.one_mul, start, ← Nat.mul_assoc,
          Nat.mul_comm (2*i.val) 2, Nat.mul_assoc, Nat.mul_add]
      have h1 : (z+1)*(2*span r) = 2*start r (i.val+1) := by
        rw [eq,h0,advance]
        omega
      rw [h0,h1] at hv
      exact hv
  exact (half_bound half).trans (Nat.succ_le_succ card)

/-- Each new piece either contains the next complete half-arc or
its right endpoint falls strictly short of that arc's right endpoint. -/
theorem no_partition (hk : 0 < k) (budget : t+2 ≤ r) :
    ¬ (net k r).outer.Partition (2*k) t 0 (net k r).outer.n := by
  rintro ⟨cut, zero, last, pieces⟩
  have endBound : ∀ i ≤ 2*k, cut i ≤ (net k r).outer.n := by
    intro i hi
    rw [← last]
    suffices ∀ j, i ≤ j → j ≤ 2*k → cut i ≤ cut j from this _ hi le_rfl
    intro j ij
    induction j, ij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih =>
      intro hj
      exact (ih (by omega)).trans (pieces j hj).1
  have behind : ∀ i < 2*k, cut (i+1) < (i+1)*(2*span r) := by
    intro i
    induction i with
    | zero =>
      intro hi
      by_contra! reach
      have := lemma14 hi (by simpa using zero.le : cut 0 ≤ 0*(2*span r))
        reach (endBound 1 hi) (pieces 0 hi).2
      omega
    | succ i ih =>
      intro hi
      by_contra! reach
      have := lemma14 hi (ih (by omega)).le reach (endBound _ hi) (pieces _ hi).2
      omega
  have h := behind (2*k-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*k), last, length_eq] at h
  exact lt_irrefl _ h

/-- It suffices to use k copies with floor(f/k) failures each because
Definition 1 permits any number of failures at most f. -/
theorem input (k f : ℕ) :
    (net k (f/k)).outer.Replacement f 0 (net k (f/k)).outer.n := by
  refine ⟨(net k (f/k)).faults, ?_, (net k (f/k)).valid⟩
  rw [Net.fault_count, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact Nat.mul_div_le f k

theorem proposition13 (hk : 0 < k) (budget : t+2 ≤ f/k) :
    ¬ Restorable f (2*k) t := by
  intro h
  exact no_partition hk budget (h (G := (net k (f/k)).graph) (fun _ => rfl) _ (input k f))

theorem proposition12 (hf : 2 ≤ f) : ¬ Restorable f 2 (f-2) := by
  exact proposition13 (k := 1) (by decide) (by omega)

theorem corollary15 (hk : 0 < k) (budget : t+2 ≤ f/k) :
    ¬ Restorable f (2*k-1) t := by
  intro h
  have more : Restorable f ((2*k-1)+1) t := (remark11 h).1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*k)] at more
  exact proposition13 hk budget more

end Gadget

/-- Signed budgets avoid interpreting the negative threshold as zero.
An actual natural budget must fit under the signed threshold. -/
def Below {V E : Type} [DecidableEq E] {G : Graph V E} (p : Path G)
    (q : ℕ) (threshold : ℤ) : Prop :=
  ∃ t : ℕ, (t : ℤ) ≤ threshold ∧ p.Partition q t 0 p.n

/-- Theorem 4 lower. The explicit witness has a simple undirected graph
and the obstruction allows completely unrestricted deletion sets. -/
theorem theorem4_lower (f k : ℕ) (hk : 0 < k) (_ : k ≤ f) :
    let B := Gadget.net k (f/k)
    UnitWeights B.graph ∧ (∀ e, B.graph.src e ≠ B.graph.dst e) ∧
    (∀ e d, Step B.graph e (B.graph.src d) (B.graph.dst d) → e = d) ∧
    B.outer.Replacement f 0 B.outer.n ∧ ¬ Below B.outer (2*k) ((↑(f/k) : ℤ)-2) := by
  let B := Gadget.net k (f/k)
  refine ⟨fun _ => rfl, ?_, B.simple, Gadget.input k f, ?_⟩
  · intro e eq
    have rise := B.rise e
    change B.graph.src e = B.graph.dst e at eq
    rw [eq] at rise
    exact lt_irrefl _ rise
  · rintro ⟨t,budget,partition⟩
    exact Gadget.no_partition (r := f/k) (t := t) hk (by omega) partition

end Restoration
