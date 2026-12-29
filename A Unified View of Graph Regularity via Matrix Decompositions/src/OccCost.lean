import OccTheorem
open Finset
namespace GraphRegularity.Occ
open GraphRegularity.RefineRun
variable {V : Type} {n : ℕ} [Fintype V]

theorem tab_le {X : Type} (e : V ≃ Fin n) (f : V → Measured X) {k : ℕ}
    (h : ∀ i, (f i).2 ≤ k) : (tab e f).2 ≤ Fintype.card V * (k+3) := by
  apply le_trans (b := ∑ _i : V, (k+3))
  · unfold tab
    dsimp only
    apply sum_le_sum
    intro i _
    simpa using Nat.add_le_add_right (h i) 3
  · simp

def indexCost (m : ℕ) := 2*m+m^2+m*(m+1+3)

theorem compact_cost (e : V ≃ Fin n) (x : V → ℕ) :
    (compact e x).2 ≤ indexCost (Fintype.card V) := by
  have sz : n = Fintype.card V := ((Fintype.card_congr e).trans (Fintype.card_fin n)).symm
  have len : (raw e x).length = Fintype.card V := by simp [raw,sz]
  have h := unique_cost (raw e x)
  rw [len] at h
  have g (i : V) : (label e x i).2 ≤ Fintype.card V + 1 := by
    have y := (index_eq (x i) (unique (raw e x)).1).2
    rw [unique_eq] at y
    have z := y.trans (List.dedup_sublist (l:=raw e x)).length_le
    rw [len,← unique_eq] at z
    exact Nat.add_le_add_right z 1
  exact Nat.add_le_add (Nat.add_le_add (le_of_eq (congrArg (2*·) sz)) h) (tab_le e _ g)

def per (m : ℕ) := 4 * Cost.Block.ops m m + m*(m*7+m*2+3) + indexCost m + 2

variable [Nonempty V]
theorem sample_cost (c : Config V n) (p : Part V) :
    (sample c p).2 ≤ 4 * Cost.Block.ops (Fintype.card V) (Fintype.card V) +
      (tick c p).calls * c.U := by
  let m := Fintype.card V
  have k := p.size
  have mono {l : ℕ} (h : l ≤ m) : Cost.Block.ops m l ≤ Cost.Block.ops m m := by
    unfold Cost.Block.ops; gcongr
  change (sample c p).2 ≤ 4 * Cost.Block.ops m m +
    (if c.strong then p.k*p.k else 1) * c.U
  unfold sample
  split
  · rw [strongNext_cost,Fintype.card_fin]
    exact (sc_bound m p.k c.U).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (mono k)) _)
  · rw [weakNext_cost,one_mul]
    by_cases h : 1 ≤ m
    · exact (wc_bound m c.U).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (mono h)) _)
    · exfalso
      exact h Fintype.card_pos

theorem tick_cost (c : Config V n) (p : Part V) :
    (tick c p).cost + 2 ≤ per (Fintype.card V) + (tick c p).calls*c.U := by
  let a := labels c.e (sample c p).1.1
  change (sample c p).2 + a.2 + (compact c.e a.1).2 + 2 ≤ _
  have h := sample_cost c p
  have j := compact_cost c.e a.1
  have y := labels_cost c.e (sample c p).1.1
  dsimp only at y
  unfold per
  unfold a at *
  omega


theorem run_cost (c : Config V n) (k : ℕ) :
    (run c k).cost ≤ k*per (Fintype.card V) + (run c k).calls*c.U := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    have h := tick_cost c (run c k).current
    rw [run]
    dsimp only
    rw [Nat.succ_mul,Nat.add_mul]
    omega

theorem run_calls (c : Config V n) (k : ℕ) :
    (run c k).calls ≤ k*(if c.strong then Fintype.card V * Fintype.card V else 1) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [run]
    dsimp only
    rw [Nat.succ_mul]
    apply Nat.add_le_add ih
    let p := (run c k).current
    change (if c.strong then p.k*p.k else 1) ≤ _
    split
    · exact Nat.mul_le_mul p.size p.size
    · exact le_rfl

end GraphRegularity.Occ
