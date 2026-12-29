import PolynomialVFT.PairTable

namespace PolynomialVFT.Conditional
open Finset

structure Batch (q : ℕ) where
  rows : List (Row q)
  table : Table
  visits : ℕ

/-- The rows are stored in reverse chronological order. The first count
charges initialization of all ordered pairs, including the zero diagonal. -/
def train (q n D L : ℕ) : ℕ → Batch q
  | 0 => ⟨[],active q n,n^2⟩
  | k+1 =>
    let z := train q n D L k
    let b := build q z.table L
    let u := update D b.1 z.table
    ⟨b.1 :: z.rows,u.1,z.visits+b.2+u.2⟩

variable {q n D L : ℕ}

def row (b : Batch q) (i : ℕ) : Row q := b.rows[i]?.getD []

def base (q n D L k : ℕ) (i : Fin k) (x : Fin n) :=
  raw (row (train q n D L k) i.val) x.val

variable [NeZero q]

theorem invariant (D : ℕ) (hn : n ≤ q*2^L) (k : ℕ) :
    let z := train q n D L k
    valid n z.table ∧ z.table.length = (active q n).length ∧ z.rows.length = k ∧
    (∀ w ∈ z.rows, w.length = L) ∧
    z.visits = n^2+k*(L*q+1)*(active q n).length ∧
    q^k*total z.table ≤ (q+D)^k*total (active q n) := by
  induction k with
  | zero =>
    obtain ⟨hv,_,_,_⟩ := active_spec q n
    simp [train,hv]
  | succ k ih =>
    let z := train q n D L k
    obtain ⟨hv,hs,hr,hw,hc,ht⟩ := ih
    obtain ⟨hl,hcost,_⟩ := build_spec (q := q) z.table L
    obtain ⟨hm,hu⟩ := update_spec D (build q z.table L).1 z.table
    rw [train]
    refine ⟨retained _ _ hv,?_,by simp [hr],?_,?_,?_⟩
    · rw [hm,List.length_map,hs]
    · intro w h
      rcases List.mem_cons.mp h with he|he
      · rw [he]; exact hl
      · exact hw w he
    · rw [hc,hcost,hu,hs]
      ring
    · rw [pow_succ,mul_assoc]
      apply le_trans (Nat.mul_le_mul_left _ (step (q := q) D hv hn))
      rw [mul_left_comm,pow_succ (q+D),mul_right_comm ((q+D)^k),mul_comm _ (q+D)]
      exact Nat.mul_le_mul_left _ ht

theorem at_row (D : ℕ) (hn : n ≤ q*2^L) (k : ℕ) (i : Fin k) :
    (row (train q n D L k) i.val).length = L := by
  obtain ⟨_,_,hr,hw,_⟩ := invariant (q := q) D hn k
  have hh : i.val < (train q n D L k).rows.length := by rw [hr]; exact i.isLt
  rw [row,List.getElem?_eq_getElem hh,Option.getD_some]
  exact hw _ (List.getElem_mem hh)

omit [NeZero q] in
theorem tracking (D L k : ℕ) (x y : Fin n) (hxy : x.val/q ≠ y.val/q) :
    (⟨x.val,y.val,(1+D)^count (fun i => base q n D L k i x = base q n D L k i y)⟩ : Cell) ∈
      (train q n D L k).table := by
  induction k with
  | zero =>
    have ht := (active_spec q n).2.2.2 x.val y.val x.isLt y.isLt hxy
    simpa [train,count] using ht
  | succ k ih =>
    let z := train q n D L k
    let w := (build q z.table L).1
    have hh := List.mem_map_of_mem (f := raise D w) ih
    have he : count (fun i => base q n D L (k+1) i x = base q n D L (k+1) i y) =
        (if raw w x.val = raw w y.val then 1 else 0) +
        count (fun i => base q n D L k i x = base q n D L k i y) := by
      rw [count_def,card_filter,Fin.sum_univ_succ,count_def,card_filter]
      apply congrArg₂ (· + ·)
      · rfl
      · apply sum_congr rfl
        intro i _
        rfl
    rw [he,pow_add,train]
    dsimp only
    rw [(update_spec _ _ _).1]
    unfold raise at hh
    split <;> rename_i hz <;> simp only [hz,↓reduceIte,pow_one,pow_zero,one_mul] at hh ⊢ <;> exact hh

theorem sufficient (hn : n ≤ q*2^L) {k b : ℕ} (hb : 0 < b)
    (h : (q+D)^k*total (active q n) < q^k*(1+D)^b) (x y : Fin n) (hne : x ≠ y) :
    count (fun i => base q n D L k i x = base q n D L k i y) < b := by
  by_cases he : x.val/q = y.val/q
  · have hv (i) : base q n D L k i x ≠ base q n D L k i y :=
      fun e => hne (Fin.ext (single _ he e))
    simpa [count,hv] using hb
  by_contra! hh
  have hcell := cell_le (tracking (q := q) D L k x y he)
  have hl := Nat.pow_le_pow_right (show 0 < 1+D by omega) hh
  exact (not_lt_of_ge ((Nat.mul_le_mul_left (q^k) (hl.trans hcell)).trans
    (invariant (q := q) D hn k).2.2.2.2.2)) h

end PolynomialVFT.Conditional
