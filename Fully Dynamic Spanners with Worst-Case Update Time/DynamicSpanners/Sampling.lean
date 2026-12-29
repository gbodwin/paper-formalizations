import DynamicSpanners.Cascade

namespace DynamicSpanners
open Finset

/-- One block of m independent draws misses a target of size d with probability at most 1/2
when m*d ≥ n. All probability bounds here are integer counts. -/
theorem block_half {b d m n : ℕ} (pos : 0 < d) (size : b+d ≤ n) (long : n ≤ m*d) :
    2 * b^m ≤ n^m := by
  have h : n ≠ 0 := by omega
  have aux (k : ℕ) : b^k * (n + k*d) ≤ n^k * n := by
    induction k with
    | zero => simp
    | succ k ih =>
      have a : b * (n + (k+1)*d) ≤ (n + k*d) * n := by
        rw [Nat.succ_mul, ← Nat.add_assoc, Nat.mul_add, Nat.mul_comm b (n + k*d)]
        apply le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right d
          (show b ≤ n+k*d by omega)) _)
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left _ size
      rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ a).trans (by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right n ih)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero h)
  rw [Nat.mul_comm 2, Nat.mul_assoc, Nat.two_mul]
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left long n)).trans (aux m)

variable {V : Type*} [LinearOrder V] [Fintype V]

def consMap : V × List V ↪ List V where
  toFun p := p.1 :: p.2
  inj' := by rintro ⟨x,xs⟩ ⟨y,ys⟩; simp

def tapes (V : Type*) [LinearOrder V] [Fintype V] : ℕ → Finset (List V)
  | 0 => {[]}
  | k+1 => ((univ : Finset V) ×ˢ tapes V k).map consMap

theorem tapes_size (k : ℕ) : (tapes V k).card = (Fintype.card V)^k := by
  induction k with
  | zero => simp [tapes]
  | succ k ih => rw [tapes,card_map,card_product,card_univ,ih,Nat.pow_succ,Nat.mul_comm]

def sample (k : ℕ) (xs : List V) := (xs.take k).toFinset

omit [Fintype V] in
theorem sample_size (k : ℕ) (xs : List V) : (sample k xs).card ≤ k :=
  (List.toFinset_card_le _).trans (by rw [List.length_take]; exact min_le_left ..)

def misses (U : Finset V) (k t : ℕ) :=
  (tapes V t).filter fun xs => Disjoint (sample k xs) U

theorem miss_count (U : Finset V) (k t : ℕ) :
    (misses U k (k+t)).card ≤ (Fintype.card V - U.card)^k * (Fintype.card V)^t := by
  induction k with
  | zero =>
    rw [Nat.zero_add, Nat.pow_zero, Nat.one_mul, ← tapes_size]
    exact card_le_card (filter_subset ..)
  | succ k ih =>
    rw [Nat.succ_add]
    have sub : misses U (k+1) (k+t+1) ⊆ ((univ \ U) ×ˢ misses U k (k+t)).map consMap := by
      intro xs hx
      obtain ⟨a,b⟩ := mem_filter.mp hx
      rw [tapes] at a
      obtain ⟨⟨y,ys⟩,hp,rfl⟩ := mem_map.mp a
      change Disjoint (sample (k+1) (y::ys)) U at b
      simp only [sample,List.take_succ_cons,List.toFinset_cons,disjoint_insert_left] at b
      exact mem_map.mpr ⟨(y,ys),mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,b.1⟩,
        mem_filter.mpr ⟨(mem_product.mp hp).2,b.2⟩⟩,rfl⟩
    apply (card_le_card sub).trans
    rw [card_map,card_product,card_sdiff_of_subset (subset_univ _),card_univ,
        Nat.pow_succ',Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ih

def block (n d : ℕ) := n / (d+1) + 1

theorem miss_rate (U : Finset V) (d x t : ℕ) (big : d < U.card)
    (len : x * block (Fintype.card V) d ≤ t) :
    2^x * (misses U (x * block (Fintype.card V) d) t).card ≤ (tapes V t).card := by
  let n := Fintype.card V
  let m := block n d
  have long : n ≤ m * (d+1) := by
    unfold m block
    rw [Nat.succ_mul, Nat.mul_comm (n / (d+1))]
    have modEq := Nat.mod_add_div n (d+1)
    exact (Nat.le_of_eq modEq.symm).trans (by rw [Nat.add_comm]; exact Nat.add_le_add_left (Nat.mod_lt n (Nat.succ_pos d)).le _)
  have un : U.card ≤ n := card_le_univ _
  have a := block_half (Nat.succ_pos d) (b := n-U.card) (d := d+1) (n := n) (by omega) long
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le len
  apply (Nat.mul_le_mul_left _ (miss_count U _ _)).trans
  rw [tapes_size,Nat.pow_add,← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  rw [Nat.mul_comm x, Nat.pow_mul, Nat.pow_mul (Fintype.card V), ← Nat.mul_pow]
  exact Nat.pow_le_pow_left a x

end DynamicSpanners
