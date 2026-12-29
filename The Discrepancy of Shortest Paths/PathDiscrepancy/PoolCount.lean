import PathDiscrepancy.Pencils

namespace PathDiscrepancy.Square
open Finset
variable {N L H r B : ℕ} {l : Tag}

theorem size_sites (N : ℕ) : (sites N).card = N^2 := by simp [sites,pow_two]

theorem max_len (m : l ∈ pool N L H r) (pos : 0 < r) (cap : N ≤ (L+1)*B) :
    (row N l).card ≤ B := by
  obtain ⟨b,h⟩ := data m
  obtain ⟨x,_,cop,lo⟩ := bounds b
  have le := (span x.1 cop (card_pos.mp (pos.trans_le h))).1
  by_contra! bad
  have aux : (L+1)*B ≤ max l.1.1 l.1.2 * ((row N l).card-1) :=
    Nat.mul_le_mul lo (by omega)
  exact le.not_ge (cap.trans aux)

theorem upper_count (N L H r : ℕ) : (pool N L H r).card * r ≤ N^2 * (H^2*2) := by
  calc
    _ = ∑ _l ∈ pool N L H r, r := by simp
    _ ≤ ∑ l ∈ pool N L H r, (row N l).card := sum_le_sum fun _ m => (data m).2
    _ = _ := double_count _ _
    _ ≤ ∑ _p ∈ sites N, H^2*2 := sum_le_sum fun p _ => few p
    _ = _ := by simp [size_sites]

theorem lower_count (pos : 0 < r) (room : 2*H*(r-1) < N) (cap : N ≤ (L+1)*B) :
    N^2 * (band L H).card ≤ (pool N L H r).card * B := by
  calc
    _ = ∑ _p ∈ sites N, (band L H).card := by simp [size_sites]
    _ ≤ ∑ p ∈ sites N, (pencil N (pool N L H r) p).card := sum_le_sum fun _ m => many m room
    _ = _ := (double_count _ _).symm
    _ ≤ ∑ _l ∈ pool N L H r, B := sum_le_sum fun _ m => max_len m pos cap
    _ = _ := by simp

def side (t : ℕ) := (16*t)^3
def first (t : ℕ) := pool (side t) t (4*t) (256*t^2)
def second (t : ℕ) := pool (side t) (8*t) (64*t) (32*t^2)

theorem geometry {t : ℕ} (p : 0 < t) :
    2*(4*t)*(256*t^2-1) < side t ∧ 2*(64*t)*(32*t^2-1) < side t ∧
    side t ≤ (t+1)*(4096*t^2) ∧ side t ≤ (8*t+1)*(512*t^2) := by
  have b : 0 < t^2 := Nat.pow_pos p
  have c : 0 < t^3 := Nat.pow_pos p
  unfold side
  have h := Nat.sub_add_cancel (by omega : 1 ≤ 256*t^2)
  have k := Nat.sub_add_cancel (by omega : 1 ≤ 32*t^2)
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [congrArg (t * ·) h,c,p]
  · linarith only [congrArg (t * ·) k,p]
  · nlinarith
  nlinarith

theorem sizes {t : ℕ} (p : 0 < t) :
    (first t).card ≤ (side t)^2 ∧ (side t)^2 ≤ (second t).card := by
  have b : 0 < t^2 := Nat.pow_pos p
  refine ⟨?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < 256*t^2 by omega)
    exact (upper_count (side t) t (4*t) (256*t^2)).trans (Nat.mul_le_mul_left _ (by nlinarith))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 512*t^2 by omega)
  have e : 512*t^2 ≤ (band (8*t) (64*t)).card := by
    nlinarith [band_count (8*t) (64*t)]
  exact (Nat.mul_le_mul_left _ e).trans
    (lower_count (show 0 < 32*t^2 by omega) (geometry p).2.1 (geometry p).2.2.2)

end PathDiscrepancy.Square
