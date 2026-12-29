import VFTEmulators.OnlineSize
namespace VFTEmulators.Inter
open Finset
open scoped Classical
noncomputable section
variable {n k f d m : ℕ}

def legal (n f k d : ℕ) := 4*f ≤ d ∧ level n f k < d^k

theorem existsScale (n f : ℕ) (pk : 0 < k) : ∃ d, legal n f k d := by
  refine ⟨4*f + level n f k + 1,by omega,?_⟩
  exact lt_of_lt_of_le (by omega) (Nat.le_self_pow pk.ne' (4*f + level n f k + 1))

def choice (n f k : ℕ) :=
  if pk : 0 < k then Nat.find (existsScale n f pk) else 0

theorem exactChoice (n f : ℕ) (pk : 0 < k) :
    legal n f k (choice n f k) ∧ ∀ d < choice n f k, ¬legal n f k d := by
  rw [choice,dite_eq_left pk]
  exact ⟨Nat.find_spec (existsScale n f pk),fun _ lt => Nat.find_min (existsScale n f pk) lt⟩

theorem alternatives (n f : ℕ) (pk : 0 < k) (hf : 0 < f) :
    choice n f k = 4*f ∨ choice n f k ^ k ≤ 2^k * level n f k := by
  let d := choice n f k
  obtain ⟨⟨ge,_⟩,least⟩ := exactChoice n f pk
  by_cases eq : d = 4*f
  · exact Or.inl eq
  have gt : 4*f < d := lt_of_le_of_ne ge (Ne.symm eq)
  have prev : (d-1)^k ≤ level n f k :=
    le_of_not_gt (fun h => least (d-1) (by change d-1 < d;omega) ⟨by omega,h⟩)
  right
  calc
    _ ≤ (2*(d-1))^k := Nat.pow_le_pow_left (by change d ≤ 2*(d-1);omega) _
    _ = 2^k * (d-1)^k := mul_pow ..
    _ ≤ _ := Nat.mul_le_mul_left _ prev

def factor (k : ℕ) :=
  16384*k^2 + k*(2*(2*(16384*k^2)*(32*k)^(k-1)+8))

theorem capBound (pk : 0 < k) (hd : 0 < d) : cap n k d ≤ factor k*n*d := by
  have lg : logN n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
  have l : logN n ≤ n*d := lg.trans (Nat.le_mul_of_pos_right _ hd)
  have u : limit k d n (logN n) ≤ 16384*k^2*(n*d) := by
    apply max_le
    · have h : 16*k ≤ 16384*k^2 := by nlinarith
      exact le_trans (by exact le_of_eq (by ring) : 16*k*d*n ≤ 16*k*(n*d))
        (Nat.mul_le_mul_right _ h)
    exact Nat.mul_le_mul_left _ l
  have each (i : Fin k) :
      2*(2*limit k d n (logN n)*(32*k)^i.val+8*logN n) ≤
      2*(2*(16384*k^2)*(32*k)^(k-1)+8)*(n*d) := by
    calc
      _ ≤ 2*(2*(16384*k^2*(n*d))*(32*k)^(k-1)+8*(n*d)) := by
        have pow := Nat.pow_le_pow_right (by positivity : 0 < 32*k)
          (by omega : i.val ≤ k-1)
        exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul
          (Nat.mul_le_mul_left _ u) pow) (Nat.mul_le_mul_left _ l))
      _ = _ := by ring
  refine (Nat.add_le_add u (sum_le_sum (s := univ) (fun i _ => each i))).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,factor]
  exact le_of_eq (by ring)

def Rate (n f k m : ℕ) :=
  m ≤ 4*factor k*n*f ∨
    m^k ≤ (4*factor k*scale k (8*logN n) (logN n))^k*n^(k+1)*f^(k/2)

theorem sizeRate (pk : 0 < k) (hf : 0 < f) (size : m ≤ cap n k (choice n f k)) :
    Rate n f k m := by
  have df := (exactChoice n f pk).1.1
  have bd := size.trans (capBound pk (by omega))
  rcases alternatives n f pk hf with eq|h
  · left
    rw [eq] at bd
    exact bd.trans (le_of_eq (by ring))
  right
  let A := scale k (8*logN n) (logN n)
  calc
    _ ≤ (factor k*n*choice n f k)^k := Nat.pow_le_pow_left bd _
    _ = (factor k*n)^k * choice n f k^k := mul_pow ..
    _ ≤ (factor k*n)^k * (2^k * level n f k) := Nat.mul_le_mul_left _ h
    _ ≤ (factor k*n)^k * (2^k * (n*(2^k*(A^k*f^(k/2))))) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.le_self_pow pk.ne' _))))
    _ = _ := by
      unfold A
      rw [show 4 = 2*2 by decide]
      simp only [mul_pow,pow_succ]
      ring

theorem explicitScale (k n : ℕ) :
    scale k (8*logN n) (logN n) = 1073741824*k^4*logN n^2 := by
  unfold scale Record.rate
  ring
end
end VFTEmulators.Inter
