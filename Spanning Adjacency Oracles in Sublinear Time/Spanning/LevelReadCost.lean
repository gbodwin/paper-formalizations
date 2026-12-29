import Spanning.LevelAssemble

namespace Spanning.Levels
open Finset Shuffle
variable {n k : ℕ} {I : Input n}

def readCost (I : Input n) (m : Vertex n → ℕ) (s : Slips n k) :=
  ∑ i, ∑ v, (decodeList I v (m v) (s i v)).steps

def workUnits (I : Input n) (k : ℕ) (m : Vertex n → ℕ) :=
  (k+1)*n + (k+1)*(∑ v, min (m v) (I.degree v))

theorem read_cost {s : Slips n k} (h : s ∈ inputRanks I k) (m : Vertex n → ℕ) :
    readCost I m (fun i => shorten m (s i)) ≤ workUnits I k m*(41+36*Nat.clog 2 n) := by
  let F := 41+36*Nat.clog 2 n
  let S := ∑ v, min (m v) (I.degree v)
  have row (i : Fin (k+1)) :
      ∑ v, (decodeList I v (m v) (shorten m (s i) v)).steps ≤ (n+S)*F := by
    have cell (v : Vertex n) :
        (decodeList I v (m v) (shorten m (s i) v)).steps ≤
          (1+min (m v) (I.degree v))*F := by
      have t : s i v ∈ Shuffle.tapes I v :=
        Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp h i) v
      simp only [shorten,short_list,add_mul,one_mul]
      exact (decode_list t _).2.trans (Nat.add_le_add_right (by unfold F; omega) _)
    apply le_trans (sum_le_sum fun v _ => cell v)
    rw [← sum_mul,sum_add_distrib]
    simp [Vertex,S]
  apply le_trans (sum_le_sum fun i _ => row i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,← mul_assoc,
    Nat.mul_add (k+1) n S]
  exact Nat.le_refl _

end Spanning.Levels
