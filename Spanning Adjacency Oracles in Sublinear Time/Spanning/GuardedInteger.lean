import Spanning.GuardedUpper
import Spanning.TotalInteger

namespace Spanning.Total
open Memory Random Adjacency Finset
variable {A B : ℕ}

open Classical in
theorem guarded_integer (n : ℕ) (ap : 0 < A) (ab : A < B)
    (hb : B ≤ (2^Nat.clog 2 n)^7) :
    let ε := (A:ℝ)/B
    let q := loadParams n A B
    let L := q.val.1.val
    let R := q.val.2.val
    let T := Port.Tape n L R
    let budget := (softRate n:ℝ)*n/ε
    L = Nat.clog 2 n ∧ R ≤ L*(n+1) ∧ Fintype.card T = 2^bits n L R ∧
    (bits n L R:ℝ) ≤ budget ∧
    ∀ I : Input n,
      (∀ z : T, Reliable I (build R z I).val ∧
        ((q.steps+(build R z I).steps:ℕ):ℝ) ≤ budget + startup n) ∧
      (univ.filter fun z : T =>
        (1+ε)*n < ((robust I (build R z I).val).card:ℝ)).card*n^95 ≤ Fintype.card T := by
  obtain ⟨l,r,time⟩ := input_ok (n := n) rfl ab.le hb
  have bp := ap.trans ab
  have pos : (0:ℝ) < B := by exact_mod_cast bp
  have ep : 0 < (A:ℝ)/B := div_pos (by exact_mod_cast ap) pos
  have es : (A:ℝ)/B < 1 := by rw [div_lt_iff₀ pos,one_mul]; exact_mod_cast ab
  have h := guarded_upper.2.2 n _ ep es
  dsimp only [loadParams]
  rw [l,r,rounded_eq ap bp (rfl : (A:ℝ)/B = _) n (Nat.clog 2 n)]
  obtain ⟨v,c,g,t⟩ := h
  refine ⟨rfl,v,c,g,fun I => ⟨fun z => ⟨((t I).1 z).1,?_⟩,(t I).2⟩⟩
  rw [Nat.add_comm,Nat.cast_add]
  exact add_le_add ((t I).1 z).2 (Nat.cast_le.mpr time)

end Spanning.Total
