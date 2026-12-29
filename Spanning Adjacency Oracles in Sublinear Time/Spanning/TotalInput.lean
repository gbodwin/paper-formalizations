import Spanning.TotalWidth
import Spanning.TotalWords

namespace Spanning.Total
open Memory Memory.Bounds Memory.Register
variable {n A B L : ℕ}

/-- Fuel comes from the vertex count. The width index on the finite
registers is a machine type, not a runtime logarithm supplied as data.
Eight scalar operations cover the longer arithmetic branch. -/
def registerInput (n A B : W L) : CPU.Task (W L × W L) :=
  let s := Register.size n n.val (enc L 0) (enc L 1)
  let l := s.val.getD (enc L 0)
  ⟨(l,wordFactor n A B l),s.steps+8⟩

theorem input_ok (lg : L = Nat.clog 2 n) (ab : A ≤ B) (hb : B ≤ (2^L)^7) :
    let q := registerInput (enc L n) (enc L A) (enc L B)
    q.val.1.val = L ∧ q.val.2.val = rounded A B n L ∧ q.steps ≤ startup n := by
  have hn : n ≤ 2^L := by rw [lg]; exact Nat.le_pow_clog (by decide) _
  have le : L ≤ n := by rw [lg]; exact Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have v := exact_enc (smaller (twice_fits L) (hn.trans (Nat.le_add_right ..)))
  have h := width_register (enc L n) (by rw [v]; exact hn) (enc L n).val
    (enc L 0) (enc L 1) (by rw [zero,one]; decide)
  rw [v,zero,one] at h
  have val := congrArg CPU.Task.val h
  have time := congrArg CPU.Task.steps h
  have val' : (CPU.doubleLoop n n 0 1).val = some L :=
    (CPU.double_correct ..).1.trans ((Random.width_eq ..).1.trans (by rw [← lg,ite_eq_left le]))
  have a : (CPU.doubleLoop n n 0 1).steps ≤ 7*L+2 := by
    rw [lg]
    simpa using exact_width n n 0 (by omega)
  have s := (show (Register.size (enc L n) n (enc L 0) (enc L 1)).steps =
      (CPU.doubleLoop n n 0 1).steps from time).le.trans a
  have l : (Register.size (enc L n) n (enc L 0) (enc L 1)).val = some (enc L L) := by
    have u := val.trans val'
    unfold erase at u
    obtain ⟨x,e,b⟩ := Option.map_eq_some_iff.mp u
    rw [e]
    exact congrArg some (Fin.ext (b.trans (exact_enc
      (smaller (twice_fits L) (le.trans (hn.trans (Nat.le_add_right ..))))).symm))
  simp only [registerInput,v,l,Option.getD_some,factor_register hn le ab hb,startup,← lg]
  exact ⟨exact_enc (smaller (twice_fits L) (le.trans (hn.trans (Nat.le_add_right ..)))),trivial,by omega⟩

end Spanning.Total
