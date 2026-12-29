import Spanning.LevelBisection

namespace Spanning.Levels.Limb
variable {b c x y : ℕ}

def value (b : ℕ) : List ℕ → ℕ
| [] => 0
| i::is => i+b*value b is

def Valid (b : ℕ) (xs : List ℕ) := ∀ i ∈ xs, i < b

theorem digit {i : ℕ} (hi : i < b) (hx : x < b) (hc : c < b) :
    i*x+c < b*b := by
  have u := Nat.mul_le_mul_right x hi
  have v := Nat.mul_le_mul_left b hx
  rw [Nat.succ_mul] at u
  rw [Nat.mul_succ] at v
  omega

/-- Least significant word first. Emit the final carry even if zero,
so array lengths depend only on the number of passes. -/
def scale (b x : ℕ) : ℕ → List ℕ → Memory.CPU.Task (List ℕ)
| carry,[] => ⟨[carry],3⟩
| carry,i::is =>
  let z := i*x+carry
  let rest := scale b x (z/b) is
  ⟨z%b :: rest.val,rest.steps+14⟩

theorem scale_ok (hx : x < b) (hc : c < b) {xs : List ℕ} (ok : Valid b xs) :
    let q := scale b x c xs
    Valid b q.val ∧ value b q.val = value b xs*x+c ∧
      q.val.length = xs.length+1 ∧ q.steps = 3+14*xs.length := by
  induction xs generalizing c with
  | nil => simp [scale,value,Valid,hc]
  | cons i is ih =>
    have a := digit (ok i List.mem_cons_self) hx hc
    have pos := Nat.zero_lt_of_lt hx
    obtain ⟨v,r,l,t⟩ := ih ((Nat.div_lt_iff_lt_mul pos).mpr a)
      (fun j hj => ok j (List.mem_cons_of_mem _ hj))
    simp only [scale,List.length_cons,value,r,l,t]
    refine ⟨?_,?_,trivial,by omega⟩
    · intro j hj
      rcases List.mem_cons.mp hj with h|h
      · subst j; exact Nat.mod_lt _ pos
      · exact v j h
    · have h := Nat.mod_add_div (i*x+c) b
      linarith

end Spanning.Levels.Limb
