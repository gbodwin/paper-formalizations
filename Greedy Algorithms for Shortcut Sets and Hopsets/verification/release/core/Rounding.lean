import Sorting
namespace ShortcutRAM.Pre
open E Cmd Cache
variable {c : Config} {m : Mem} {i d : Nat}

def best (q : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if (i+1)*(i+1)*(i+1) ≤ q then i+1 else best q i

theorem best_spec (q n : Nat) :
    best q n ≤ n ∧ best q n * best q n * best q n ≤ q ∧
    ∀ a ≤ n, a*a*a ≤ q → a ≤ best q n := by
  induction n with
  | zero => simp [best]
  | succ n ih =>
    rw [best]
    split
    · exact ⟨Nat.le_refl _,by assumption,fun _ h _ => h⟩
    · refine ⟨by omega,ih.2.1,?_⟩
      intro a ha hq
      by_cases e : a = n+1
      · subst a; omega
      exact ih.2.2 _ (by omega) hq

def testAt (x y : E) (d : Nat) := guard ((x+1)*(x+1)*(x+1) <ₛ y+1) (put d (x+1))

theorem round_step (h : Room c) (hi : i < c.n) (ei : register m 3 = i)
    {q : Nat} {y : E} (ey : y.eval c m = q)
    (hq : q ≤ c.n*c.n*c.n) (hd : d ≤ 64) (e : register m d = best q i) :
    register (act c (testAt (r 3) y d) m) d = best q (i+1) := by
  have hsq := Nat.mul_le_mul hi hi
  have hm := Nat.mul_le_mul hsq hi
  change (i+1)*(i+1) ≤ _ at hsq
  change (i+1)*(i+1)*(i+1) ≤ _ at hm
  have : c.n*c.n ≤ c.n*c.n*c.n :=
    Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (by omega))
  have := cubic c
  have a : (r 3+1).eval c m = i+1 := by
    rw [evaladd,small h hi (by decide) ei]
    change word c (i+word c 1) = _
    rw [h.fits (by omega : 1 ≤ _+4*c.n*c.n*c.n),h.fits (by omega : i+1 ≤ _+4*c.n*c.n*c.n)]
  have b : (y+1).eval c m = q+1 := by
    rw [evaladd,ey]
    change word c (q+word c 1) = _
    rw [h.fits (by omega : 1 ≤ _+4*c.n*c.n*c.n),h.fits (by omega : q+1 ≤ _+4*c.n*c.n*c.n)]
  have lt (x z : Nat) : word c (if x<z then 1 else 0) = if x<z then 1 else 0 :=
    h.fits (by split <;> omega)
  rw [testAt,guard_act,E.eval,b,evalmul,evalmul,a,
    h.fits (by omega : (i+1)*(i+1) ≤ _+4*c.n*c.n*c.n),
    h.fits (by omega : (i+1)*(i+1)*(i+1) ≤ _+4*c.n*c.n*c.n),Op.apply,lt,best]
  split
  · rename_i yes
    rw [ite_eq_right (by decide : ¬1=0),put_act h hd,a,ite_eq_left (by omega)]
    exact set_get h hd (by omega)
  · rw [ite_eq_left rfl,ite_eq_right (by omega),e]

theorem empty_reg (c : Config) (k d : Nat) : register (load c k).1 d = 0 := by
  induction k with
  | zero => simp [load,register,rd]
  | succ k ih =>
    simp only [load]; split
    · exact ih
    exact (read_other (by decide : 1%256 ≠ 0%256)).trans ih

theorem scales (h : Room c) (hn : 8 ≤ c.n) :
    register (act c seed (raw c)) 1 = best (8*c.n*c.n) c.n ∧
    register (act c seed (raw c)) 2 = best c.n c.n := by
  have q := Nat.mul_le_mul_right c.n (Nat.mul_le_mul_right c.n hn)
  have ns : c.n ≤ c.n*c.n :=
    Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (by omega))
  have ns' : c.n*c.n ≤ c.n*c.n*c.n :=
    Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (by omega))
  have := cubic c
  unfold seed
  apply each_inv h 3 _ (fun i s => register s 1 = best (8*c.n*c.n) i ∧ register s 2 = best c.n i)
    ⟨empty_reg _ _ _,empty_reg _ _ _⟩
  intro i hi s hs
  let t := setReg c s 3 i
  let p := testAt (r 3) (8*N*N) 1
  let w := act c p t
  have ei : register t 3 = i := set_small h hi s (by decide)
  have ew : register w 3 = i := (reg_fixed h p _ (by decide)).trans ei
  have h8 : 8*c.n ≤ 8*c.n*c.n := Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (by omega))
  have val : (8*N*N).eval c t = 8*c.n*c.n := by
    rw [evalmul,evalmul]
    change word c (word c (word c 8 * word c c.n) * word c c.n) = _
    rw [h.fits (by omega : 8 ≤ _+4*c.n*c.n*c.n),h.fits (by omega : c.n ≤ _+4*c.n*c.n*c.n),
      h.fits (by omega : 8*c.n ≤ _+4*c.n*c.n*c.n),h.fits (by omega : 8*c.n*c.n ≤ _+4*c.n*c.n*c.n)]
  have one : register w 1 = best (8*c.n*c.n) (i+1) :=
    round_step h hi ei val q (by decide) ((get_other h (by decide) (by decide)).trans hs.1)
  have two : register w 2 = best c.n i := (reg_fixed h p _ (by decide)).trans
    ((get_other h (by decide) (by decide)).trans hs.2)
  have val2 : N.eval c w = c.n := h.fits (by omega)
  change register (act c (_ >>ₛ _) _) 1 = _ ∧ _
  rw [seq_act]
  change register (act c (row (r 3)) (act c (testAt (r 3) N 2) w)) 1 = _ ∧
    register (act c (row (r 3)) (act c (testAt (r 3) N 2) w)) 2 = _
  rw [reg_fixed h (row (r 3)) _ (i:=1) (by decide),
    reg_fixed h (row (r 3)) _ (i:=2) (by decide),reg_fixed h _ _ (i:=1) (by decide)]
  exact ⟨one,round_step h hi ew val2 (by omega) (by decide) two⟩
end ShortcutRAM.Pre
