import Spanning.WordOracle

/-! Arithmetic on registers of a fixed bit width. Step counts are
observations and are not part of the machine registers. -/
namespace Spanning.Memory.Register
open Bounds Random
variable {n L R : ℕ}

abbrev W (L : ℕ) := Fin (2^Bounds.width L)
def enc (L x : ℕ) : W L := ⟨x % 2^Bounds.width L,Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem exact_enc {x : ℕ} (h : Fits L x) : (enc L x).val = x := Nat.mod_eq_of_lt h

def plus (a b : W L) : W L := enc L (a.val + b.val)
def minus (a b : W L) : W L := enc L (a.val - b.val)
def mul (a b : W L) : W L := enc L (a.val * b.val)

theorem plus_eq {a b : W L} (p : Fits L (a.val+b.val)) :
    (plus a b).val = a.val+b.val := exact_enc p

theorem minus_eq (a b : W L) :
    (minus a b).val = a.val-b.val := exact_enc (smaller a.isLt (Nat.sub_le ..))

theorem mul_eq {a b : W L} (p : Fits L (a.val*b.val)) :
    (mul a b).val = a.val*b.val := exact_enc p

theorem small (L : ℕ) : Fits L 1 :=
  smaller (fits_pow (by decide : 0 ≤ 8)) (by simp)

theorem zero (L : ℕ) : (enc L 0).val = 0 := exact_enc (smaller (small L) (Nat.zero_le _))

theorem one (L : ℕ) : (enc L 1).val = 1 := exact_enc (small L)

def loadBits (L : ℕ) : (k : ℕ) → Block k → CPU.Task (W L)
| 0, _ => ⟨enc L 0,1⟩
| k+1, a =>
  let x := loadBits L k (fun i => a i.succ)
  let b := enc L (if a 0 then 1 else 0)
  ⟨plus (plus x.val x.val) b,x.steps+7⟩

theorem load_bits (s : Space n L) {k : ℕ} (le : k ≤ L+L) (a : Block k) :
    (loadBits L k a).val.val = number k a ∧ (loadBits L k a).steps = 7*k+1 := by
  induction k with
  | zero => exact ⟨zero L,rfl⟩
  | succ k ih =>
    obtain ⟨e,c⟩ := ih (by omega) (fun i => a i.succ)
    have good := (word_values s le a).2
    rw [(CPU.word_spec ..).1] at good
    let x := (loadBits L k (fun i => a i.succ)).val
    let b := enc L (if a 0 then 1 else 0)
    have bv : b.val = if a 0 then 1 else 0 := exact_enc (smaller (small L) (by split <;> omega))
    have u : x.val+x.val+b.val = number (k+1) a := by
      rw [number,bv]
      dsimp only [x]
      rw [e]
      omega
    rw [← u] at good
    have p := plus_eq (a := x) (b := x) (smaller good (Nat.le_add_right ..))
    refine ⟨?_,?_⟩
    · change (plus (plus x x) b).val = _
      rw [plus_eq (by rw [p]; exact good),p,u]
    · simp only [loadBits,c]
      omega

end Spanning.Memory.Register
