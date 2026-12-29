import PolynomialVFT.BinaryShift

namespace PolynomialVFT.Conditional
open Finset
variable {q : ℕ}

structure Cell where
  x : ℕ
  y : ℕ
  mass : ℕ
  deriving Repr

abbrev Table := List Cell

def total : Table → ℕ
  | [] => 0
  | c::t => c.mass + total t

/-- The second component counts inspected pair records. -/
def score (w : Row q) : Table → ℕ × ℕ
  | [] => (0,0)
  | c::t =>
    let tail := score w t
    (c.mass * signal w c.x c.y + tail.1, tail.2+1)

structure Scan (q : ℕ) where
  shift : ZMod q
  value : ℕ
  visits : ℕ

/-- Scan the residues from zero through k inclusive, preferring the
smallest representative in a tie. Each candidate is evaluated once. -/
def scan (f : ZMod q → ℕ × ℕ) : ℕ → Scan q
  | 0 =>
    let v := f 0
    ⟨0,v.1,v.2⟩
  | k+1 =>
    let b := scan f k
    let a : ZMod q := ↑(k+1)
    let v := f a
    if v.1 < b.value then ⟨a,v.1,b.visits+v.2⟩
    else ⟨b.shift,b.value,b.visits+v.2⟩

def choose (t : Table) (w : Row q) :=
  scan (fun a => score (w ++ [a]) t) (q-1)

def build (q : ℕ) (t : Table) : ℕ → Row q × ℕ
  | 0 => ([],0)
  | k+1 =>
    let z := build q t k
    let b := choose t z.1
    (z.1 ++ [b.shift],z.2+b.visits)

theorem score_visits (w : Row q) (t : Table) : (score w t).2 = t.length := by
  induction t with
  | nil => rfl
  | cons c t ih => simp [score,ih]

theorem scan_spec (f : ZMod q → ℕ × ℕ) {N : ℕ} (h : ∀ a, (f a).2 = N) (k : ℕ) :
    (scan f k).value = (f (scan f k).shift).1 ∧
    (scan f k).visits = (k+1)*N ∧
    ∀ i : ℕ, i ≤ k → (scan f k).value ≤ (f i).1 := by
  induction k with
  | zero =>
    simp only [scan,h,zero_add,one_mul]
    refine ⟨trivial,trivial,?_⟩
    intro i hi
    simp [show i = 0 by omega]
  | succ k ih =>
    obtain ⟨hv,hc,hb⟩ := ih
    simp only [scan]
    split <;> rename_i hm
    · refine ⟨rfl,by simp [hc,h,add_mul],?_⟩
      intro i hi
      by_cases hh : i = k+1
      · subst i; exact le_rfl
      · exact hm.le.trans (hb i (by omega))
    · refine ⟨hv,by simp [hc,h,add_mul],?_⟩
      intro i hi
      by_cases hh : i = k+1
      · subst i; exact le_of_not_gt hm
      · exact hb i (by omega)

variable [NeZero q]

theorem score_fair (w : Row q) (t : Table) :
    (∑ a : ZMod q, (score (w ++ [a]) t).1) = q*(score w t).1 := by
  induction t with
  | nil => simp [score]
  | cons c t ih =>
    simp only [score,sum_add_distrib,← mul_sum,fair,ih]
    ring

theorem choice (t : Table) (w : Row q) :
    (score (w ++ [(choose t w).shift]) t).1 ≤ (score w t).1 ∧
    (choose t w).visits = q*t.length := by
  let f := fun a => score (w ++ [a]) t
  obtain ⟨hv,hc,hm⟩ := scan_spec f (fun a => score_visits _ _) (q-1)
  have hp := NeZero.pos q
  refine ⟨?_,by unfold choose; rw [show q-1+1=q by omega] at hc; exact hc⟩
  have hh (a : ZMod q) : (score (w ++ [(choose t w).shift]) t).1 ≤ (score (w ++ [a]) t).1 := by
    have he := hm a.val (by have := a.val_lt; omega)
    rw [hv,ZMod.natCast_zmod_val] at he
    exact he
  have hs := sum_le_sum (s := univ) (fun a _ => hh a)
  rw [sum_const,card_univ,ZMod.card,smul_eq_mul,score_fair] at hs
  exact Nat.le_of_mul_le_mul_left hs hp

theorem build_spec (t : Table) (k : ℕ) :
    (build q t k).1.length = k ∧ (build q t k).2 = k*q*t.length ∧
    (score (build q t k).1 t).1 ≤ (score ([] : Row q) t).1 := by
  induction k with
  | zero => simp [build]
  | succ k ih =>
    have hh := choice t (build q t k).1
    simp only [build,List.length_append,List.length_cons,List.length_nil,ih.1,ih.2.1,hh.2]
    exact ⟨trivial,by ring,hh.1.trans ih.2.2⟩

end PolynomialVFT.Conditional
