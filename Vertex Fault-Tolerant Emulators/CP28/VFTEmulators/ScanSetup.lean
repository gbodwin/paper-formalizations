import VFTEmulators.DrawGuarantee
namespace VFTEmulators.Fast
variable {n f : ℕ}

/-- In one iteration advance the root candidate, and double the current
powers until the word length and the repetition logarithm are sufficient. -/
structure Params where
  root : ℕ
  bits : ℕ
  capB : ℕ
  log : ℕ
  capL : ℕ
  ticks : ℕ
deriving Repr

def setup (n f : ℕ) (four : Bool) : ℕ → Params
  | 0 => ⟨0,0,1,0,1,6⟩
  | i+1 =>
    let z := setup n f four i
    let q := z.root*z.root
    let v := if four then q*z.root else q
    ⟨if v < n*f then z.root+1 else z.root,
     if z.capB < n then z.bits+1 else z.bits,
     if z.capB < n then 2*z.capB else z.capB,
     if z.capL < n+1 then z.log+1 else z.log,
     if z.capL < n+1 then 2*z.capL else z.capL,z.ticks+24⟩

theorem advance_root (n f i : ℕ) (four : Bool) :
    (setup n f four i).root = min i (scale n f four) := by
  induction i with
  | zero => simp [setup]
  | succ i ih =>
    have eq (x : ℕ) : (if four then x*x*x else x*x) = x^power four := by
      cases four <;> simp [power,pow_succ]
    simp only [setup,ih,eq]
    obtain ⟨lo,lt⟩ := scale_exact n f four
    by_cases l : i < scale n f four
    · rw [min_eq_left l.le,ite_eq_left (lt i l),min_eq_left l]
    rw [min_eq_right (by omega),ite_eq_right (not_lt_of_ge lo),min_eq_right (by omega)]

theorem advance_log (a i : ℕ) :
    let j := min i (Nat.clog 2 a)
    (if 2^j < a then j+1 else j) = min (i+1) (Nat.clog 2 a) ∧
    (if 2^j < a then 2*2^j else 2^j) = 2^min (i+1) (Nat.clog 2 a) := by
  dsimp only
  by_cases e : i < Nat.clog 2 a
  · have z : 2^i < a := lt_of_not_ge (fun h => e.not_ge (Nat.clog_le_of_le_pow h))
    rw [min_eq_left e.le, ite_eq_left z, ite_eq_left z,min_eq_left e,pow_succ']
    exact ⟨rfl,rfl⟩
  have z := not_lt_of_ge (Nat.le_pow_clog (by decide : 1 < 2) a)
  rw [min_eq_right (by omega),ite_eq_right z,ite_eq_right z,min_eq_right (by omega)]
  exact ⟨rfl,rfl⟩

theorem logs (n f i : ℕ) (four : Bool) :
    let z := setup n f four i
    z.bits = min i (width n) ∧ z.capB = 2^min i (width n) ∧
    z.log = min i (Nat.clog 2 (n+1)) ∧ z.capL = 2^min i (Nat.clog 2 (n+1)) ∧
    z.ticks = 6+i*24 := by
  induction i with
  | zero => simp [setup]
  | succ i ih =>
    obtain ⟨a,b,c,d,e⟩ := ih
    simp only [setup,a,b,c,d,e,width]
    exact ⟨(advance_log n i).1,(advance_log n i).2,(advance_log (n+1) i).1,
      (advance_log (n+1) i).2,by omega⟩

theorem root_le (four : Bool) (hfn : f ≤ n) : scale n f four ≤ n := by
  by_contra! lt
  have h := (scale_exact n f four).2 n lt
  cases four <;> simp [power,pow_succ] at h
  · exact (Nat.mul_le_mul_left n hfn).not_gt h
  exact (le_trans (Nat.mul_le_mul_left n hfn)
    (Nat.le_mul_of_pos_right _ (show 0 < n by by_contra! a;rw [show n=0 by omega] at h;simp at h))).not_gt h

def slots (n f : ℕ) (z : Params) := 4*(n*z.root/f+1)*(z.log*(6*f))

theorem ready (four : Bool) (hfn : f ≤ n) :
    let z := setup n f four n
    z.root + f = degree n f four ∧ z.bits = width n ∧
      slots n f z = count n f four ∧ z.ticks = 6+n*24 := by
  obtain ⟨a,_,c,_,e⟩ := logs n f n four
  have l : Nat.clog 2 (n+1) ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
  have b : width n ≤ n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  rw [min_eq_right l] at c
  rw [min_eq_right b] at a
  have eq := advance_root n f n four
  rw [min_eq_right (root_le four hfn)] at eq
  dsimp only
  exact ⟨by rw [eq]; rfl,a,by unfold slots;rw [eq,c];rfl,e⟩

theorem slots_le (four : Bool) (hfn : f ≤ n) :
    count n f four ≤ 4*(n*n+1)*(n*(6*n)) := by
  have l : Nat.clog 2 (n+1) ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
  have r := root_le four hfn
  have a := (Nat.div_le_self (n*scale n f four) f).trans (Nat.mul_le_mul_left n r)
  unfold count block rounds
  gcongr
end VFTEmulators.Fast
