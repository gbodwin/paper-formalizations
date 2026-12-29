import Deadline
namespace Directed.Serial
abbrev Word := List Bool
def bit (b : Bool) : ℕ := if b then 1 else 0
def value : Word → ℕ
 | [] => 0
 | b::t => bit b + 2*value t

def cell (x y c : Bool) :=
  let p := xor x y
  (xor p c, (x && y) || (p && c))

theorem cell_eq (x y c : Bool) :
    bit (cell x y c).1 + 2*bit (cell x y c).2 = bit x + bit y + bit c := by
  cases x <;> cases y <;> cases c <;> rfl

/-- A full adder uses two XOR, two AND and an OR. -/
def add : Word → Word → Bool → Word × ℕ
 | x::xs,y::ys,c =>
    let z := cell x y c
    let a := add xs ys z.2
    (z.1::a.1,5+a.2)
 | _,_,_ => ([],0)

theorem add_spec (a b : Word) (c : Bool) (h : a.length = b.length)
    (fit : value a + value b + bit c < 2^a.length) :
    let r := add a b c
    r.1.length = a.length ∧ value r.1 = value a + value b + bit c ∧ r.2 = 5*a.length := by
  induction a generalizing b c with
  | nil =>
    have e : b = [] := List.length_eq_zero_iff.mp h.symm
    subst b
    simp [add,value] at fit ⊢
    omega
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp only [value,List.length_cons,pow_succ] at fit
      have u := cell_eq x y c
      have lim : value xs + value ys + bit (cell x y c).2 < 2^xs.length := by omega
      obtain ⟨r,s,k⟩ := ih ys (cell x y c).2 h lim
      simp only [add,List.length_cons,value]
      exact ⟨by omega,by omega,by omega⟩

def zero (w : ℕ) := List.replicate w false
def unit (w : ℕ) := true::zero w

theorem zero_spec (w : ℕ) : (zero w).length = w ∧ value (zero w) = 0 := by
  constructor
  · simp [zero]
  induction w with
  | zero => rfl
  | succ w ih =>
    change value (false::zero w) = _
    simp [value,ih,bit]

def times (x : Word) : ℕ → Word × ℕ
 | 0 => (zero x.length,0)
 | n+1 =>
   let p := times x n
   let a := add x p.1 false
   (a.1,p.2+a.2)

theorem times_spec (x : Word) (n : ℕ) (h : n * value x < 2^x.length) :
    let r := times x n
    r.1.length = x.length ∧ value r.1 = n*value x ∧ r.2 = n*(5*x.length) := by
  induction n with
  | zero => simp [times,zero_spec]
  | succ n ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨l,v,g⟩ := ih (by omega)
    obtain ⟨a,b,c⟩ := add_spec x (times x n).1 false l.symm (by simp [v,bit]; omega)
    simp only [times,Nat.succ_mul n]
    exact ⟨a,by simp [b,v,bit,add_comm],by rw [g,c]⟩
end Directed.Serial
