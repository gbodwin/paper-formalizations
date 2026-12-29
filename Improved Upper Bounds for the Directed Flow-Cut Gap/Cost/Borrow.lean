import Cost.State
namespace Directed.Serial
def subtract : Word → Word → Bool → Word × Bool × ℕ
 | a::x,b::y,c =>
    let p := xor a b
    let borrow := ((!a) && b) || ((!p) && c)
    let r := subtract x y borrow
    ((xor p c)::r.1,r.2.1,7+r.2.2)
 | _,_,c => ([],c,0)

theorem sub_spec (x y : Word) (c : Bool) (e : x.length = y.length) :
    let r := subtract x y c
    r.1.length = x.length ∧ value r.1 + value y + bit c =
      value x + 2^x.length * bit r.2.1 ∧ r.2.2 = 7*x.length := by
  induction x generalizing y c with
  | nil =>
    have := List.length_eq_zero_iff.mp e.symm
    subst y
    simp [subtract,value]
  | cons a x ih =>
    cases y with
    | nil => simp at e
    | cons b y =>
      have s : bit (xor (xor a b) c) + bit b + bit c =
          bit a + 2*bit (((!a) && b) || ((!(xor a b)) && c)) := by
        cases a <;> cases b <;> cases c <;> rfl
      obtain ⟨l,m,q⟩ := ih y (((!a) && b) || ((!(xor a b)) && c)) (by simpa using e)
      simp only [subtract,List.length_cons,value,pow_succ]
      refine ⟨by omega,?_,by omega⟩
      linarith

theorem value_lt (x : Word) : value x < 2^x.length := by
  induction x with
  | nil => exact Nat.zero_lt_one
  | cons a x ih => cases a <;> simp only [value,bit,List.length_cons,pow_succ] <;> simp <;> omega

theorem cmp_spec {x y : Word} (e : x.length = y.length) :
    let r := subtract x y false
    r.1.length = x.length ∧ (r.2.1 = true ↔ value x < value y) ∧
    (value y ≤ value x → value r.1 + value y = value x) ∧ r.2.2 = 7*x.length := by
  obtain ⟨a,b,c⟩ := sub_spec x y false e
  have s := value_lt (subtract x y false).1
  rw [a] at s
  refine ⟨a,?_,?_,c⟩
  all_goals
    cases k : (subtract x y false).2.1 <;> simp [k,bit] at b ⊢ <;> omega

def pack : ℕ → ℕ → Word
 | 0,_ => []
 | w+1,a => decide (a%2=1) :: pack w (a/2)

theorem pack_spec {a w : ℕ} (h : a < 2^w) : (pack w a).length = w ∧ value (pack w a) = a := by
  induction w generalizing a with
  | zero => simp [pack,value]; omega
  | succ w ih =>
    rw [pow_succ] at h
    obtain ⟨l,v⟩ := ih (a:=a/2) (by omega)
    simp only [pack,List.length_cons,l,value,v,bit,decide_eq_true_eq,true_and]
    split <;> omega
end Directed.Serial
