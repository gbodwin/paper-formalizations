import Cost.Unary
namespace Directed.Serial
open Fair Online
variable {X : Type} {m : ℕ}

/-- Subtract by cancelling two initial unary marks at a time. -/
def cancel : Unary → Unary → Unary × ℕ
 | [],_ => ([],1)
 | u::s,[] => (u::s,1)
 | _::s,_::t =>
   let z := cancel s t
   (z.1,1+z.2)

theorem cancel_spec (s t : Unary) :
    (cancel s t).1.length = s.length - t.length ∧ (cancel s t).2 ≤ t.length+1 := by
  induction s generalizing t with
  | nil => simp [cancel]
  | cons x s ih =>
    cases t with
    | nil => simp [cancel]
    | cons y t =>
      have := ih t
      simp only [cancel,List.length_cons]
      omega

inductive Panel (X : Type) where
 | leaf (v : X)
 | split (a b : Unary) (l r : Panel X)

def decode : Panel X → Code X
 | .leaf v => .emit v
 | .split a b l r => .fork ((a.length:ℚ)/b.length) (decode l) (decode r)

def bounded (m : ℕ) : Panel X → Prop
 | .leaf _ => True
 | .split a b l r =>
    a.length ≤ b.length ∧ 0 < b.length ∧ b.length ≤ m ∧ bounded m l ∧ bounded m r

def step (a b : Unary) (l r : Panel X) (bitIn : Bool) :=
  let x := a ++ a
  let p := cancel x b
  let c := if p.1.isEmpty then
       (if bitIn then r else .split x b l r)
    else (if bitIn then .split p.1 b l r else l)
  (c,a.length+p.2+2)

theorem step_spec {a b : Unary} {l r : Panel X}
    (h : bounded m (.split a b l r)) (u : Bool) :
    let e := step a b l r u
    bounded m e.1 ∧ decode e.1 = (decode (.split a b l r)).step u ∧ e.2 ≤ 2*m+3 := by
  obtain ⟨ab,pos,bm,hl,hr⟩ := h
  have bp : (0:ℚ) < b.length := by positivity
  have d : 2*((a.length:ℚ)/b.length) ≤ 1 ↔ a.length+a.length ≤ b.length := by
    rw [← mul_div_assoc,div_le_iff₀ bp,one_mul,two_mul]
    exact_mod_cast Iff.rfl
  obtain ⟨len,fee⟩ := cancel_spec (a++a) b
  rw [List.length_append] at len
  have e : (cancel (a++a) b).1.isEmpty = true ↔ a.length+a.length ≤ b.length := by
    rw [List.isEmpty_iff,← List.length_eq_zero_iff,len,Nat.sub_eq_zero_iff_le]
  simp only [step,decode,Code.step,d,e]
  by_cases low : a.length+a.length ≤ b.length
  · simp only [low,↓reduceIte]
    cases u
    · simp only [Bool.false_eq_true,↓reduceIte,bounded,decode,List.length_append,Nat.cast_add]
      refine ⟨⟨low,pos,bm,hl,hr⟩,?_,by omega⟩
      rw [← two_mul,mul_div_assoc]
    exact ⟨hr,rfl,by omega⟩
  simp only [low,↓reduceIte]
  cases u
  · exact ⟨hl,rfl,by omega⟩
  simp only [↓reduceIte,bounded,decode]
  refine ⟨⟨by omega,pos,bm,hl,hr⟩,?_,by omega⟩
  rw [len,Nat.cast_sub (by omega),Nat.cast_add,← two_mul,sub_div,mul_div_assoc,div_self bp.ne']
end Directed.Serial
