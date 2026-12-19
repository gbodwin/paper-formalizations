import DirectedFlowCutGap.StateFieldWire

/-! One tag per element. The decoder can be given the bit length of the
remaining input as fuel, even if it contains more frames. -/
namespace DirectedFlowCutGap.StateSequenceWire
open BinaryArithmetic (Bits)
variable {A : Type}

def put (field : A → Bits → Bits) : List A → Bits → Bits
  | [],r => false :: r
  | a :: xs,r => true :: field a (put field xs r)

def getFuel (read : Bits → Option (A × Bits)) : ℕ → Bits → Option (List A × Bits)
  | _,false :: r => some ([],r)
  | n+1,true :: s => do
    let (a,r) ← read s
    let (xs,t) ← getFuel read n r
    return (a :: xs,t)
  | _,_ => none

def get (read : Bits → Option (A × Bits)) (s : Bits) := getFuel read s.length s

theorem decode {write : A → Bits → Bits} {read : Bits → Option (A × Bits)}
    (ok : ∀ a r, read (write a r) = some (a,r))
    (grows : ∀ a r, r.length ≤ (write a r).length)
    (l : List A) (r : Bits) : get read (put write l r) = some (l,r) := by
  have aux (k : ℕ) (room : (put write l r).length ≤ k) :
      getFuel read k (put write l r) = some (l,r) := by
    induction l generalizing k with
    | nil => cases k <;> rfl
    | cons a xs ih =>
      rw [put,List.length_cons] at room
      cases k with
      | zero => omega
      | succ k =>
        have tail := ih k ((grows a _).trans (Nat.le_of_succ_le_succ room))
        simp [getFuel,put,ok,tail]
  exact aux _ le_rfl

theorem estimate {write : A → Bits → Bits} {cost : A → ℕ}
    (fit : ∀ a r, (write a r).length+1 ≤ cost a+r.length)
    (l : List A) (r : Bits) :
    (put write l r).length ≤ (l.map cost).sum + 1 + r.length := by
  induction l with
  | nil => simp [put]
  | cons a xs ih =>
    have next := fit a (put write xs r)
    rw [put,List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem linear {write : A → Bits → Bits} {cost : A → ℕ}
    (fit : ∀ a r, (write a r).length ≤ 2*cost a+r.length)
    (positive : ∀ a, 1 ≤ cost a)
    (l : List A) (r : Bits) :
    (put write l r).length ≤ 3*(l.map cost).sum + 1 + r.length := by
  induction l with
  | nil => simp [put]
  | cons a xs ih =>
    have next := fit a (put write xs r)
    have pos := positive a
    rw [put,List.length_cons,List.map_cons,List.sum_cons]
    omega

end DirectedFlowCutGap.StateSequenceWire
