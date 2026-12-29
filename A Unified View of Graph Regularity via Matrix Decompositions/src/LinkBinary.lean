import TrialRuntime
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
inductive Bin where
  | start (w a : ℕ) (d : Bool) (s : Store)
  | half (w a q : ℕ) (d : Bool) (s : Store)
  | back (s m : Store)
  | done (m : Store)
def binary : Box (ℕ × ℕ) Store where
  S := Bin
  start p := .start p.1 p.2 true []
  step
    | .start 0 0 _ s => some (.back s [.inl false])
    | .start (w+1) a d s => some (.half w a 0 d s)
    | .half w (a+2) q d s => some (.half w a (q+1) d s)
    | .half w 1 q d s => some (.start w q false (.inr (true,d)::s))
    | .half w 0 q d s => some (.start w q false (.inr (false,d)::s))
    | .back (x::s) m => some (.back s (x::m))
    | .back [] m => some (.done m)
    | _ => none
  out
    | .done m => some m
    | _ => none
theorem halfT (w a q : ℕ) (d : Bool) (s : Store) :
    Within binary.step (a/2+1) (Bin.half w a q d s)
      (.start w (a/2+q) false (.inr (decide (a%2=1),d)::s)) := by
  induction a using Nat.twoStepInduction generalizing q with
  | zero => rw [show 0/2+q=q by omega];exact .one rfl
  | one => rw [show 1/2+q=q by omega];exact .one rfl
  | more a ih _ =>
    rw [show (a+2)/2=a/2+1 by omega,show (a+2)%2=a%2 by omega,
      show a/2+1+q=a/2+(q+1) by omega]
    exact .cons rfl (ih (q+1))
theorem bitsT (w a D : ℕ) (ha : a ≤ D) (hw : a < 2^w) (d : Bool) (s : Store) :
    Within binary.step (w*(D+2)+1) (Bin.start w a d s)
      (.back ((digits w a d.toNat).reverse++s) [.inl false]) := by
  induction w generalizing a d s with
  | zero =>
    simp only [pow_zero] at hw
    rw [show a=0 by omega,zero_mul]
    exact .one rfl
  | succ w ih =>
    have u := halfT w a 0 d s
    rw [add_zero] at u
    have v := ih (a/2) (by omega) (Machine.half hw) false (.inr (decide (a%2=1),d)::s)
    rw [digits,List.reverse_cons,List.append_assoc,List.singleton_append,
      show decide (d.toNat%2=1)=d by cases d <;> rfl,show d.toNat/2=0 by cases d <;> rfl]
    rw [Nat.succ_mul]
    exact (Within.cons (f:=binary.step) (x:=Bin.start (w+1) a d s) rfl (u.trans v)).mono (by omega)
theorem backBits (s m : Store) :
    Within binary.step (s.length+1) (Bin.back s m) (.done (s.reverse++m)) := by
  induction s generalizing m with
  | nil => exact .one rfl
  | cons _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
def binaryTime (w D : ℕ) := w*(D+2)+1+(w+1)
theorem binaryT (w D : ℕ) (h : D < 2^w) :
    binary.Runs (binaryTime w D) (w,D) (record w ↑D) := by
  have u := bitsT w D D le_rfl h true []
  have v := backBits (digits w D 1).reverse [.inl false]
  rw [List.length_reverse,digits_length,List.reverse_reverse] at v
  rw [List.append_nil] at u
  have eq : record w ↑D = digits w D 1 ++ [.inl false] := by simp [record];exact decide_eq_false (by omega)
  rw [eq]
  exact ⟨_,u.trans v,rfl,rfl⟩
end GraphRegularity.Gate.Trial.Handoff
