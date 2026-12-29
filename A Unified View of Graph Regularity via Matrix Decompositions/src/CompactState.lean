import OrbitRead
namespace GraphRegularity.Gate.Compact
open Machine
def span (x : ℚ) := Nat.log 2 (max x.num.natAbs x.den)+1
def encode (x : ℚ) := record (span x) x
def pack (l : List ℚ) := l.flatMap encode
theorem fit (x : ℚ) : Fits (span x) (rep x) := by
  have a := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (max x.num.natAbs x.den)
  exact ⟨lt_of_le_of_lt (le_max_left _ _) a,lt_of_le_of_lt (le_max_right _ _) a⟩
theorem minimal {x : ℚ} {w : ℕ} (h : Fits w (rep x)) : span x ≤ w := by
  have t := x.den_pos
  exact Nat.log_lt_of_lt_pow (by omega : max x.num.natAbs x.den ≠ 0) (max_lt h.1 h.2)
def blanks (k : ℕ) : Store := List.replicate k (.inr (false,false))
theorem extend (w a b k : ℕ) (ha : a < 2^w) (hb : b < 2^w) :
    digits (w+k) a b = digits w a b ++ blanks k := by
  induction w generalizing a b with
  | zero =>
    rw [pow_zero] at ha hb
    rw [show a=0 by omega,show b=0 by omega,zero_add,digits,List.nil_append]
    clear ha hb
    induction k with
    | zero => rfl
    | succ k h => rw [digits,blanks,List.replicate_succ,← blanks];exact congrArg _ h
  | succ w ih =>
    rw [Nat.succ_add,digits,digits,ih _ _ (Machine.half ha) (Machine.half hb)]
    rfl
inductive State where
  | next (w : ℕ) (s t : Store)
  | take (u k : ℕ) (s t : Store)
  | pad (u k : ℕ) (s t : Store) (z : Bool)
  | restore (k w : ℕ) (s t : Store)
  | flip (w : ℕ) (t a : Store)
  | done (w : ℕ) (a : Store)
def step : State → Option State
  | .next w [] t => some (.flip w t [])
  | .next w (x::s) t => some (.take w 0 (x::s) t)
  | .take (u+1) k (.inr v::s) t => some (.take u (k+1) s (.inr v::t))
  | .take u k (.inl z::s) t => some (.pad u k s t z)
  | .pad (u+1) k s t z => some (.pad u (k+1) s (.inr (false,false)::t) z)
  | .pad 0 k s t z => some (.restore k 0 s (.inl z::t))
  | .restore (k+1) w s t => some (.restore k (w+1) s t)
  | .restore 0 w s t => some (.next w s t)
  | .flip w (x::t) a => some (.flip w t (x::a))
  | .flip w [] a => some (.done w a)
  | _ => none
variable (u k w : ℕ) (s t : Store) (z : Bool)
theorem takeT (d a b : ℕ) :
    Within step (d+1) (.take (u+d) k (digits d a b ++ .inl z::s) t)
      (.pad u (k+d) s ((digits d a b).reverse ++ t) z) := by
  induction d generalizing a b k t with
  | zero => cases u <;> exact .one rfl
  | succ d ih =>
    rw [digits,List.reverse_cons,List.append_assoc,List.singleton_append,show k+(d+1)=k+1+d by omega]
    exact .cons rfl (ih _ _ _ _)
theorem padT :
    Within step (u+1) (.pad u k s t z)
      (.restore (k+u) 0 s (.inl z::((blanks u).reverse ++ t))) := by
  induction u generalizing k t with
  | zero => exact .one rfl
  | succ u ih =>
    rw [show k+(u+1)=k+1+u by omega,blanks,List.replicate_succ,List.reverse_cons,List.append_assoc,
      List.singleton_append]
    exact .cons rfl (ih _ _)
theorem restoreT :
    Within step (k+1) (.restore k w s t) (.next (w+k) s t) := by
  induction k generalizing w with
  | zero => exact .one rfl
  | succ k ih =>
    rw [show w+(k+1)=w+1+k by omega]
    exact .cons rfl (ih _)
theorem flipT (a : Store) :
    Within step (t.length+1) (.flip w t a) (.done w (t.reverse ++ a)) := by
  induction t generalizing a with
  | nil => exact .one rfl
  | cons _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
end GraphRegularity.Gate.Compact
