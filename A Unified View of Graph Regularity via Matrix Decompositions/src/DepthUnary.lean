import AdaptiveMachine
namespace GraphRegularity.Gate.Depth.Unary
inductive State where
  | init (n r : ℕ) (x : Tape)
  | go (x : Tape) (v r : ℕ)
  | twice (x : Tape) (v r t : ℕ)
  | discard (v r : ℕ)
  | skip (v j : ℕ)
  | group (v j t : ℕ)
  | done (t : ℕ)
def step : State → Option State
  | .init (n+1) r x => some (.init n (r+5) x)
  | .init 0 r x => some (.go x 0 r)
  | .go (true::x) v (r+1) => some (.twice x v r 1)
  | .go (_::x) v r => some (.twice x v r 0)
  | .go [] v r => some (.discard v r)
  | .twice x (v+1) 0 t => some (.twice x v 0 (t+1))
  | .twice x (v+1) (r+1) t => some (.twice x v r (t+2))
  | .twice x 0 r t => some (.go x t r)
  | .discard v (r+1) => some (.discard v r)
  | .discard v 0 => some (.skip v 4)
  | .skip 0 _ => some (.done 0)
  | .skip (v+1) (j+1) => some (.skip v j)
  | .skip (v+1) 0 => some (.group v 3 0)
  | .group 0 _ t => some (.done t)
  | .group (v+1) (j+1) t => some (.group v j t)
  | .group (v+1) 0 t => some (.group v 4 (t+1))
  | .done _ => none
def cap (n : ℕ) := 4+5*n
theorem initT (x : Tape) (n r : ℕ) :
    Trace step (n+1) (.init n r x) (.go x 0 (r+5*n)) := by
  induction n generalizing r with
  | zero => rw [mul_zero]; exact .cons rfl (.refl _)
  | succ n ih => rw [show r+5*(n+1)=r+5+5*n by omega]; exact .cons rfl (ih _)
theorem twiceT (x : Tape) (v r t : ℕ) :
    Trace step (v+1) (.twice x v r t) (.go x (t+v+min v r) (r-v)) := by
  induction v generalizing r t with
  | zero => simp only [Nat.zero_min,Nat.sub_zero]; exact .cons rfl (.refl _)
  | succ v ih =>
    cases r with
    | zero =>
      rw [show t+(v+1)+min (v+1) 0 = t+1+v+min v 0 by omega,show 0-(v+1) = 0-v by omega]
      exact .cons rfl (ih 0 _)
    | succ r =>
      rw [show t+(v+1)+min (v+1) (r+1) = t+2+v+min v r by omega, Nat.succ_sub_succ]
      exact .cons rfl (ih _ _)
theorem digit (x : Tape) (c v : ℕ) (b : Bool) :
    Within step (c+1+1) (.go (b::x) (min v c) (c-v))
      (.go x (min (b.toNat+2*v) c) (c-(b.toNat+2*v))) := by
  have h := Nat.min_le_right v c
  have hz : ∀ r t, Within step (c+1) (.twice x (min v c) r t)
      (.go x (t+min v c+min (min v c) r) (r-min v c)) :=
    fun r t => (Within.exactT (twiceT x _ r t)).mono (by omega)
  cases b with
  | false =>
    have u := hz (c-v) 0
    rw [show 0+min v c+min (min v c) (c-v) = min (0+2*v) c by omega,
      show c-v-min v c = c-(0+2*v) by omega] at u
    exact .cons rfl u
  | true =>
    cases e : c-v with
    | zero =>
      have u := hz 0 0
      rw [show 0+min v c+min (min v c) 0 = min (1+2*v) c by omega,
        show 0-min v c = c-(1+2*v) by omega] at u
      exact .cons rfl u
    | succ r =>
      have u := hz r 1
      rw [show 1+min v c+min (min v c) r = min (1+2*v) c by omega,
        show r-min v c = c-(1+2*v) by omega] at u
      exact .cons rfl u
end GraphRegularity.Gate.Depth.Unary
