import KeySixteen
namespace GraphRegularity.Gate.Balanced
open Key.Post
inductive State where
  | init (x n i m r : ℕ)
  | grow (n i m r c : ℕ)
  | twice (n i m r c t : ℕ)
  | call (n i m c : ℕ) (l : Tape) (p : Prog)
  | split (n i m c t : ℕ) (l : Tape) (p : Prog)
  | pop (n i m c : ℕ) (both : Bool) (l : Tape) (p : Prog)
  | back (n i : ℕ) (l : Tape) (p : Prog)
  | idx (n i t : ℕ) (l : Tape) (p : Prog)
  | dim (n i t : ℕ) (l : Tape) (p : Prog)
  | done (n : ℕ) (p : Prog)
def step : State → Option State
  | .init (x+1) n i m r => some (.init x (n+1) (i+1) (m+1) (r+1))
  | .init 0 n i m (r+1) => some (.grow n i m r 1)
  | .grow n i m 0 c => some (.call n i m c [] [])
  | .grow n i m (r+1) c => some (.twice n i m (r+1) c 0)
  | .twice n i m r (c+1) t => some (.twice n i m (r-1) c (t+2))
  | .twice n i m r 0 t => some (.grow n i m r t)
  | .call n (i+1) 1 1 l p => some (.idx n i 0 l (.sep::p))
  | .call n i m (c+2) l p => some (.split n i m (c+2) 0 (false::l) p)
  | .split n i (m+1) (c+2) t l p => some (.split n i m c (t+1) (true::l) p)
  | .split n i 0 (c+2) t l p => some (.split n i 0 c (t+1) l p)
  | .split n i 0 0 t l p => some (.pop n i 0 t false l p)
  | .split n i (m+1) 0 t l p => some (.call n i (m+1) t l (.fork::p))
  | .pop n i m c b (true::l) p => some (.pop n i (m+1) (c+b.toNat) b l p)
  | .pop n i m c _ (false::l) p => some (.call n i m c l p)
  | .idx n (i+1) t l p => some (.idx n i (t+1) l (.bit::p))
  | .idx n 0 t l p => some (.dim n t 0 l (.sep::p))
  | .dim (n+1) i t l p => some (.dim n i (t+1) l (.bit::p))
  | .dim 0 i t l p => some (.back t i l (.leaf::p))
  | .back n i (x::l) p => some (.pop n i 0 0 true (x::l) p)
  | .back n 0 [] p => some (.done n p)
  | _ => none
def pending (k : ℕ) (l : Tape) := List.replicate k true ++ false::l
variable (n i m c t : ℕ) (l : Tape) (p : Prog)
theorem popT (b : Bool) (k : ℕ) :
    Within step (k+1) (.pop n i m c b (pending k l) p)
      (.call n i (m+k) (c+k*b.toNat) l p) := by
  induction k generalizing m c with
  | zero => rw [zero_mul,add_zero];exact .one rfl
  | succ k ih =>
    rw [pending,List.replicate_succ,List.cons_append,← pending,show m+(k+1)=m+1+k by omega,
      show c+(k+1)*b.toNat = c+b.toNat+k*b.toNat by ring]
    exact .cons rfl (ih _ _)
theorem idxT :
    Within step (i+1) (.idx n i t l p)
      (.dim n (t+i) 0 l (.sep::(List.replicate i .bit ++ p))) := by
  induction i generalizing t p with
  | zero => exact .one rfl
  | succ i ih =>
    rw [show t+(i+1)=t+1+i by omega,List.replicate_add,List.append_assoc]
    exact .cons rfl (ih _ _)
theorem dimT :
    Within step (n+1) (.dim n i t l p)
      (.back (t+n) i l (.leaf::(List.replicate n .bit ++ p))) := by
  induction n generalizing t p with
  | zero => exact .one rfl
  | succ n ih =>
    rw [show t+(n+1)=t+1+n by omega,List.replicate_add,List.append_assoc]
    exact .cons rfl (ih _ _)
end GraphRegularity.Gate.Balanced
