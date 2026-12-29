import TreeBuild
import TreeCap
namespace GraphRegularity.Gate.Balanced
open Key.Post TableRun
def tree (n : ℕ) [NeZero n] := make (0 : Fin n) (Key.vs n)
def budget (n : ℕ) := setup n+(2*(2*n)*(4*n+8)+1)
theorem generate (n : ℕ) [NeZero n] :
    Within step (budget n) (start n) (.done n (code (tree n))) := by
  have a := boot n
  have g : Range 0 (Key.vs n) := by intro j h;simp [Key.vs]
  have h := build (0 : Fin n) (Nat.clog 2 n) 0 _ g
    (by rw [Key.vs,List.length_finRange]; exact NeZero.pos n)
    (by rw [Key.vs,List.length_finRange];exact Nat.le_pow_clog (by decide) n) (cap n) [] []
  rw [show (Key.vs n).length = n by simp [Key.vs],zero_add,List.append_nil] at h
  have e : tree n = splitTree 0 (Nat.clog 2 n) (Key.vs n) := by simp [tree,make,Key.vs]
  rw [e]
  refine a.trans ((h.mono ?_).trans (.one rfl))
  unfold cost
  exact Nat.mul_le_mul_right _ (by have u := cap n;omega)
theorem valid (n : ℕ) [NeZero n] :
    Dynamic.Valid (tree n) ∧ Dynamic.nodes (tree n) = Finset.univ ∧
      Dynamic.height (tree n) ≤ Nat.clog 2 n := by
  have a := make_ok (0 : Fin n) (Key.vs n) (List.nodup_finRange _) (Key.Finish.fullList n)
  rw [Fintype.card_fin] at a
  exact a

namespace Route
inductive State where
  | beginTree (r : ℕ) (s : Store) (d : Rows) (g : Tape) (t : Balanced.State)
  | count (n r k : ℕ) (s : Store) (d : Rows) (g : Tape) (p : Prog)
  | run (y : Key.Finish.State)
def step (m b : Bool) : State → Option State
  | .beginTree r s d g t =>
    match Balanced.step t with
    | some u => some (.beginTree r s d g u)
    | none => match t with
      | .done n p => some (.count n r 0 s d g p)
      | _ => none
  | .count n (r+1) k s d g p => some (.count n r (k+2) s d g p)
  | .count n 0 k s d g p =>
    some (.run (.tree g (.next (Addr.put (Addr.fresh n) .q k) s d p [])))
  | .run y => (Key.Finish.step m b y).map .run
def beginWith (n r : ℕ) (s : Store) (d : Rows) (g : Tape) :=
  State.beginTree r s d g (start n)
theorem count (m b : Bool) (n r k : ℕ) (s : Store) (d : Rows) (g : Tape) (p : Prog) :
    Within (step m b) (r+1) (.count n r k s d g p)
      (.run (.tree g (.next (Addr.put (Addr.fresh n) .q (k+r*2)) s d p []))) := by
  induction r generalizing k with
  | zero => rw [zero_mul,add_zero];exact .one rfl
  | succ r ih =>
    rw [show k+(r+1)*2=k+2+r*2 by omega]
    exact .cons rfl (ih _)
def time (n r B D : ℕ) := budget n+(r+1+1)+Key.Finish.time n r B D
open Machine Key
theorem run {n r B D : ℕ} [NeZero n] (C : Fin r → Cut (Fin n)) (m b : Bool)
    {w : DistQ n} (h : Key.Input B D w) (g : Fin n → Fin n → Bool) :
    let T := Finish.victor m b g (TableRun.build w C D (tree n)).1
    (Trace.advance (step m b))^[time n r B D]
      (beginWith n r (mem B w D) (fields C) (Finish.graph g)) =
      .run (Finish.over C w B D (.done (Finish.graph g) (halves m n T.card) (mask (vs n) T))) := by
  intro T
  have a := (generate n).lift (g:=step m b) (.beginTree r (mem B w D) (fields C) (Finish.graph g))
    (by intro i j e;simp only [step,e])
  have u := count m b n r 0 (mem B w D) (fields C) (Finish.graph g) (code (tree n))
  rw [zero_add] at u
  have t := (Within.fromRun (Finish.execute C m b h _ (valid n).1 g)).lift
    (g:=step m b) State.run (by intro i j e;simp only [step,e,Option.map_some])
  exact ((a.trans (.cons rfl u)).trans t).run rfl
end Route
end GraphRegularity.Gate.Balanced
