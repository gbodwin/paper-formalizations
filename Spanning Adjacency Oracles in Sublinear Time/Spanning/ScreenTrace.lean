import Spanning.ScreenRun
import Mathlib.Algebra.BigOperators.Fin

namespace Spanning.Screen
open Finset
variable {n p q k d L : ℕ} {A B : Type}

def widen (r : ℕ) : {p : ℕ} → Tree n A p → Tree n A (p+r)
  | _, .done a => .done a
  | _, .call x k => (Nat.succ_add _ r).symm ▸ Tree.call x (fun i => widen r (k i))

theorem cast_run (I : Input n) (t : Tree n A p) (e : p = q) :
    Tree.run I (e ▸ t : Tree n A q) = Tree.run I t := by
  subst q
  rfl

theorem widen_run (I : Input n) (r : ℕ) (t : Tree n A p) :
    ((widen r t).run I).1 = (t.run I).1 := by
  induction t with
  | done => rfl
  | call x _ ih =>
    rw [widen,cast_run]
    exact ih (I.reply x)

def chain (f : A → Tree n B p) : {q : ℕ} → Tree n A q → Tree n B (p+q)
  | j, .done a => widen j (f a)
  | _, .call x k => .call x (fun r => chain f (k r))

theorem chain_run (I : Input n) (f : A → Tree n B p) (t : Tree n A q) :
    ((chain f t).run I).1 = ((f (t.run I).1).run I).1 := by
  induction t with
  | done => exact widen_run ..
  | call x _ ih => exact ih (I.reply x)

def one : Pair n → Tree n Bool 1
  | (.inl v,.inl w) => .call (.matrix v w) fun r => .done (r == 1)
  | _ => .done false

theorem one_run (I : Input n) (x : Pair n) : ((one x).run I).1 = probe I x := by
  rcases x with ⟨v|v,w|w⟩ <;> try rfl
  simp [one,probe,Tree.run,Input.reply]

def anyPair : {k : ℕ} → (Fin k → Pair n) → Tree n Bool k
  | 0, _ => .done false
  | k+1, x => chain (p := k) (fun b => if b then .done true else
      anyPair (fun j : Fin k => x j.succ)) (one (x 0))

theorem any_run (I : Input n) (x : Fin k → Pair n) :
    ((anyPair x).run I).1 = true ↔ ∃ j, probe I (x j) = true := by
  induction k with
  | zero => simp [anyPair,Tree.run]
  | succ k ih =>
    rw [anyPair,chain_run,one_run,Fin.exists_fin_succ]
    cases h : probe I (x 0) <;> simp [Tree.run,ih]

def transform (f : A → B) : {p : ℕ} → Tree n A p → Tree n B p
  | _, .done a => .done (f a)
  | _, .call x k => .call x (fun r => transform f (k r))

theorem transform_run (I : Input n) (f : A → B) (t : Tree n A p) :
    ((transform f t).run I).1 = f (t.run I).1 := by
  induction t with
  | done => rfl
  | call x _ ih => exact ih (I.reply x)

def tally : {L : ℕ} → Sample n d L → Tree n ℕ (d*4*L)
  | 0, _ => .done 0
  | L+1, x => chain (p := d*4*L) (fun b : Bool =>
      transform (fun z : ℕ => b.toNat+z)
        (tally (fun i : Fin L => x i.succ))) (anyPair (x 0))

theorem tally_run (I : Input n) (x : Sample n d L) :
    ((tally x).run I).1 = ∑ i, (liveTrial I (x i)).toNat := by
  induction L with
  | zero => simp [tally,Tree.run]
  | succ L ih =>
    have a : ((anyPair (x 0)).run I).1 = liveTrial I (x 0) := by
      rw [Bool.eq_iff_iff,any_run,liveTrial,decide_eq_true_eq]
    rw [tally,chain_run,a,transform_run,ih,Fin.sum_univ_succ]

def plan (x : Sample n d L) : Tree n Bool (d*4*L) :=
  transform (fun k => decide (L ≤ 2*k)) (tally x)

theorem realize (I : Input n) (x : Sample n d L) :
    ((plan x).run I).1 = run I x := by
  rw [plan,transform_run,tally_run,run,poll,card_filter]
  congr 3
  apply sum_congr rfl
  intro i _
  cases liveTrial I (x i) <;> rfl

theorem charged (I : Input n) (x : Sample n d (reps n)) :
    ((plan x).run I).2 + (Nat.clog 2 n+Nat.clog 2 n)*(d*4)*reps n ≤ price n d := by
  unfold price
  linarith only [Tree.cost I (plan x), Nat.zero_le (d*reps n)]

end Spanning.Screen
