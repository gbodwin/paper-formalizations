import Directed.TieBatch
namespace Directed.Ties
open Finset Adaptive Fair Maker
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (s : Policy V) (past : List (Finset V)) (log : Log V)
    {P : Finset (Pair V)} {U : Finset V} {B L : ℚ} {w : Family V} {ρ : ℝ}
    {cmp : ℚ → ℚ → Bool}

open Online Witness

def cached (cmp : ℚ → ℚ → Bool) (P : Finset (Pair V)) (U : Finset V) (w : Family V) (B : ℚ) :=
  let z := cache P (propose s past log P U w B)
  if cmp (weight P U w) (weight P U z) then (z,4*B) else (w,B)

theorem same (cmp : ℚ → ℚ → Bool) (P : Finset (Pair V)) (U : Finset V) (w : Family V) (B : ℚ) :
    cached s past log cmp P U w B = refresh s past log cmp P U w B := by
  simp only [cached,cache_eq,refresh]

def follow (cmp : ℚ → ℚ → Bool) :
    ℕ → Log V → Finset (Pair V) → Finset V → Family V → ℚ → Runner (Finset V)
  | 0,_,_,U,_,_ => done U
  | n+1,h,P,U,w,B =>
    if live : P.Nonempty then
      let e := cached s past h cmp P U w B
      tick P.card (Online.chain (sample (demand P live)) fun j =>
        let f := Program.metric G (e.1 j.val) j.val.1
        Online.chain (sample (sampler (e.1 j.val) f)) fun t =>
          let Y := hit U (e.1 j.val) f t
          follow cmp n ((j.val,Y)::h) (P.erase j.val) (U \ Y) e.1 e.2)
    else done U

def calls : ℕ → ℕ
  | 0 => 0
  | n+1 => (n+1) + calls n

theorem twice (n : ℕ) : 2*calls n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [calls,Nat.mul_add,ih]; ring

theorem models (cmp : ℚ → ℚ → Bool) (n : ℕ) (e : P.card = n) :
    Models (follow G s past cmp n log P U w B) (play G s past cmp n log P U w B) (calls n) := by
  induction n generalizing log P U w B with
  | zero => exact atom _ _
  | succ n ih =>
    have live := card_pos.mp (show 0 < P.card by omega)
    rw [follow,play,dite_eq_left live,dite_eq_left live,calls,same]
    apply Models.pay _ e.le
    apply observe
    intro j
    apply observe
    intro t
    apply ih
    rw [card_erase_of_mem j.property,e]
    rfl

def once (L : ℚ) :=
  let P := initial G L
  follow G s past (logarithmic (Fintype.card V)) P.card [] P univ (fun _ _ => 1/L) (1/L)

def series (L : ℚ) : ℕ → List (Finset V) → Runner (List (Finset V))
  | 0,_ => done []
  | k+1,a => Online.chain (once G s a L) fun x =>
    Online.chain (series L k (x::a)) fun xs => done (x::xs)

theorem series_spec (L : ℚ) (k : ℕ) :
    Models (series G s L k past) (batch G s L k past) (k*calls (initial G L).card) := by
  induction k generalizing past with
  | zero => exact atom _ _
  | succ k ih =>
    rw [series,batch,Nat.succ_mul,add_comm]
    have e : Models (once G s past L) (one G s past L) (calls (initial G L).card) :=
      models G s past [] _ _ rfl
    apply e.thenDo
    intro x
    exact (ih (x::past)).thenDo (n:=0) (fun _ => atom _ _)

def online (L : ℚ) (C : ℕ) :=
  Online.chain (series G s L (rounds (Fintype.card V)*C) []) fun xs => done (answer xs)

theorem online_spec (L : ℚ) (C : ℕ) :
    Models (online G s L C) (code G s L C) (rounds (Fintype.card V)*C*calls (initial G L).card) :=
  (series_spec G s [] L _).thenDo (n:=0) fun _ => atom _ _
end Directed.Ties
