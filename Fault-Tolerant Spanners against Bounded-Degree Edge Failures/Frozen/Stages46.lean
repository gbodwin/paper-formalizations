prelude
import Lottery46
namespace Bits46
open JointCover LocalGraph Branch38 Event38
variable {I A X : Type} [DecidableEq A]
    {p : A → Row I} {xs : List A} {d : I} {g : (A → I) → X} {z : X}
    {P : X → Prop} {a k D : Nat}

def coin (P Q : Nat) (_ : A) : Row Bool := [(P,true),(Q-P,false)]
theorem er_eq (n P Q : Nat) :
    ideal false (coin P Q) (allPairs n) = PairLaw.ER n P Q := by
  unfold PairLaw.ER ideal
  induction allPairs n with
  | nil => rfl
  | cons x xs ih =>
    rw [Tickets.law,Rounding.draw,ih]
    simp [coin,flat,PairLaw.toss,List.flatMap_append]
    rfl

def graphLaw (n P Q k : Nat) :=
  real false (coin P Q) (allPairs n) id (fun _ => false) k

theorem graph_ok {n N W a T P Q : Nat} (w : Window n N W a T P Q) (l : N^5 ≤ 2^k) :
    risk (graphLaw n P Q k) (Ready W a T) 2 (N^5) := by
  apply timed (a := 1) l
  have hh := virtual w
  rw [List.map_id,er_eq,fallback,ite_eq_right_iff.mpr (by intro hz;exact (Nat.ne_of_gt hh.1 hz).elim)]
  exact hh

def pack {U F : Type} [DecidableEq U] (x y : U) (r : Nat) (T : Flow36.Table U F) :=
  (Flow36.split x r T).map fun z => (z.1, Flow36.result y z.2)
theorem pack_eq {U F : Type} [DecidableEq U] (x y : U) (r : Nat) (T : Flow36.Table U F) :
    flat (pack x y r T) = Flow36.tickets x y r T := by
  rw [flat,pack,List.flatMap_map]
  rfl

variable {U F : Type} [DecidableEq U] [DecidableEq F] {n W a T L c N j : Nat}
    {phys : F → U × U} {v : V n → U} {G : List F} {f : State n} {r : Answer n U F}

def menus (phys : F → U × U) (v : V n → U) (G : List F) (L c : Nat)
    (f : State n) (r : Answer n U F) (i : E n × Nat) :=
  let g := Pad.via v (@id (E n))
  let s := (Twin.scale (graph f) G (fun _ => 1) c r.raw r.rows).num
  let P := Twin.decoded g r.raw r.rows
  pack (g i.1).1 (g i.1).2 (Twin.units P s i.1) (Twin.backflow g phys L P s i.1)

def tags {n : Nat} (f : State n) := Appendix.jobs (graph f) (fun _ => 1)

theorem menu_eq :
    ideal [] (menus phys v G L c f r) (tags f) = tickets phys v G L c f r := by
  simp only [ideal,menus,pack_eq]
  rfl

def pathLaw (phys : F → U × U) (v : V n → U) (G : List F) (L c k : Nat)
    (f : State n) (r : Answer n U F) :=
  real [] (menus phys v G L c f r) (tags f)
    (fun b => (f,union G f (Appendix.project b))) (f,[]) k

theorem paths_ok (h : Ready W a T f) (ok : Valid phys v G L c N f r)
    (nd : G.Nodup) (mg : 0 < G.length) (hn : 0 < N)
    (inj : ∀ x y, v x = v y → x = y) (host : Feasible phys v G W L c)
    (hc : 0 < c) (hj : 400*j ≤ c) (hg : G.length*N^5 ≤ 2^j) (l : N^5 ≤ 2^k) :
    risk (pathLaw phys v G L c k f r) (Complete phys v G W a T L c) 2 (N^5) := by
  apply timed (a := 1) l
  rw [menu_eq]
  exact changeDen (conditional h ok nd mg hn inj host hc hj)
    (Nat.pow_pos (by decide)) (by rw [Nat.one_mul];exact hg)
end Bits46
