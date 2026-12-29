prelude
import WalkSelect
namespace WalkMix
open LocalGraph JointCover Fabric Mixing
variable {n B d D Q t q : Nat} {f : State n}

def allowance (n t Q : Nat) := cap n + 64*Q*t
def costLimit (n t Q : Nat) := 11*allowance n t Q/10
def RoutesAll (f : State n) (D t Q : Nat) :=
  ∀ (A : Type) [DecidableEq A] (virt : A → V n × V n) (ds : List A), ds.Nodup →
    Demand virt ds D → ∃ p, Embeds virt id ds (graph f) (t+t) (costLimit n t Q) p

def supply (hn : 0 < n) (r : Regular f d D) (s : Scale f B) (h : Enough f B t Q) :
    Bank id (graph f) (vs n) (tickets n (B^t)) t ((Q*n)*(B^t*(2*t)) / d) :=
  ⟨by rw [ticket_count]; exact Nat.mul_pos hn (Nat.pow_pos s.pos),
    Prod.fst,leg h,fun x i _ => routes h x i,table_cost r s h⟩

theorem universal (hn : 0 < n) (r : Regular f d D) (s : Scale f B)
    (h : Enough f B t Q) : RoutesAll f D t Q := by
  let K := (Q*n)*(B^t*(2*t)) / d
  have bd : K*D+K*D ≤ allowance n t Q * (tickets n (B^t)).length := by
    rw [ticket_count,← Nat.two_mul]
    calc
      _ ≤ 2*(K*(16*d)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ r.ratio)
      _ = (2*16)*(K*d) := by ac_rfl
      _ ≤ (2*16)*((Q*n)*(B^t*(2*t))) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = 64*Q*t*(n*B^t) := by rw [show 64=2*16*2 by decide]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  intro A _ virt ds hnd hd
  exact exists_route (supply hn r s h) mem hnd hd bd (by unfold allowance cap bits; omega)
    (Nat.le_add_right _ _) (LocalGraph.cost f)

theorem multi (hn : 0 < n) (r : Regular f d D) (s : Scale f B)
    (hc : Contracts f B q) (ht : 2*n^4 ≤ q^t) : RoutesAll f D t 32 :=
  universal hn r s (many (reach_all r s hc ht))
end WalkMix
