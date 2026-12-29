import Relaxation
namespace ShortcutRAM.Dense
open GreedyShortcuts ChainCoverFlow CanonicalSegments DirectedPaths FiniteDifferenceConstraints Pre Cache E Cmd
open LinearDistancePreservers.ConsistentTiebreaking
variable {c : Config} {k i : ℕ} {f : Flow (graph c) k i} {m t u : Mem} {x y : Node c}
theorem cap_small (hn : 8 ≤ c.n) (hk : k ≤ c.n) (x y : Node c) :
    capacity (graph c) k x y ≤ c.n := by
  classical
  rw [capacity];split_ifs <;> omega

theorem gain_small (ok : Valid c) (hn : 8 ≤ c.n) (x y : Node c) :
    gainAt c x y ≤ 1 := by
  have h := cost_exact ok hn x y
  classical
  rw [ChainCoverFlow.cost] at h;split at h <;> omega

theorem read_reg8 (c : Config) (m : Mem) (a j v : ℕ) :
    (r a).eval c (wr c m 8 j v) = (r a).eval c m := by
  change word c (rd _ 0 (word c a)) = _
  rw [read_other (by decide : 8%256≠0%256)];rfl

def forward (a b : E) := guard (amt a b <ₛ cap a b) (relax a b (dist a - reward a b))
def reverseArc (a b : E) := guard (amt a b) (relax b a (dist b + reward a b))
def cell (a b : E) := forward a b >>ₛ reverseArc a b

theorem of_room (f : Flow (graph c) k i) (e : f.amount x y < capacity (graph c) k x y) :
    ChainCoverFlow.edge (graph c) x y := by
  by_contra bad;simp [capacity,bad] at e

theorem forward_scan (ok : Valid c) (hn : 8 ≤ c.n) (ac : Acyclic (graph c)) (hk : k ≤ c.n)
    (opt : f.IsMinCost) (g : Good f m) (ex : (r 5).eval c m = loc x) (ey : (r 6).eval c m = loc y) :
    Scan f m (act c (forward (r 5) (r 6)) m)
      (fun u v => u=x ∧ v=y ∧ f.amount x y < capacity (graph c) k x y) := by
  have h := space c
  have ad := arc_eval (x:=x) (y:=y) hn ex ey
  have small := cap_small hn hk x y
  have amt0 := (f.bounded x y).trans small
  have val : rd m 7 (addr c x y) = f.amount x y := congrFun (congrFun g.val x) y
  rw [forward,guard_act,test_lt,amt,E.eval,ad,val,h.fits (x:=f.amount x y) (by omega),cap,E.eval,ad,g.caps,
    h.fits (x:=capacity (graph c) k x y) (by omega)]
  by_cases e : f.amount x y < capacity (graph c) k x y
  · rw [ite_eq_left e,ite_eq_right Nat.one_ne_zero]
    have ge := gain_small ok hn x y
    have lim := large hn
    have sy := g.bound x
    have move : (((dist (r 5) - reward (r 5) (r 6)).eval c m) : ℤ) = D c m x + W c x y := by
      rw [evalsub,g.label hn (x:=x) ex,reward,E.eval,ad,g.gains,h.fits (x:=gainAt c x y) (by omega),
        h.fits (x:=D c m x - gainAt c x y) (by omega),W,Flow.residualPrice_forward ac (of_room f e),
        cost_exact ok hn]
      have := g.positive ac opt x;omega
    have z := improve (x:=x) (y:=y) hn ac g ex ey (by rw [read_reg8,ex]) (by rw [read_reg8,ey])
      (Or.inl e) move
    exact ⟨z.good,z.lower,fun u v h => z.done u v ⟨h.1,h.2.1⟩⟩
  rw [ite_eq_right e,ite_eq_left rfl]
  exact ⟨g,fun _ => le_rfl,fun _ _ a => (e a.2.2).elim⟩

theorem reverseArc_scan (ok : Valid c) (hn : 8 ≤ c.n) (ac : Acyclic (graph c)) (hk : k ≤ c.n)
    (g : Good f m) (ex : (r 5).eval c m = loc x) (ey : (r 6).eval c m = loc y) :
    Scan f m (act c (reverseArc (r 5) (r 6)) m)
      (fun u v => u=y ∧ v=x ∧ 0 < f.amount x y) := by
  have h := space c
  have ad := arc_eval (x:=x) (y:=y) hn ex ey
  have small := cap_small hn hk x y
  have amt0 := (f.bounded x y).trans small
  have val : rd m 7 (addr c x y) = f.amount x y := congrFun (congrFun g.val x) y
  rw [reverseArc,guard_act,amt,E.eval,ad,val,h.fits (x:=f.amount x y) (by omega)]
  by_cases e : 0 < f.amount x y
  · rw [ite_eq_right e.ne']
    have ge := gain_small ok hn x y
    have lim := large hn
    have sy := g.bound y
    have move : (((dist (r 6) + reward (r 5) (r 6)).eval c m) : ℤ) = D c m y + W c y x := by
      rw [evaladd,g.label hn (x:=y) ey,reward,E.eval,ad,g.gains,h.fits (x:=gainAt c x y) (by omega),
        h.fits (x:=D c m y + gainAt c x y) (by omega),W,Flow.residualPrice_backward ac (f.edge_of_positive e),
        cost_exact ok hn]
      omega
    have z := improve (x:=y) (y:=x) hn ac g ey ex (by rw [read_reg8,ey]) (by rw [read_reg8,ex])
      (Or.inr e) move
    exact ⟨z.good,z.lower,fun u v h => z.done u v ⟨h.1,h.2.1⟩⟩
  rw [ite_eq_left (show f.amount x y = 0 by omega)]
  exact ⟨g,fun _ => le_rfl,fun _ _ a => (e a.2.2).elim⟩


end ShortcutRAM.Dense
