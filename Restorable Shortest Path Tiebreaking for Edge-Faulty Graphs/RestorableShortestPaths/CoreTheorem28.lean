import RestorableShortestPaths.CoreSingle

/-!
# Theorem 28 with materialized answers for two sources

For each input edge in order this algorithm outputs the four distances
for (s,s), (s,t), (t,s), (t,t), including disconnections. The undirected
edge can be presented in either orientation. The linear output scan is
included in the exact-arithmetic RAM work bound.
-/

namespace RestorableShortestPaths.BFS

open Replacement

universe u
variable {V : Type u} {G : Graph V} {E : Route V}

theorem reverse_distance (G : Graph V) (s t : V) : distance G t s = distance G s t := by
  by_cases hr : Reach G s t
  · obtain ⟨p,hp⟩ := hr.shortest
    rw [hp.distance,hp.reverse.distance,rev_length]
  · exact (distance_unreachable (fun ⟨_,hw⟩ => hr hw.reverse.reach)).trans
      (distance_unreachable hr).symm

variable [DecidableEq V]

abbrev Report (V : Type u) := List (Arc V × Option Nat × Option Nat × Option Nat × Option Nat)

def report (n : Nat) (E : Route V) (s t : V) : Report V :=
  let a := single n E s t
  E.map fun e =>
    let d := a.ask e
    (e,some 0,d,d,some 0)

theorem report_correct [Fintype V] (h : Presentation G E) (s t : V) :
    report (Fintype.card V) E s t =
      E.map fun e => (e,distance (G.delete e) s s,distance (G.delete e) s t,
        distance (G.delete e) t s,distance (G.delete e) t t) := by
  unfold report
  apply List.map_congr_left
  intro e _
  simp only [single_correct h,reverse_distance (G.delete e) s t,distance_self]

/-- The n initialization stores of each search are charged in addition
to its counted visits. Constructing both orientations and writing the
report are three more scans, each linear in the input length. -/
def reportWork (n : Nat) (E : Route V) (s t : V) : Nat :=
  let net := network E
  let r := track net s n
  let q := track net t n
  networkWork n E + (n+r.work) + (n+q.work) + 3*E.length + solveWork n t r q (both E)

theorem report_work [Fintype V] (h : Presentation G E) (s t : V) :
    let n := Fintype.card V
    let m := E.length
    reportWork n E s t ≤ 7*n + 14*m + 2 + pairBound n (2*m) := by
  obtain ⟨ρ,_,hg,_⟩ := network_generated h
  have hn := network_represents h
  have hs := track_work hg hn s (Fintype.card V)
  have ht := track_work hg hn t (Fintype.card V)
  have hpair := solve_work hg hn s t (both E)
  dsimp only at hpair ⊢
  rw [both_length] at hpair
  rw [network_volume] at hs ht
  unfold reportWork
  rw [network_work]
  dsimp only
  omega

/-- The cited single-pair bound, proved here by interval minima.
The work is O((m+n) log(n+1)) for n ≥ 1. The explicit polynomial in
the logarithm exposes the model and the cost of producing every answer. -/
theorem theorem28 [Fintype V] (h : Presentation G E) (s t : V) :
    let n := Fintype.card V
    let m := E.length
    report n E s t = E.map (fun e => (e,distance (G.delete e) s s,distance (G.delete e) s t,
      distance (G.delete e) t s,distance (G.delete e) t t)) ∧
    (∀ e : Arc V, (single n E s t).ask e = distance (G.delete e) s t) ∧
    reportWork n E s t ≤ 22*n + 14*m + 10 + 2*m*(2+4*(n.log2+1)) + n*(n.log2+3) := by
  refine ⟨report_correct h s t,single_correct h s t,?_⟩
  have hle := report_work h s t
  dsimp only [pairBound] at hle ⊢
  omega

end RestorableShortestPaths.BFS
