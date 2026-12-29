import ReachabilityPreservers.LayerSolve
import ReachabilityPreservers.PlayLP

namespace ReachabilityPreservers.Network.Layer
open Rounding Density
variable {V : Type} [LinearOrder V] [Fintype V] [Nonempty V]

abbrev Stream (V : Type) := ℕ → Graph V → ℕ → Thin.Ticket V

def tape (f : Short.Oracle) (G : Graph V) (h : ℕ) (u : Stream V) : Tape V :=
  ⟨u,fun _ Q => MDGC.result (MDGC.Sparse.service f G h) h Q⟩

/-- Compute the flow table once per visited residual, then offer it and all roots. -/
def trace (f : Short.Oracle) (G : Graph V) (h c : ℕ) (u : Stream V) :
    ℕ → Graph V → List Branch × Graph V
  | 0,_ => ([],∅)
  | i+1,Q =>
    if Q = ∅ then ([],∅) else
    let n := Fintype.card V
    let a := solve f G Q (depth n)
    let x := execute G Q a.2 (depth n) (Search.tuning n) (c+3) (fun j => u i Q j.val)
    let B := best G Q (options x ((tape f G h u).roots i Q))
    let b := trace f G h c u i (Q \ served Q B)
    (a.1::b.1,B ∪ b.2)

theorem same (f : Short.Oracle) (G : Graph V) (h c : ℕ) (u : Stream V) (i : ℕ) (Q : Graph V) :
    let a := trace f G h c u i Q
    let r := play G (tables f G) c (tape f G h u) i Q
    a.1.length = r.calls ∧ a.2 = r.graph ∧
      (Short.Correct f → Branch.fallback ∉ a.1) := by
  induction i generalizing Q with
  | zero => simp [trace,play]
  | succ i ih =>
    by_cases e : Q = ∅
    · simp [trace,play,e]
    let B := best G Q (menu G (tables f G) c (tape f G h u) i Q)
    obtain ⟨a,b,k⟩ := ih (Q \ served Q B)
    simp only [trace,play,e,↓reduceIte,List.length_cons,List.mem_cons]
    refine ⟨congrArg Nat.succ a,congrArg (B ∪ ·) b,?_⟩
    exact fun g => not_or.mpr ⟨(bypass g G Q _).symm,k g⟩

def run (f : Short.Oracle) (G P : Graph V) (h c : ℕ) (u : Stream V) :=
  trace f G h c u P.card (Density.active G P)

theorem requests (f : Short.Oracle) (G P : Graph V) (h c : ℕ) (u : Stream V) :
    let n := Fintype.card V
    let a := run f G P h c u
    a.1.length ≤ n^2 ∧ (a.1.map Branch.calls).sum + a.1.length*n ≤ n^2*(n+1) ∧
      (Short.Correct f → Branch.fallback ∉ a.1) := by
  have z (l : List Branch) : (l.map Branch.calls).sum ≤ l.length := by
    induction l with
    | nil => simp
    | cons s l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons]
      have := s.bound
      omega
  obtain ⟨a,_,b⟩ := same f G h c u P.card (Density.active G P)
  have m := a.le.trans (costs G P (tables f G) c (tape f G h u)).1
  refine ⟨m,?_,b⟩
  rw [Nat.mul_add,Nat.mul_one,Nat.add_comm]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ m) ((z _).trans m)

theorem supported (f : Short.Oracle) (G P : Graph V) (h c : ℕ) (u : Stream V)
    (ok : ∀ i Q, line G (tables f G) c (tape f G h u) i Q ∈
      space G (tables f G Q) (Search.tuning (Fintype.card V)) (c+3)) :
    (run f G P h c u).2 ∈ smallLaw G P (tables f G)
      (MDGC.family (MDGC.Sparse.service f G h) h) c := by
  unfold run
  rw [(same f G h c u P.card (Density.active G P)).2.1]
  apply realized
  exact fun i Q => ⟨ok i Q,Multiset.mem_replicate.mpr ⟨by decide,rfl⟩⟩
end ReachabilityPreservers.Network.Layer
