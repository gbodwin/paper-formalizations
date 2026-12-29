import ReachabilityPreservers.Separation
namespace ReachabilityPreservers.MDGC.Sep
open Finset Run
variable {V : Type*}

def options : Tree V → ℕ
  | .nil | .leaf _ => 1
  | .gate _ _ t => options t
  | .fork l r => options l * options r + 1

theorem counted (t : Tree V) : options t = (cuts t).length := by
  induction t <;> simp [options,cuts,prod_size, *]

theorem options_bound (t : Tree V) : options t ≤ 2^size t := by
  induction t with
  | nil | leaf => simp [options,size]
  | gate E q t i =>
    rw [options,size,pow_succ]; omega
  | fork l r i j =>
    rw [options,size,pow_succ,pow_add]
    have u := Nat.mul_le_mul i j
    have e : 0 < 2^size l * 2^size r := by positivity
    omega

def limit (t : Tree V) (Q : Graph V) := (2*options t)^Q.card

theorem limit_bound (t : Tree V) (Q : Graph V) :
    limit t Q ≤ 2^((size t+1)*Q.card) := by
  rw [limit,pow_mul,pow_succ']
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (options_bound t)) _

structure State (V : Type*) where
  active : List (CutPlan V)
  solution : Result Addr (CutPlan V)
  rounds : ℕ

variable [LinearOrder V]
def solve (t : Tree V) (Q : Graph V) (s : List (CutPlan V)) : State V :=
  ⟨s,(restricted t Q s).solve,1⟩

def advance (v : State V) : State V := { v with rounds := v.rounds+1 }

variable [Fintype V]
def loop (t : Tree V) (Q : Graph V) : ℕ → List (CutPlan V) → State V
  | 0,s => solve t Q s
  | k+1,s =>
    let v := solve t Q s
    let a := oracle t Q v.solution.x
    if 1 ≤ value v.solution.x a.form then v else advance (loop t Q k (a.plan::s))

theorem limit_eq (t : Tree V) (Q : Graph V) :
    limit t Q = (choices t (Network.edges Q)).length := by
  rw [choices_size,(listing Q).2.2,limit,counted]

def Checked (t : Tree V) (Q : Graph V) (v : State V) :=
  treeCheck t (fill v.solution.x [] t) Q (combinePrices t v.solution.z) = true

structure Done (t : Tree V) (Q : Graph V) (s : List (CutPlan V)) (v : State V) : Prop where
  check : Checked t Q v
  fresh : v.active.Nodup
  contained : v.active ⊆ choices t (Network.edges Q)
  rounds : v.rounds+s.length = v.active.length+1

variable {t : Tree V} {Q : Graph V}

theorem loop_ok (fixed : shape t = t) (yes : ∃ u, Feasible t u Q) (k : ℕ)
    (s : List (CutPlan V)) (d : s.Nodup) (sub : s ⊆ choices t (Network.edges Q))
    (fuel : limit t Q ≤ k+s.length) : Done t Q s (loop t Q k s) := by
  induction k generalizing s with
  | zero =>
    rw [loop]
    have p := ready yes sub
    let x := (restricted t Q s).solve.x
    have l : 1 ≤ value x (oracle t Q x).form := by
      by_contra! e
      have f := (spec t Q x).2.2.2.2 x
      have n : (oracle t Q x).plan ∉ s := by
        intro m
        have h : 0 ≤ cutRow t Q (oracle t Q x).plan x := (Problem.solved p).1.2 _ m
        linarith
      have a := List.nodup_cons.mpr ⟨n,d⟩
      have w := a.length_le_of_subset (List.cons_subset.mpr ⟨(spec t Q x).2.2.1,sub⟩)
      rw [List.length_cons,← limit_eq] at w
      omega
    exact ⟨cut_check fixed p l,d,sub,Nat.add_comm 1 _⟩
  | succ k ih =>
    rw [loop]
    have p := ready yes sub
    split
    next e => exact ⟨cut_check fixed p e,d,sub,Nat.add_comm 1 _⟩
    next e =>
      let x := (restricted t Q s).solve.x
      let b := (oracle t Q x).plan
      have n : b ∉ s := by
        intro m
        have h : 0 ≤ cutRow t Q b x := (Problem.solved p).1.2 _ m
        exact e (sub_nonneg.mp ((spec t Q x).2.2.2.2 x ▸ h))
      have u := ih (b::s) (List.nodup_cons.mpr ⟨n,d⟩)
        (List.cons_subset.mpr ⟨(spec t Q x).2.2.1,sub⟩) (by rw [List.length_cons];omega)
      refine ⟨u.check,u.fresh,u.contained,?_⟩
      change (loop t Q k (b::s)).rounds+1+s.length = (loop t Q k (b::s)).active.length+1
      have w := u.rounds
      rw [List.length_cons] at w
      omega
end ReachabilityPreservers.MDGC.Sep
