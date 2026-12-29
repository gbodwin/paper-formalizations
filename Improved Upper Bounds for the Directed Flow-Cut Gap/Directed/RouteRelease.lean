import Directed.RouteStages
namespace Directed.Routes
open Finset Potential
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {U : Finset V} {a b : V} {B : ℚ} {f : V × V → ℚ} {R : ℚ} {x : V → ℚ}

open Height Adaptive
variable {S : Solver} {w : Work} {c d k : ℕ} {p : Plan V}

theorem sizes (r : Polynomial S w c d) (o : Writes S w) (m : Small k (4*B))
    (q : request G U a b B S = some p) :
    let n := Fintype.card V
    let K := spanBits n (base c d n k)
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^K ∧ ∀ j f R, Stage G U a b p.2 j f R →
      Fund G U a b f R ∧ (∀ e, scaled K D (f e)) ∧ (0 ≤ R → scaled K D R) ∧
      (0 < R → j + (arcs f).card ≤ n^2) := by
  obtain ⟨t,eq,e⟩ := Option.map_eq_some_iff.mp q
  have h := (priced_call G U a b B p r o m q).1
  apply stages h.2.1
  intro i
  rw [← e]
  exact (input _).mono ((o (query G U a b B) eq (indexJC (Emit.index V) (.inr i))).trans
    (reduction G U a b B r m).2)

structure Scale (n : ℕ) (L : ℚ) (i : ℕ) (B : ℚ) : Prop where
  fuel : i ≤ n^2
  cap : Small (bits L + 2*(n^2-i)) B

variable {L : ℚ} {P : Finset (Pair V)} {u : Maker.Family V} {i : ℕ}

omit [LinearOrder V] in
theorem begin_scale (P : Finset (Pair V)) (L : ℚ) :
    Scale (Fintype.card V) L P.card (1/L) :=
  ⟨(begin_ready P L).fuel,(begin_ready P L).cap⟩

theorem next_scale (z : Scale (Fintype.card V) L (i+1) B)
    (s : Ties.Policy V) (past : List (Finset V)) (log : Ties.Log V) (cmp : ℚ → ℚ → Bool) :
    Scale (Fintype.card V) L i (Ties.refresh s past log cmp P U u B).2 := by
  have f := z.fuel
  simp only [Ties.refresh]
  split
  · exact ⟨by omega,(four.mul z.cap).mono (by omega)⟩
  exact ⟨by omega,z.cap.mono (by omega)⟩

theorem active (r : Polynomial S w c d) (o : Writes S w)
    (v : OK G P U (Maker.real u) B) (hb : (0:ℝ) ≤ B)
    (s : Scale (Fintype.card V) L (i+1) B) (j : ↥P) :
    let n := Fintype.card V
    let k := coeffBits n L
    let a := j.val.1
    let b := j.val.2
    ∃ p, request G U a b B S = some p ∧
      ∃ h : Potential.Valid G U a b B p, Accepted G U a b B p (convert G U a b B p S r.correct h) ∧
       checks G U a b B p S w + invoice G U a b B (hints G U a b B S p) p w 0 ≤
          maximum n * priceLimit c d n k + (base c d n k + 2*unit c d n k) := by
  intro n k a b
  have m : Small k (4*B) := (four.mul s.cap).mono (by unfold k coeffBits n; omega)
  have f : Paths G U a b B (Maker.seed U (u j)) :=
    Poly.feasible_seed (v.nn j) (v.cap j) (v.far j) hb
  have z := Potential.result G U a b B r.correct
  cases q : request G U a b B S with
  | none => rw [q] at z; exact (z ⟨_,f⟩).elim
  | some p =>
    obtain ⟨ac,_,eq,t⟩ := certificate G U a b B p r o m q
    rw [eq] at t
    exact ⟨p,rfl,(priced_call G U a b B p r o m q).1,ac,t⟩
end Directed.Routes
