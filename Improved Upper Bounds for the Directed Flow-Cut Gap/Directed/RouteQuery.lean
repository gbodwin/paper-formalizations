import Directed.RouteThin
namespace Directed.Routes
open Finset Potential
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {U : Finset V} {a b : V} {B : ℚ} {f : V × V → ℚ} {R : ℚ} {x : V → ℚ}

open Poly Height
variable (G U a b B) (T : Finset (Key V))

def coeff : V ⊕ Unit → ↥T → ℚ
  | .inl j => fun i => -lhs G U a b T i j
  | .inr _ => due G U a b B T

def ask (x : V → ℚ) :=
  let ix := Emit.index V
  present ((Equiv.sumCongr ix (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv)
    (Emit.index ↥T) (coeff G U a b B T) (hintC x)

theorem ask_iff (h : Paths G U a b B x) :
    (∃ z, (ask G U a b B T x).Fits z) ↔ blocks G U a b B T x := by
  rw [optimum G U a b B T h]
  have u := primal G U a b B T h
  simp only [ask,present_iff]
  constructor
  · rintro ⟨y,nn,f⟩
    have q : LP.Dual (lhs G U a b T) Emit.objective (y ∘ Emit.index ↥T) := by
      refine ⟨nn,fun i => ?_⟩
      have t := f (.inl i)
      simp only [coeff,hintC,neg_mul,sum_neg_distrib] at t
      unfold Emit.objective
      linarith
    exact ⟨_,u,q,le_antisymm (LP.weak u q) (f (.inr ()))⟩
  rintro ⟨y,_,⟨nn,g⟩,eq⟩
  refine ⟨y ∘ (Emit.index ↥T).symm,?_⟩
  rw [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
  refine ⟨nn,?_⟩
  rintro (i|⟨⟩)
  · have t := g i
    unfold Emit.objective at t
    simp only [coeff,hintC,neg_mul,sum_neg_distrib]
    linarith
  exact eq.ge

theorem ask_short {k e : ℕ} (h : Small k (4*B)) (s : ∀ i, Small e (x i)) :
    (ask G U a b B T x).Short (hintBits (Fintype.card V) k e) := by
  apply present_short (d:=fun _ => 0)
  constructor
  · rintro (i|⟨⟩) j
    · simp only [coeff]
      rcases tern G U a b T j i with v|v|v <;> rw [v]
      · exact (zero _).neg
      · exact (one _).neg
      exact (one _).neg.neg
    exact (small G U a b B T h _).mono (le_max_left ..)
  · rintro (i|⟨⟩)
    · exact one _
    simp only [hintC,dot,Emit.objective,neg_mul,one_mul]
    rw [sum_neg_distrib]
    exact (small_sum univ x (fun i _ => s i)).neg.mono (by rw [card_univ]; exact le_max_right ..)
  exact fun _ => zero _

def accepts (x : V → ℚ) (S : Solver) (L : Finset (Key V)) :=
  (S (ask G U a b B L x)).isSome

theorem accepts_iff (h : Paths G U a b B x) {S : Solver} (r : Reliable S) :
    accepts G U a b B x S T = true ↔ blocks G U a b B T x := by
  rw [← ask_iff G U a b B T h]
  unfold accepts
  let q := ask G U a b B T x
  have d : q.Correct (S q) := r _
  change (S q).isSome = true ↔ ∃ z, q.Fits z
  cases z : S q with
  | none => rw [z] at d; exact ⟨fun h => (nomatch h),fun h => (d h).elim⟩
  | some y => rw [z] at d; exact ⟨fun _ => ⟨_,d⟩,fun _ => rfl⟩
end Directed.Routes
