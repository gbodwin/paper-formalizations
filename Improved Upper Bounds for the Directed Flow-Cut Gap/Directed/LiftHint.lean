import Directed.LiftPolicy
namespace Directed.Potential
open Finset Poly Height
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (U : Finset V) (a b : V) (B : ℚ) {n k e : ℕ} (ix : V ≃ Fin n) (l : Tags n)

def hintA : V ⊕ Unit → Fin n → ℚ
  | .inl j => fun i => -rows G U a b ix l i j
  | .inr _ => bills G U a b B ix l

def hintC (x : V → ℚ) : V ⊕ Unit → ℚ
  | .inl _ => 1
  | .inr _ => dot Emit.objective x

def hintQuery (x : V → ℚ) : Instance (n+1) n :=
  present ((Equiv.sumCongr ix (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv)
    (Equiv.refl _) (hintA G U a b B ix l) (hintC x)

theorem hint_iff {x : V → ℚ} (h : Paths G U a b B x) (y : Fin n → ℚ) :
    (hintQuery G U a b B ix l x).Fits y ↔ Priced G U a b B ix x l y := by
  rw [hintQuery,present_iff]
  constructor
  · rintro ⟨nn,f⟩
    have q : LP.Dual (rows G U a b ix l) Emit.objective y := by
      refine ⟨nn,fun i => ?_⟩
      have t := f (.inl i)
      simp only [hintA,hintC,neg_mul,sum_neg_distrib,Function.comp_apply,Equiv.refl_apply] at t
      unfold Emit.objective
      linarith
    have z := (restricted G U a b B ix l h (input _)).1
    exact ⟨q,le_antisymm (LP.weak z q) (f (.inr ()))⟩
  rintro ⟨⟨nn,g⟩,eq⟩
  refine ⟨nn,?_⟩
  rintro (i|⟨⟩)
  · have t := g i
    unfold Emit.objective at t
    simp only [hintA,hintC,neg_mul,sum_neg_distrib,Function.comp_apply,Equiv.refl_apply]
    linarith
  exact eq.ge

def hintBits (n k e : ℕ) := max k (n*(e+1))

theorem hint_short {x : V → ℚ} (h : Paths G U a b B x) (m : Small k (4*B))
    (s : ∀ i, Small e (x i)) :
    (hintQuery G U a b B ix l x).Short (hintBits n k e) := by
  obtain ⟨_,r,t⟩ := restricted G U a b B ix l h m
  apply present_short (d:=fun _ => 0)
  constructor
  · rintro (i|⟨⟩) j
    · simp only [hintA]
      rcases r j i with v|v|v <;> rw [v]
      · exact (zero _).neg
      · exact (one _).neg
      exact (one _).neg.neg
    exact (t _).mono (le_max_left ..)
  · rintro (i|⟨⟩)
    · exact one _
    have c := Fintype.card_congr ix
    rw [Fintype.card_fin] at c
    simp only [hintC,dot,Emit.objective,neg_mul,one_mul]
    rw [sum_neg_distrib]
    exact (small_sum univ x (fun i _ => s i)).neg.mono
      (by rw [card_univ,c]; exact le_max_right ..)
  exact fun _ => zero _

theorem hint_call {x : V → ℚ} (h : Paths G U a b B x) (m : Small k (4*B))
    (s : ∀ i, Small e (x i)) {S : Solver} {w : Work} {c d : ℕ}
    (t : Polynomial S w c d) :
    let q := hintQuery G U a b B ix l x
    ((S q).isSome = true ↔ wins G U a b B ix x l = true) ∧
      w q ≤ c * (capacity (n+1) n (hintBits n k e) + 1)^d := by
  intro q
  obtain ⟨ok,z⟩ := t.call (hint_short G U a b B ix l h m s)
  refine ⟨?_,z⟩
  rw [wins_iff G U a b B ix l h]
  change q.Correct (S q) at ok
  cases r : S q with
  | none =>
    rw [r] at ok
    exact ⟨fun h => (nomatch h),fun ⟨y,f⟩ => (ok ⟨_,(hint_iff G U a b B ix l h y).mpr f⟩).elim⟩
  | some y =>
    rw [r] at ok
    exact ⟨fun _ => ⟨_,(hint_iff G U a b B ix l h y).mp ok⟩,fun _ => rfl⟩
end Directed.Potential
