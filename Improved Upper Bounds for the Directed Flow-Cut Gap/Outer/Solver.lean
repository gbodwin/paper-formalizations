import Outer.Dense
namespace Directed.Outer
open Weighted Finset Ram
variable {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z] [DecidableEq I] [DecidableEq J] [DecidableEq Z]

abbrev LP (I J Z : Type) := Dense I J Z → (Column I J Z → ℚ) → Paid (Option (Column I J Z → ℚ))
def sol (x : Column I J Z → ℚ) (i : I) := x (.inl i)
def labels (x : Column I J Z → ℚ) (j : J) (z : Z) := x (.inr (j,z))

def Answer (A : Dense I J Z) (c : Column I J Z → ℚ) : Option (Column I J Z → ℚ) → Prop
  | none => ¬ ∃ x, satisfies A x
  | some x => satisfies A x ∧ ∀ y, satisfies A y → ∑ k, c k*x k ≤ ∑ k, c k*y k

def service (a d t : ℕ) := a*(t+1)^d

def ExactLP (s : LP I J Z) (a d : ℕ) :=
  ∀ (A : Dense I J Z) (c : Column I J Z → ℚ) (B : ℕ),
  (∀ i, (∀ k, -2 ≤ (A i).1 k ∧ (A i).1 k ≤ 1) ∧ -1 ≤ (A i).2 ∧ (A i).2 ≤ 2) →
  (∀ k, (c k).num.natAbs.log2 + (c k).den.log2 + 2 ≤ B) →
  (∀ x, satisfies A x → 0 ≤ ∑ k, c k*x k) →
  Answer A c (s A c).1 ∧
  (s A c).2 ≤ service a d (encodeSize (Fintype.card (Index I J Z)) (Fintype.card (Column I J Z)) B)

def adapt (s : LP I J Z) : Optimizer I J Z ℚ :=
  fun M c => (s (dense M) (cost c)).1.map sol

omit [Fintype I] [Fintype J] [Fintype Z] [DecidableEq I] [DecidableEq J] [DecidableEq Z] in
theorem unpack (x : Column I J Z → ℚ) : vec (sol x) (labels x) = x := by
  funext k
  cases k <;> rfl

theorem contract {M : Index I J Z → Row I J Z} {c : I → ℚ}
    {R : Finset (Finset I)} {s : LP I J Z} {a d B : ℕ}
    (alg : ExactLP s a d) (ex : Exact M R ℚ) (hc : ∀ i, 0 ≤ c i)
    (b : objectiveSize c + 2 ≤ B) :
    Contract (adapt s) M c ∧
    (s (dense M) (cost c)).2 ≤ service a d
      (encodeSize (Fintype.card (Index I J Z)) (Fintype.card (Column I J Z)) B) := by
  have hi (k : Column I J Z) : (cost c k).num.natAbs.log2 + (cost c k).den.log2 + 2 ≤ B := by
    cases k with
    | inl i =>
      have u : (c i).num.natAbs.log2 + (c i).den.log2 + 2 ≤ objectiveSize c :=
        le_sup (f:=fun j => (c j).num.natAbs.log2 + (c j).den.log2 + 2) (mem_univ i)
      exact u.trans (by omega)
    | inr z =>
      change (0:ℚ).num.natAbs.log2 + (0:ℚ).den.log2 + 2 ≤ _
      exact le_trans (by decide : (0:ℚ).num.natAbs.log2 + (0:ℚ).den.log2 + 2 ≤ 2) (by omega)
  have low (x) (h : satisfies (dense M) x) : 0 ≤ ∑ k, cost c k*x k := by
    let w := sol x
    let v := labels x
    have z : Holds M w v := (exact_rows ..).mp (by rw [show vec w v = x from unpack x]; exact h)
    have t := ((ex w).mp ⟨v,z⟩).1.1
    have g := objective c w v
    rw [show vec w v = x from unpack x] at g
    rw [g]
    exact sum_nonneg fun i _ => mul_nonneg (hc i) (t i)
  obtain ⟨y,p⟩ := alg (dense M) (cost c) B (small M) hi low
  refine ⟨?_,p⟩
  unfold Contract adapt
  cases e : (s (dense M) (cost c)).1 with
  | none =>
    rw [e] at y
    rintro ⟨w,v,h⟩
    exact y ⟨_,(exact_rows M w v).mpr h⟩
  | some x =>
    rw [e] at y
    obtain ⟨good,best⟩ := y
    refine ⟨⟨labels x,(exact_rows ..).mp (by rw [unpack]; exact good)⟩,?_⟩
    intro u v h
    have t := best _ ((exact_rows M u v).mpr h)
    have f := objective c (sol x) (labels x)
    rw [unpack] at f
    rwa [f,objective] at t
end Directed.Outer
