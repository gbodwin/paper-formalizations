import MLWAS.Buying
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
namespace MLWAS
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V} {A : Family V}
  {C U S : Finset V} {d t : ℕ}


variable [Fintype V]

def initial (G : Graph V) (ht : 0 < t) := (cluster G univ ht).choose
def seed (G : Graph V) (ht : 0 < t) := (cluster G univ ht).choose_spec.choose

def construct (G : Graph V) (S : Finset V) (ht : 0 < t) :=
  run G (initial G ht) (seed G ht) (pairs S)

theorem construct_spec (G : Graph V) (S : Finset V) (ht : 0 < t) :
    Spans G (construct G S ht) (2*G.W) S ∧
    (construct G S ht).card * t ≤ Fintype.card V * (t*t + (t+1)*t +
      S.card * (2*G.W+1) * (2*G.W+1)) := by
  obtain ⟨sp,sz,h⟩ := lemma_one (cluster G univ ht).choose_spec.choose_spec S
  refine ⟨sp,(Nat.mul_le_mul_right t sz).trans ?_⟩
  rw [Nat.mul_add (Fintype.card V) _ (S.card * _ * _), Nat.add_mul _ (S.card * _ * _ * _)]
  apply Nat.add_le_add
  · exact le_of_eq (by ring)
  · convert Nat.mul_le_mul_right (S.card*(2*G.W+1)*(2*G.W+1)) h using 1
    ring

def printed (G : Graph V) (S : Finset V) := ⌈Real.sqrt (S.card * (G.W : ℝ))⌉₊
def balanced (G : Graph V) (S : Finset V) := ⌈(G.W : ℝ) * Real.sqrt S.card⌉₊

theorem size_bound {w s n m t : ℕ} (hw : 1 ≤ w) (hs : 1 ≤ s)
    (ht : t = ⌈(w : ℝ) * Real.sqrt s⌉₊)
    (hc : m * t ≤ n * (t*t + (t+1)*t + s*(2*w+1)*(2*w+1))) :
    (m : ℝ) ≤ 24 * n * w * Real.sqrt s := by
  have ww : (1:ℝ) ≤ w := by exact_mod_cast hw
  have ss : (1:ℝ) ≤ Real.sqrt s := Real.one_le_sqrt.mpr (by exact_mod_cast hs)
  have r : (1:ℝ) ≤ w * Real.sqrt s := one_le_mul_of_one_le_of_one_le ww ss
  have lb : (w:ℝ)*Real.sqrt s ≤ t := ht ▸ Nat.le_ceil _
  have ub : (t:ℝ) ≤ 2 * w * Real.sqrt s := by
    rw [ht]
    exact (Nat.ceil_lt_add_one (zero_le_one.trans r)).le.trans (by linarith)
  have t1 := r.trans lb
  have charge_bound : (s:ℝ)*(2*w+1)*(2*w+1) ≤ 9*(t:ℝ)^2 := by
    calc
      _ ≤ (s:ℝ)*(3*w)*(3*w) := by gcongr <;> linarith
      _ = 9*((w:ℝ)*Real.sqrt s)^2 := by rw [mul_pow,Real.sq_sqrt (by positivity)]; ring
      _ ≤ _ := by gcongr
  have hc' : (m:ℝ) * t ≤ n * ((t:ℝ)*t + (t+1)*t + s*(2*(w:ℝ)+1)*(2*w+1)) :=
    by exact_mod_cast hc
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le t1)
  calc
    _ ≤ _ := hc'
    _ ≤ (n:ℝ) * (12 * t * t) := by gcongr; nlinarith
    _ = (n:ℝ)*12*t*t := by ring
    _ ≤ (n:ℝ)*12*(2*w*Real.sqrt s)*t := by gcongr
    _ = _ := by ring

/-- A single parameter change makes the count uniform in W.
    Trivial demands and graphs with no positive weight budget use no edges. -/
def solve (G : Graph V) (S : Finset V) :=
  if h : 0 < balanced G S then construct G S h else ∅

theorem subsetwise (G : Graph V) (S : Finset V) :
    Spans G (solve G S) (2*G.W) S ∧
    ((solve G S).card : ℝ) ≤ 24 * Fintype.card V * G.W * Real.sqrt S.card := by
  unfold solve
  split
  next h =>
    have hw : 1 ≤ G.W := by
      by_contra! he
      have : G.W = 0 := by omega
      simp [balanced,this] at h
    have hs : 1 ≤ S.card := by
      by_contra! he
      have : S.card = 0 := by omega
      simp [balanced,this] at h
    have a := construct_spec G S h
    exact ⟨a.1,size_bound hw hs rfl a.2⟩
  next h =>
    refine ⟨⟨empty_subset _,?_⟩,by simp only [card_empty,Nat.cast_zero]; positivity⟩
    intro a ha b _ d p
    cases p with
    | nil => exact ⟨_,.nil _,Nat.zero_le _⟩
    | cons e _ =>
      have hw : 0 < G.W := (G.bounds _ e).1.trans (G.bounds _ e).2
      have hs := card_pos.mpr ⟨_,ha⟩
      apply False.elim ∘ h
      unfold balanced
      exact Nat.ceil_pos.mpr (by positivity)

end
end MLWAS
