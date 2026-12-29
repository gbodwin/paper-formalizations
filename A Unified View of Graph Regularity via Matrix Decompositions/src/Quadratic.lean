import Pivot
import Outer

noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Algorithmic.Quad
open Learn
variable {V : Type} [Fintype V]
abbrev X (V : Type) := Bool × V → ℝ
def sq (x : X V) (i : V) := x (true,i)^2 + x (false,i)^2
def cross (M : Mat V) (x : X V) := ∑ p, M p * x (true,p.1) * x (false,p.2)
def pair (M : Mat V) (u : V → ℝ) (x y : X V) :=
  (∑ i, u i * (x (true,i) * y (true,i) + x (false,i) * y (false,i))) -
   ∑ p, M p * x (true,p.1) * y (false,p.2)
variable (M : Mat V) (u : V → ℝ) (x y z : X V)
theorem left (t : ℝ) : pair M u (x + t • y) z = pair M u x z + t*pair M u y z := by
  unfold pair
  rw [mul_sub,sub_add_sub_comm, mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply congrArg₂ (· - ·) <;> apply sum_congr rfl <;> intro i _ <;>
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
theorem right (t : ℝ) : pair M u x (y + t • z) = pair M u x y + t*pair M u x z := by
  unfold pair
  rw [mul_sub,sub_add_sub_comm, mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply congrArg₂ (· - ·) <;> apply sum_congr rfl <;> intro i _ <;>
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

def form : Pivot.Form (X V) where
  q x := pair M u x x
  B x y := pair M u x y + pair M u y x
  zero := by simp [pair]
  diag x := (two_mul _).symm
  add x y z := by
    have h := right M u x y z 1
    have g := left M u y z x 1
    rw [one_smul,one_mul] at h g
    rw [h,g]; ring
  scale x y t := by
    have h := right M u x 0 y t
    have g := left M u 0 y x t
    have e : pair M u x 0 = 0 := by simp [pair]
    have f : pair M u 0 x = 0 := by simp [pair]
    rw [zero_add,e,zero_add] at h
    rw [zero_add,f,zero_add] at g
    rw [h,g,mul_add]
  shift x y t := by rw [left,right,right]; ring

theorem form_eq : (form M u).q x = (∑ i, u i * sq x i) - cross M x := by
  simp [form,pair,sq,pow_two,cross]

def scaled (P j : ℝ) (p : V → ℝ) (i : V) := P * (j*p i + unif V i)
def check (P j : ℝ) (p : V → ℝ) := (form M (scaled P j p)).witness
def dist (x : X V) (i : V) := sq x i / mass (sq x)
def bound (V : Type) [Fintype V] (j : ℕ) := 4 * Fintype.card V * j
def pay (P : ℝ) (j : ℕ) (p : V → ℝ) (i : V) : ℝ :=
  match check M P j p with
  | none => 0
  | some v => ⌊bound V j * dist v i⌋₊
def history (P : ℝ) (j t : ℕ) := play (run (pay M P j) t)
def rounds (V : Type) [Fintype V] (j : ℕ) := Fintype.card V * (bound V j+1)^2+1
def good (P : ℝ) (j : ℕ) := (range (rounds V j)).filter fun t =>
  check M P j (history M P j t) = none
def blend (j : ℕ) (p : V → ℝ) (i : V) := (j*p i + unif V i) / (j+1)

def choose (P : ℝ) (j : ℕ) : V → ℝ :=
  if P = 0 then unif V else
  if h : (good M P j).Nonempty then blend j (history M P j ((good M P j).min' h))
  else unif V

theorem blend_prob [Nonempty V] (j : ℕ) {p : V → ℝ} (hp : Prob p) : Prob (blend j p) := by
  constructor
  · intro i
    exact div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp.1 _)) (unif_prob.1 _))
      (by positivity)
  · unfold mass blend
    rw [← sum_div,sum_add_distrib,← mul_sum]
    change (j * mass p + mass (unif V)) / _ = _
    rw [hp.2,unif_prob.2,mul_one,div_self (by positivity)]

theorem choose_prob [Nonempty V] (P : ℝ) (j : ℕ) : Prob (choose M P j) := by
  unfold choose
  split
  · exact unif_prob
  split
  · exact blend_prob j (play_prob (run_nn _ _))
  · exact unif_prob

def certificate (Q : Mat V → Cut V) (κ : ℕ) (A : Mat V) :=
  choose A |rect A (Q A)| (8*κ)

def decompose (Q : Mat V → Cut V) (κ : ℕ) (A : Mat V) (τ : ℝ) :=
  search A τ Q (certificate Q κ)

theorem output [Nonempty V] {τ : ℝ} (ht : 0 < τ) {Q : Mat V → Cut V} {κ : ℕ}
    (hq : Oracle.Guarantee Q κ) :
    let D := decompose Q κ M τ
    (∀ i, 0 < D.e i) ∧ 1 ≤ D.len ∧ D.len ≤ Fintype.card V ^ 2 ∧
    D.Bounded (max τ (norm₁ M)) ∧ (∀ C, |rect (D.R M) C| ≤ κ * (2*τ)) ∧
    M = full D.e D.F + D.R M :=
  guarantee M τ Q _ ht (Nat.cast_nonneg _) hq

end GraphRegularity.Algorithmic.Quad
