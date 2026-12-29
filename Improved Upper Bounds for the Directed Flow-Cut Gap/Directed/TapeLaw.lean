import Directed.Draw
import Directed.Metric

noncomputable section
namespace Directed.Adaptive
open Finset
/-- Finite weighted tapes. A suffix alphabet can depend on the prefix. -/
structure Law (X : Type) where
  I : Type
  [finite : Fintype I]
  wt : I → ℝ
  out : I → X
  nn : ∀ i, 0 ≤ wt i
  total : ∑ i, wt i = 1
attribute [instance] Law.finite
namespace Law
variable {X Y : Type} (p : Law X)

def mean (f : X → ℝ) := ∑ i, p.wt i * f (p.out i)

def pure (x : X) : Law X := ⟨Unit,fun _ => 1,fun _ => x,by simp,by simp⟩
def uniform (X : Type) [Fintype X] [Nonempty X] : Law X :=
  ⟨X,fun _ => (Fintype.card X:ℝ)⁻¹,id,fun _ => by positivity,by
    simp [nsmul_eq_mul, (Nat.cast_ne_zero (R := ℝ)).mpr (Fintype.card_ne_zero (α := X))]⟩

def bind (q : ∀ _ : p.I, Law Y) : Law Y where
  I := Σ i, (q i).I
  wt i := p.wt i.1 * (q i.1).wt i.2
  out i := (q i.1).out i.2
  nn i := mul_nonneg (p.nn i.1) ((q i.1).nn i.2)
  total := by simp [Fintype.sum_sigma,← mul_sum,total]

theorem chain (q : ∀ _ : p.I, Law Y) (f : Y → ℝ) :
    (p.bind q).mean f = ∑ i, p.wt i * (q i).mean f := by
  change (∑ i : Σ i, (q i).I, p.wt i.1 * (q i.1).wt i.2 * f ((q i.1).out i.2)) = _
  rw [Fintype.sum_sigma]
  simp [mean,mul_sum,mul_assoc]

@[simp] theorem pure_mean (x : X) (f : X → ℝ) : (pure x).mean f = f x := by
  change (∑ _ : Unit, (1:ℝ)*f x) = _
  simp

theorem mono {f g : X → ℝ} (h : ∀ i, f (p.out i) ≤ g (p.out i)) :
    p.mean f ≤ p.mean g :=
  sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nn _))

@[simp] theorem const (a : ℝ) : p.mean (fun _ => a) = a := by
  rw [mean,← sum_mul,total,one_mul]
theorem sub (f g : X → ℝ) : p.mean (fun x => f x-g x) = p.mean f - p.mean g := by
  simp only [mean,mul_sub,sum_sub_distrib]
theorem add (f g : X → ℝ) : p.mean (fun x => f x+g x) = p.mean f + p.mean g := by
  simp only [mean,mul_add,sum_add_distrib]
theorem mul (a : ℝ) (f : X → ℝ) : p.mean (fun x => a*f x) = a*p.mean f := by
  rw [mean,mean,mul_sum]; exact sum_congr rfl fun _ _ => by ring
theorem swap {Z : Type} (S : Finset Z) (f : Z → X → ℝ) :
    p.mean (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, p.mean (f i) := by
  simp only [mean,mul_sum]; rw [sum_comm]

open scoped Classical in
def prob (A : X → Prop) := p.mean (fun x => if A x then 1 else 0)
theorem markov (c : X → ℝ) (hn : ∀ x, 0 ≤ c x) {B : ℝ} (hb : 0 < B)
    (h : p.mean c ≤ B) : p.prob (fun x => 2*B < c x) ≤ 1/2 := by
  classical
  have hh : (2*B)*p.prob (fun x => 2*B < c x) ≤ p.mean c := by
    rw [prob,← mul]
    apply mono
    intro i
    split
    · rw [mul_one]; exact le_of_lt (by assumption)
    · rw [mul_zero]; exact hn _
  exact le_of_mul_le_mul_left (by linarith only [hh,h]) (by positivity : 0 < 2*B)

def runs : ℕ → Law (List X)
  | 0 => pure []
  | k+1 => p.bind fun i => (runs k).bind fun j => pure (p.out i :: (runs k).out j)

theorem repeat_prob (A : X → Prop) (k : ℕ) :
    (p.runs k).prob (fun l => ∀ x ∈ l, A x) = (p.prob A)^k := by
  classical
  induction k with
  | zero => simp [runs,prob]
  | succ k ih =>
    rw [runs,prob,chain,pow_succ',← ih,prob,mean,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [chain]
    by_cases h : A (p.out i)
    · simp only [pure_mean,List.forall_mem_cons,h,true_and,↓reduceIte,mul_one]; unfold prob mean; congr 1; apply sum_congr rfl; intro j _; dsimp only; split_ifs <;> rfl
    · simp [h]
end Law
end Directed.Adaptive
