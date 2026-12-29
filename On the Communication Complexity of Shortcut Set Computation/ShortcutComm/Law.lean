import ShortcutComm.Reduction
import ShortcutComm.Advantage

/-! Finite public laws with arbitrary real weights. For fixed inputs and
a finite bit cap, only finitely many distinguishing success patterns
exist, even if a source of public randomness has infinite support. -/

namespace ShortcutComm
noncomputable section
open Finset

structure Law (S : Type) [Fintype S] where
  weight : S → ℝ
  nonneg : ∀ s, 0 ≤ weight s
  total : ∑ s, weight s = 1

namespace Law
variable {S : Type} [Fintype S] (μ : Law S)

def avg (f : S → ℝ) := ∑ s, μ.weight s * f s

theorem const (a : ℝ) : μ.avg (fun _ => a) = a := by
  rw [avg,←sum_mul,μ.total,one_mul]

theorem mono {f g : S → ℝ} (h : ∀ s, f s ≤ g s) : μ.avg f ≤ μ.avg g :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (μ.nonneg s)

theorem upper {f : S → ℝ} {a : ℝ} (h : ∀ s, f s ≤ a) : μ.avg f ≤ a :=
  le_trans (μ.mono h) (le_of_eq (μ.const a))

theorem swap {I : Type} [Fintype I] (f : S → I → ℝ) :
    μ.avg (fun s => ∑ i, f s i) = ∑ i, μ.avg (fun s => f s i) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

theorem scale (c : ℝ) (f : S → ℝ) : μ.avg (fun s => c * f s) = c * μ.avg f := by
  rw [avg,avg,mul_sum]
  exact sum_congr rfl fun s _ => mul_left_comm _ _ _

theorem sub (f g : S → ℝ) : μ.avg (fun s => f s - g s) = μ.avg f - μ.avg g := by
  simp only [avg,mul_sub,sum_sub_distrib]

open Classical in
def chance (p : S → Prop) : ℝ := μ.avg fun s => if p s then 1 else 0

theorem improve {p q : S → Prop} (h : ∀ s, p s → q s) : μ.chance p ≤ μ.chance q := by
  apply μ.mono
  intro s
  by_cases hp : p s
  · simp [hp,h s hp]
  · simp [hp]
    split <;> norm_num

theorem yes {p : S → Prop} {f : S → Bool} (h : ∀ s, p s → f s = true) :
    μ.chance p ≤ μ.avg (fun s => Info.bit (f s)) := by
  apply μ.mono
  intro s
  by_cases hp : p s
  · simp [hp,h s hp,Info.bit]
  · cases hf : f s <;> simp [hp,Info.bit]

theorem no {p : S → Prop} {f : S → Bool} (h : ∀ s, p s → f s ≠ true) :
    μ.chance p ≤ 1 - μ.avg (fun s => Info.bit (f s)) := by
  have he : μ.avg (fun s => 1 - Info.bit (f s)) =
      1 - μ.avg (fun s => Info.bit (f s)) := by rw [μ.sub,μ.const]
  rw [← he]
  apply μ.mono
  intro s
  by_cases hp : p s
  · simp [hp,h s hp,Info.bit]
  · cases hf : f s <;> simp [hp,Info.bit]

end Law

variable {V S I : Type} [Fintype S]

def Decides (μ : Law S) (p : S → Decision I) (ρ : ℝ) :=
  ∀ x y, 1 - ρ ≤ μ.chance (fun s => Decision.correct (p s) x y)

def Solves (μ : Law S) (p : S → Task V) (D : ℕ) (ρ : ℝ) (promise : Graph V → Prop) :=
  ∀ A B, promise (A ⊔ B) → 1 - ρ ≤ μ.chance (fun s => Success (p s) D A B)

def CappedCost (p : S → Task V) (q : ℕ) (promise : Graph V → Prop) :=
  ∀ s A B, promise (A ⊔ B) → (p s).cost A B ≤ q

theorem Paths.reduce_law [DecidableEq V] {P : Paths.Family V} (h : Paths.System P)
    {μ : Law S} {p : S → Task V} {D q : ℕ} {ρ : ℝ}
    (hc : CappedCost p q DAG) (hs : Solves μ p D ρ DAG) :
    let t := fun s => Paths.reduceDisj P D (p s)
    Decides μ t ρ ∧ ∀ s x y, (t s).cost x y ≤ q + P.card * D := by
  refine ⟨?_,?_⟩
  · intro x y
    exact le_trans (hs _ _ (Paths.reduce_dag h x y))
      (μ.improve (fun s => Paths.reduce_correct h (p s) x y))
  · intro s x y
    rw [Paths.reduce_cost]
    exact Nat.add_le_add_right (hc s _ _ (Paths.reduce_dag h x y)) _

end
end ShortcutComm
