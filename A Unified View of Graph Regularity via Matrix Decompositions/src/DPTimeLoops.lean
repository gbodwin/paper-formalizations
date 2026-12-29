import DPTime
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.DPTime
open Algorithmic Algorithmic.Fast GraphRegularity.Dynamic Loops Calibrated
variable {V : Type} [Fintype V]

/-- The generator may repeat a padded side. Count all requests, including invalid
padding sizes, and charge for processing before duplicate removal. -/
def generated (A : Mat V) := (active A).powerset.card * (Fintype.card V+1)

theorem zero_pad (A : Mat V) (S : Finset V) : pad A S 0 = S := by
  have h : 0 ≤ (active A)ᶜ.card := Nat.zero_le _
  rw [pad,dite_eq_left h,card_eq_zero.mp (exists_subset_card_eq h).choose_spec.2,union_empty]

theorem generated_le (A : Mat V) :
    generated A ≤ (pool A).card * (Fintype.card V+1) := by
  have sub : (active A).powerset ⊆ pool A := by
    intro S hs
    exact mem_biUnion.mpr ⟨S,hs,mem_image.mpr ⟨0,mem_range.mpr (by omega),zero_pad A S⟩⟩
  exact Nat.mul_le_mul_right _ (card_le_card sub)

theorem pool_le_generated (A : Mat V) : (pool A).card ≤ generated A := by
  rw [generated,card_powerset]
  exact Loops.size A

variable [Nonempty V]
def evaluateLoops (A : Mat V) (Q : Mat V → Cut V) (κ : ℕ) (ε : ℝ) : Result V :=
  if useDP A then evaluate A (initial A (tol κ (ε/2) (m A)) Q κ)
  else (bestSide A (pool A), charge (generated A))

theorem evaluateLoops_eq (A : Mat V) (Q : Mat V → Cut V) (κ : ℕ) (ε : ℝ) :
    (evaluateLoops A Q κ ε).1 = Loops.solve A Q κ ε := by
  unfold evaluateLoops Loops.solve
  split
  · exact evaluate_eq _ _ _ _
  · rfl

/-- The extra polynomial term handles raw generation of padded sides. Its
coefficient depends only on the fixed family constant. -/
def poly (n d : ℕ) := (2*(n+1)^2)^4 + d*(n+1)^2

def schedule (n c q d : ℕ) := 2*n*charge (2^(4*Fast.exponent c q) + poly n d)

theorem evaluate_schedule (A : Mat V) {c q : ℕ} {r : Option (Output V)}
    (h : Cap r c q) (d : ℕ) : (evaluate A r).2 ≤ schedule (Fintype.card V) c q d :=
  (evaluate_bound A r h).trans (Nat.mul_le_mul_left _
    (charge_mono (Nat.add_le_add_left (Nat.le_add_right _ _) _)))

theorem loop_schedule {A : Mat V} {Q : Mat V → Cut V} {κ c q d : ℕ} {ε : ℝ}
    (h : if useDP A then Cap (initial A (tol κ (ε/2) (m A)) Q κ) c q
      else (pool A).card ≤ d * (Fintype.card V + 1)) :
    (evaluateLoops A Q κ ε).2 ≤ schedule (Fintype.card V) c q d := by
  unfold evaluateLoops
  split
  next yes =>
    rw [ite_eq_left yes] at h
    exact evaluate_schedule _ h d
  next no =>
    rw [ite_eq_right no] at h
    have cap := (generated_le A).trans (Nat.mul_le_mul_right _ h)
    rw [mul_assoc,← sq] at cap
    have lim : generated A ≤ poly (Fintype.card V) d := cap.trans (Nat.le_add_left _ _)
    have bound : generated A ≤ 2^(4*Fast.exponent c q) + poly (Fintype.card V) d :=
      lim.trans (Nat.le_add_left _ _)
    exact (charge_mono bound).trans (Nat.le_mul_of_pos_left _ (by positivity))

/-- The search cost S is paid once. P bounds the cost per slot, including
arithmetic on the instance, processing one key or scoring a subset. -/
def cost (S P : ℕ) (res : Result V) := S + P*res.2
def polynomial (n d S P : ℕ) := S + (P*(2*n)*(poly n d + 3)^2)^2
def bound (n c q d S P : ℕ) := 2^(16*Fast.exponent c q) + polynomial n d S P

theorem separate (x y : ℕ) : x*y ≤ x^2+y^2 := by
  rw [sq,sq]
  rcases le_total x y with h|h
  · exact (Nat.mul_le_mul_right _ h).trans (Nat.le_add_left _ _)
  · exact (Nat.mul_le_mul_left _ h).trans (Nat.le_add_right _ _)

omit [Fintype V] [Nonempty V] in
theorem composition {n c q d : ℕ} {R : Result V} (h : R.2 ≤ schedule n c q d)
    (S P : ℕ) : cost S P R ≤ bound n c q d S P := by
  let x := 2^(4*Fast.exponent c q)
  let y := poly n d
  have hx : 0 < x := by unfold x; positivity
  have gap : x + y + 2 ≤ x * (y+3) := by
    have z := Nat.le_mul_of_pos_left y hx
    rw [mul_add]
    omega
  have eq : (x^2)^2 = 2^(16*Fast.exponent c q) := by
    unfold x
    rw [← pow_mul,← pow_mul]
    congr 1
    ring
  calc
    cost S P R ≤ S + P*(2*n*((x+y+2)^2)) := Nat.add_le_add_left (Nat.mul_le_mul_left P h) S
    _ ≤ S + P*(2*n*((x*(y+3))^2)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left gap 2))) S
    _ = S + x^2*(P*(2*n)*(y+3)^2) := by ring
    _ ≤ S + ((x^2)^2 + (P*(2*n)*(y+3)^2)^2) := Nat.add_le_add_left (separate _ _) _
    _ = bound n c q d S P := by rw [eq,add_left_comm]; rfl

end GraphRegularity.DPTime
