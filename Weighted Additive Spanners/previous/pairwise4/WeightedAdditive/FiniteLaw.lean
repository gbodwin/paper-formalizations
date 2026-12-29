import WeightedAdditive.Statements
open Finset
open scoped Classical
noncomputable section
namespace WA
variable {V : Type} {G : Graph V} {F H A B : Ed V} {Z Y : Finset V}
  {x y z : V} {a b c : ℝ} {i j d : ℕ}

variable {α β : Type}

structure Law (α : Type) where
  space : Finset α
  mass : α → ℝ
  nn : ∀ x ∈ space, 0 ≤ mass x
  total : ∑ x ∈ space, mass x = 1

def ind (p : Prop) : ℝ := if p then 1 else 0

theorem ind_yes {p : Prop} (h : p) : ind p = 1 := by simp [ind,h]
theorem ind_no {p : Prop} (h : ¬p) : ind p = 0 := by simp [ind,h]
theorem ind_nn (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> simp
theorem ind_le (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> simp
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_yes hp,ind_yes (h hp)]
  rw [ind_no hp]; exact ind_nn _
theorem ind_not (p : Prop) : ind (¬p) + ind p = 1 := by by_cases h : p <;> simp [ind,h]
theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases h : p <;> simp [ind,h]

theorem ind_card (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (#(S.filter p) : ℝ) = ∑ x ∈ S, ind (p x) := by
  have h : ∀ x, ind (p x) = if p x then (1:ℝ) else 0 :=
    fun x => by by_cases hp : p x <;> simp [ind,hp]
  simp_rw [h]
  rw [← sum_filter]
  simp

namespace Law
variable (μ : Law α) (ν : Law β)
def avg (f : α → ℝ) := ∑ x ∈ μ.space, μ.mass x * f x
def prob (p : α → Prop) := μ.avg (fun x => ind (p x))

theorem mono {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : μ.avg f ≤ μ.avg g :=
  sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (h x) (μ.nn _ hx))

theorem prob_mono {p q : α → Prop} (h : ∀ x, p x → q x) : μ.prob p ≤ μ.prob q :=
  μ.mono (fun x => ind_mono (h x))

theorem add (f g : α → ℝ) : μ.avg (fun x => f x + g x) = μ.avg f + μ.avg g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem mul (r : ℝ) (f : α → ℝ) : μ.avg (fun x => r * f x) = r * μ.avg f := by
  simp only [avg,mul_sum,mul_left_comm r]

theorem scale (f : α → ℝ) (r : ℝ) : μ.avg (fun x => f x * r) = μ.avg f * r := by
  simp only [avg,sum_mul,mul_assoc]

theorem const (r : ℝ) : μ.avg (fun _ => r) = r := by rw [avg,← sum_mul,μ.total,one_mul]

theorem summation (S : Finset β) (f : β → α → ℝ) :
    μ.avg (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, μ.avg (f i) := by
  simp only [avg,mul_sum]; rw [sum_comm]

theorem nnProb (p : α → Prop) : 0 ≤ μ.prob p :=
  (μ.const 0).symm.le.trans (μ.mono (fun _ => ind_nn _))

theorem complement (p : α → Prop) : μ.prob (fun x => ¬p x) + μ.prob p = 1 := by
  unfold prob
  rw [← μ.add]
  simp only [ind_not,μ.const]

theorem surely (p : α → Prop) (h : ∀ x, p x) : μ.prob p = 1 := by
  have eq : (fun x => ind (p x)) = fun _ => (1:ℝ) := funext fun x => ind_yes (h x)
  rw [prob,eq,μ.const]

theorem small (f : α → ℝ) : ∃ x ∈ μ.space, 0 < μ.mass x ∧ f x ≤ μ.avg f := by
  let S := μ.space.filter fun x => 0 < μ.mass x
  have pos : S.Nonempty := by
    by_contra h
    have eq : ∑ x ∈ μ.space, μ.mass x = 0 := sum_eq_zero fun x hx =>
      le_antisymm (le_of_not_gt (fun hp => h ⟨x,mem_filter.mpr ⟨hx,hp⟩⟩)) (μ.nn x hx)
    linarith [μ.total]
  obtain ⟨x,hx,m⟩ := exists_min_image S f pos
  obtain ⟨hx,px⟩ := mem_filter.mp hx
  refine ⟨x,hx,px,(μ.const (f x)).symm.le.trans ?_⟩
  apply sum_le_sum
  intro y hy
  rcases (μ.nn y hy).eq_or_lt with h|h
  · simp [← h]
  exact mul_le_mul_of_nonneg_left (m y (mem_filter.mpr ⟨hy,h⟩)) h.le

def independent : Law (α × β) where
  space := μ.space ×ˢ ν.space
  mass := fun x => μ.mass x.1 * ν.mass x.2
  nn := fun x hx => mul_nonneg (μ.nn _ (mem_product.mp hx).1) (ν.nn _ (mem_product.mp hx).2)
  total := by
    rw [sum_product]
    simp only [← mul_sum,ν.total,mul_one,μ.total]

theorem nested (f : α × β → ℝ) :
    (μ.independent ν).avg f = μ.avg (fun x => ν.avg fun y => f (x,y)) := by
  simp only [avg,independent,sum_product,mul_sum,mul_assoc]

theorem left (f : α → ℝ) : (μ.independent ν).avg (fun z => f z.1) = μ.avg f := by
  rw [nested]; simp only [const]

theorem right (g : β → ℝ) : (μ.independent ν).avg (fun z => g z.2) = ν.avg g := by
  rw [nested]; exact μ.const (ν.avg g)

theorem joint (p : α → Prop) (q : β → Prop) :
    (μ.independent ν).prob (fun z => p z.1 ∧ q z.2) = μ.prob p * ν.prob q := by
  unfold prob
  rw [nested]
  simp only [ind_and,ν.mul,μ.scale]

end Law

structure Rate where
  p : ℝ
  lo : 0 ≤ p
  hi : p ≤ 1

def bern (V : Type) [Fintype V] (r : Rate) : Law (Finset V) where
  space := univ.powerset
  mass := fun S => r.p ^ #S * (1-r.p)^#(univ \ S)
  nn := fun _ _ => mul_nonneg (pow_nonneg r.lo _) (pow_nonneg (sub_nonneg.mpr r.hi) _)
  total := by
    have h := prod_add (fun _ : V => r.p) (fun _ => 1-r.p) univ
    simpa only [prod_const,show r.p+(1-r.p)=1 by ring, one_pow] using h.symm

variable [Fintype V] (r : Rate)
theorem avoid (T : Finset V) :
    (bern V r).prob (fun S => Disjoint S T) = (1-r.p)^#T := by
  let f := fun x => if x ∉ T then r.p else 0
  have h := prod_add f (fun _ => 1-r.p) univ
  have eq : ∀ x, f x + (1-r.p) = if x ∈ T then 1-r.p else 1 := by
    intro x
    by_cases hx : x ∈ T <;> simp [f,hx]
  simp_rw [eq] at h
  rw [← prod_filter,filter_mem_eq_inter,univ_inter,prod_const] at h
  rw [h,Law.prob,Law.avg]
  apply sum_congr rfl
  intro S _
  change r.p ^ #S * (1-r.p)^#(univ \ S) * ind (Disjoint S T) = _
  unfold f
  rw [prod_ite_zero,prod_const,prod_const]
  have he : (∀ i ∈ S, i ∉ T) ↔ Disjoint S T := by
    exact (disjoint_left (s := S) (t := T)).symm
  by_cases hd : Disjoint S T
  · simp [ind,hd,he]
  simp [ind,hd,he]

end WA
