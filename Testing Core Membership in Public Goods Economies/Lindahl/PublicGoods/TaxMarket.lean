import PublicGoods.Edges
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace PublicGoods.Market
open Economy
variable {ι : Type} [Fintype ι] {E : Economy ι} {L : Jet ι} {a : Vec ι}

/-- Elliott–Golub (2013 working paper), Def. 6. A proposed common profile
must be affordable at its own effort-dependent income for each participant. -/
def affordable (P : ι → ι → ℝ) (i : ι) (x : Vec ι) :=
  (∑ j ∈ Finset.univ.erase i, P i j * x j) ≤ x i * ∑ j ∈ Finset.univ.erase i, P j i

def Lindahl (D : Set (Vec ι)) (u : Vec ι → Vec ι) (a : Vec ι) :=
  a ∈ D ∧ ∃ P : ι → ι → ℝ, ∀ i, affordable P i a ∧
    ∀ x ∈ D, affordable P i x → u x i ≤ u a i

/-- Def. 12. The matrix is balanced down the columns. -/
def Clearing (P : ι → ι → ℝ) := ∀ j, ∑ i, P i j = 0

def posted (D : Set (Vec ι)) (u : Vec ι → Vec ι) (a : Vec ι) :=
  a ∈ D ∧ ∃ P : ι → ι → ℝ, Clearing P ∧ ∀ i,
    (∑ j, P i j * a j) ≤ 0 ∧ ∀ x ∈ D, (∑ j, P i j * x j) ≤ 0 → u x i ≤ u a i

def closePrice (P : ι → ι → ℝ) (i j : ι) :=
  P i j - if i = j then ∑ k, P k j else 0

theorem clears (P : ι → ι → ℝ) : Clearing (closePrice P) := by
  intro j
  simp [closePrice,Finset.sum_sub_distrib]

theorem net (P : ι → ι → ℝ) (i : ι) (x : Vec ι) :
    affordable P i x ↔ ∑ j, closePrice P i j * x j ≤ 0 := by
  have h1 := Finset.sum_erase_add (s := Finset.univ) (fun j => P i j * x j) (Finset.mem_univ i)
  have h2 := Finset.sum_erase_add (s := Finset.univ) (fun j => P j i) (Finset.mem_univ i)
  simp only [affordable, closePrice,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,← h1,← h2]
  constructor <;> intro h <;> linarith

theorem tax_iff_posted (D : Set (Vec ι)) (u : Vec ι → Vec ι) :
    Lindahl D u a ↔ posted D u a := by
  constructor
  · rintro ⟨ha,P,h⟩
    refine ⟨ha,closePrice P,clears P,fun i => ?_⟩
    simp only [← net]
    exact h i
  rintro ⟨ha,P,hc,h⟩
  have he : closePrice P = P := by ext i j; simp [closePrice,hc j]
  refine ⟨ha,P,fun i => ?_⟩
  simp only [net,he]
  exact h i

def row (P : ι → ι → ℝ) : Jet ι :=
  fun i => ∑ j, P i j • ContinuousLinearMap.proj j

theorem row_eval (P : ι → ι → ℝ) (i : ι) (x : Vec ι) :
    row P i x = ∑ j, P i j * x j := by
  simp [row]

theorem balances {P : ι → ι → ℝ} (hc : Clearing P) (x : Vec ι) :
    ∑ i, row P i x = 0 := by
  simp only [row_eval]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => by rw [← Finset.sum_mul,hc j,zero_mul]

theorem spends {q : Jet ι} (h : ∀ x, ∑ i, q i x = 0)
    (hle : ∀ i, q i a ≤ 0) (i : ι) : q i a = 0 := by
  refine le_antisymm (hle i) (le_of_not_gt fun hneg => ?_)
  have hi := Finset.sum_neg' (s := Finset.univ) (f := fun j => q j a)
    (fun j _ => hle j) ⟨i,Finset.mem_univ _,hneg⟩
  exact hi.ne (h a)

theorem expansion (q : Jet ι) (i : ι) (x : Vec ι) :
    ∑ j, q i (vertex j) * x j = q i x := by
  have he : ∑ j, x j • vertex j = x := by ext; simp [Finset.sum_apply,vertex]
  simpa [mul_comm] using congrArg (q i) he

/-- Exact bridge on the entire cube, with no smoothness premise. -/
theorem tax_iff_budget (ha : a ∈ Box) :
    Lindahl Box E.u a ↔ E.BudgetSupported a := by
  rw [tax_iff_posted]
  constructor
  · rintro ⟨_,P,hc,ho⟩
    simp only [← row_eval] at ho
    exact ⟨row P,balances hc,spends (balances hc) (fun i => (ho i).1),fun i => (ho i).2⟩
  rintro ⟨q,hc,hz,ho⟩
  refine ⟨ha,fun i j => q i (vertex j),fun j => hc _,fun i => ?_⟩
  simp only [expansion,hz,le_refl,true_and]
  exact ho i

end PublicGoods.Market
