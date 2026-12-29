import Quotient18
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Compress
variable {V L J : Type} [Fintype V] [Fintype L] [Fintype J]

def extend (e : V → ℝ) (f : V → L) (M : Mat L) : Mat V := fun p =>
  e p.1 * e p.2 * (M (block f p) / weight e f (block f p))

omit [Fintype L] in
theorem extend_push (e : V → ℝ) (f : V → L) (A : Mat V) :
    extend e f (push A f) = full e (averaged A e f) := rfl

omit [Fintype L] in
theorem extend_sub (e : V → ℝ) (f : V → L) (M N : Mat L) :
    extend e f (M-N) = extend e f M - extend e f N := by
  funext p
  simp [extend,sub_div,mul_sub]

theorem rect_extend {e : V → ℝ} (he : ∀ i, 0 < e i) (f : V → L) (M : Mat L)
    (C : Cut V) : ∃ D, |rect (extend e f M) C| ≤ |rect M D| := by
  have h : rect (extend e f M) C =
      ∑ b : L × L, M b * frac e f C.1 b.1 * frac e f C.2 b.2 := by
    rw [rect,← sum_fiberwise univ (block f)]
    apply sum_congr rfl
    intro b _
    calc
      _ = (∑ p ∈ cell f b, if inside C p then e p.1 * e p.2 else 0) * (M b / weight e f b) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro p hp
        have hb : block f p = b := (mem_filter.mp hp).2
        simp [extend,hb,ite_mul]
      _ = _ := by
        rw [GraphRegularity.factor f e C b,weight_factor f he]
        simp only [frac,div_eq_mul_inv,mul_inv]
        ring
  rw [h]
  exact round_two M _ _ (frac_bounds f he _) (frac_bounds f he _)

def restrict (M : Mat L) (g : L → J) (b : J × J) : Mat L :=
  fun p => if block g p = b then M p else 0

theorem tests_extend {e : V → ℝ} (he : ∀ i, 0 < e i) (f : V → L) (M : Mat L)
    (g : L → J) (C : J × J → Cut V) (hc : Within (g ∘ f) C) :
    ∃ D, Within g D ∧ tests (extend e f M) C ≤ tests M D := by
  choose S hs using fun b => rect_extend he f (restrict M g b) (C b)
  let D : J × J → Cut L := fun b =>
    (fun i => decide (g i = b.1) && (S b).1 i, fun j => decide (g j = b.2) && (S b).2 j)
  refine ⟨D,?_,sum_le_sum fun b _ => ?_⟩
  · intro b p h
    simp [inside,D] at h
    exact Prod.ext h.1.1 h.2.1
  · have u : rect (extend e f M) (C b) = rect (extend e f (restrict M g b)) (C b) := by
      apply sum_congr rfl
      intro p _
      by_cases h : inside (C b) p
      · have eq : block g (block f p) = b := hc b p h
        simp [extend,restrict,eq]
      · simp [h]
    have v : rect M (D b) = rect (restrict M g b) (S b) := by
      apply sum_congr rfl
      intro p _
      rcases b with ⟨x,y⟩
      by_cases hx : g p.1 = x <;> by_cases hy : g p.2 = y <;>
        simp [D,inside,restrict,block,hx,hy]
    rw [u,v]
    exact hs b

omit [Fintype L] in
theorem nonempty_side {e : V → ℝ} (he : ∀ i, 0 < e i) (f : V → L) (i : V) :
    0 < side e f (fun _ => true) (f i) := by
  apply sum_pos' _ ⟨i,mem_univ _,by simp [he]⟩
  intro j _
  split <;> simp [(he j).le]

omit [Fintype L] in
def lift {e : V → ℝ} (he : ∀ i, 0 < e i) (f : V → L) (H : Graph L) : Graph V where
  node i := e i * H.node (f i) / side e f (fun _ => true) (f i)
  positive i := div_pos (mul_pos (he i) (H.positive _)) (nonempty_side he f i)
  edge p := H.edge (block f p)
  symm p := H.symm (block f p)
  nonneg _ := H.nonneg _

omit [Fintype L] in
theorem lift_adj {e : V → ℝ} (he : ∀ i, 0 < e i) (f : V → L) (H : Graph L) :
    (lift he f H).adj = extend e f H.adj := by
  funext p
  rw [extend,weight_factor f he]
  simp only [Graph.adj,full,lift,block,div_eq_mul_inv,mul_inv]
  ring

omit [Fintype L] [Fintype J] in
theorem lift_constant {e : V → ℝ} (he : ∀ i, 0 < e i) (f : V → L)
    {H : Graph L} {g : L → J} (hh : ConstantOn g H) : ConstantOn (g ∘ f) (lift he f H) :=
  fun p q hp hq => hh (block f p) (block f q) hp hq

omit [Fintype L] in
def quotient (G : Graph V) (f : V → L) : Graph L where
  node _ := 1
  positive _ := one_pos
  edge := push G.adj f
  nonneg _ := sum_nonneg (fun p _ => G.adj_nonneg p)
  symm _ := swap_sum _ f _ G.adj_symm

omit [Fintype L] in
theorem quotient_adj (G : Graph V) (f : V → L) :
    (quotient G f).adj = push G.adj f := by
  funext p
  simp [Graph.adj,quotient,full]

end GraphRegularity.Compress
