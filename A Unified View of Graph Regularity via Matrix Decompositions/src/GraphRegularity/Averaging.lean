import GraphRegularity.Upper
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity
variable {V L : Type} [Fintype V] [Fintype L]

def block (f : V → L) (p : V × V) := (f p.1,f p.2)
def averaged (A : Mat V) (d : V → ℝ) (f : V → L) : Mat V :=
  fun p => density A d f (block f p)

structure Graph (V : Type) where
  node : V → ℝ
  edge : Mat V
  positive : ∀ i, 0 < node i
  nonneg : ∀ p, 0 ≤ edge p
  symm : ∀ p, edge p.swap = edge p

def Graph.adj (G : Graph V) := full G.node G.edge

omit [Fintype V] in
theorem Graph.adj_nonneg (G : Graph V) (p : V × V) : 0 ≤ G.adj p :=
  mul_nonneg (mul_pos (G.positive _) (G.positive _)).le (G.nonneg p)

omit [Fintype V] in
theorem Graph.adj_symm (G : Graph V) (p : V × V) : G.adj p.swap = G.adj p := by
  simp [adj,full,G.symm,mul_comm]

variable (A : Mat V) {d : V → ℝ} (f : V → L) (hd : ∀ v, 0 < d v)

omit [Fintype L] in
theorem swap_sum (b : L × L) (h : ∀ p, A p.swap = A p) :
    ∑ p ∈ cell f b.swap, A p = ∑ p ∈ cell f b, A p := by
  rcases b with ⟨u,v⟩
  apply sum_nbij' Prod.swap Prod.swap
  · intro p hp
    simp [cell] at hp ⊢
    tauto
  · intro p hp
    simp [cell] at hp ⊢
    tauto
  · simp
  · simp
  · intro p _
    exact (h p).symm

omit [Fintype L] in
def Graph.coarse (G : Graph V) (f : V → L) (hd : ∀ v, 0 < d v) : Graph V where
  node := d
  positive := hd
  edge := averaged G.adj d f
  nonneg p := div_nonneg (sum_nonneg fun q _ => G.adj_nonneg q) (weight_nonneg _ _ _)
  symm p := by
    change density G.adj d f (block f p).swap = _
    have hw : ∀ q, root d (Prod.swap q) ^ 2 = root d q ^ 2 := by
      intro q
      rw [root_sq hd,root_sq hd,mul_comm]
      rfl
    unfold density weight averaged
    rw [swap_sum G.adj f _ G.adj_symm,swap_sum (fun q => root d q ^ 2) f _ hw]
    rfl

omit [Fintype L] in
theorem average_identity {H : Mat V} (hd : ∀ v, 0 < d v)
    (hh : ∀ p q : V × V, f p.1 = f q.1 → f p.2 = f q.2 → H p = H q) :
    A - full d (averaged A d f) =
    (A - full d H) - full d (averaged (A - full d H) d f) := by
  funext p
  have hw : 0 < weight d f (block f p) :=
    sum_pos (fun q _ => pow_pos (root_pos hd q) 2) ⟨p,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have he : ∑ q ∈ cell f (block f p), full d H q = weight d f (block f p) * H p := by
    rw [weight,sum_mul]
    apply sum_congr rfl
    intro q hq
    have e := (mem_filter.mp hq).2
    rw [root_sq hd,full,hh q p (congrArg Prod.fst e) (congrArg Prod.snd e)]
  have hu : averaged (A - full d H) d f p = averaged A d f p - H p := by
    simp only [averaged,density,Pi.sub_apply,sum_sub_distrib,he,sub_div]
    rw [mul_div_cancel_left₀ _ hw.ne']
  simp only [Pi.sub_apply,full,hu]
  ring

omit [Fintype L] in
def side (d : V → ℝ) (f : V → L) (S : V → Bool) (b : L) :=
  ∑ i, if f i = b ∧ S i then d i else 0

def frac (d : V → ℝ) (f : V → L) (S : V → Bool) (b : L) :=
  side d f S b / side d f (fun _ => true) b

omit [Fintype L] in
theorem frac_bounds (hd : ∀ v, 0 < d v) (S : V → Bool) (b : L) :
    0 ≤ frac d f S b ∧ frac d f S b ≤ 1 := by
  have hn (T : V → Bool) : 0 ≤ side d f T b := by
    apply sum_nonneg
    intro i _
    split
    · exact (hd i).le
    · exact le_rfl
  refine ⟨div_nonneg (hn _) (hn _), ?_⟩
  apply div_le_one_of_le₀ _ (hn _)
  apply sum_le_sum
  intro i _
  by_cases h : f i = b <;> simp [h]
  split <;> simp [(hd i).le]

omit [Fintype L] in
theorem factor (d : V → ℝ) (C : Cut V) (b : L × L) :
    (∑ p ∈ cell f b, if inside C p then d p.1 * d p.2 else 0) =
    side d f C.1 b.1 * side d f C.2 b.2 := by
  rw [cell,sum_filter,Fintype.sum_prod_type,side,side,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  rcases b with ⟨u,v⟩
  intro j _
  by_cases h : f i = u <;> by_cases g : f j = v <;>
    cases a : C.1 i <;> cases z : C.2 j <;> simp [h,g,a,z,inside]

omit [Fintype L] in
theorem weight_factor (hd : ∀ v, 0 < d v) (b : L × L) :
    weight d f b = side d f (fun _ => true) b.1 * side d f (fun _ => true) b.2 := by
  simpa [weight,root_sq hd,inside] using
    factor f d (fun _ => true, fun _ => true) b

theorem transfer (hd : ∀ v, 0 < d v) (C : Cut V) :
    rect (full d (averaged A d f)) C =
    ∑ p, A p * frac d f C.1 (f p.1) * frac d f C.2 (f p.2) := by
  rw [rect,← sum_fiberwise univ (block f),← sum_fiberwise univ (block f)
    (fun p => A p * frac d f C.1 (f p.1) * frac d f C.2 (f p.2))]
  apply sum_congr rfl
  intro b _
  calc
    _ = (∑ p ∈ cell f b, if inside C p then d p.1 * d p.2 else 0) * density A d f b := by
      rw [sum_mul]
      apply sum_congr rfl
      intro p hp
      have he : block f p = b := (mem_filter.mp hp).2
      simp [full, averaged,he,ite_mul]
    _ = (∑ p ∈ cell f b, A p) * frac d f C.1 b.1 * frac d f C.2 b.2 := by
      rw [factor,density,weight_factor f hd,frac,frac]
      simp only [div_eq_mul_inv,mul_inv]
      ring
    _ = _ := by
      rw [sum_mul, sum_mul]
      apply sum_congr rfl
      intro p hp
      have he : block f p = b := (mem_filter.mp hp).2
      rw [← he]
      rfl

end GraphRegularity
