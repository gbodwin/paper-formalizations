import PublicGoods.Tester
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace PublicGoods.Economy
variable {ι : Type} [Fintype ι] {E : Economy ι} {x : Vec ι} {p : Price ι}

def Primal (E : Economy ι) (x : Vec ι) : Set (Rows ι × ℝ) :=
  {w | (∀ i, w.1 i ∈ Icc 0 x) ∧ ∀ i j, w.2 ≤ E.margin x w.1 i j}

theorem primal_convex (E : Economy ι) (hx : x ∈ Box) : Convex ℝ (E.Primal x) := by
  rintro ⟨Y,r⟩ ⟨hY,hr⟩ ⟨Z,s⟩ ⟨hZ,hs⟩ a b ha hb he
  refine ⟨fun i => (convex_Icc _ _) (hY i) (hZ i) ha hb he,?_⟩
  intro i j
  have hl : a * r + b * s ≤ a * E.margin x Y i j + b * E.margin x Z i j :=
    add_le_add (mul_le_mul_of_nonneg_left (hr i j) ha) (mul_le_mul_of_nonneg_left (hs i j) hb)
  refine hl.trans ?_
  by_cases h : i = j
  · subst j
    have sub : Icc 0 x ⊆ Box := Icc_subset_Icc le_rfl hx.2
    have hu := (E.conc i).2 (sub (hY i)) (sub (hZ i)) ha hb he
    simp only [margin, ↓reduceIte, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hu ⊢
    linarith [congrArg (fun t => t * E.u x i) he]
  simp [margin,h]
  linarith

theorem primal_zero (hx : x ∈ Box) (hn : ∀ y ∈ Icc 0 x, ¬ ∀ i, E.u x i < E.u y i) :
    ((fun _ => x), (0:ℝ)) ∈ E.Primal x ∧
      IsMaxOn Prod.snd (E.Primal x) ((fun _ => x), (0:ℝ)) := by
  refine ⟨⟨fun _ => ⟨hx.1,le_rfl⟩,fun i j => by simp [margin]⟩,?_⟩
  rintro ⟨Y,r⟩ ⟨hY,hr⟩
  exact le_of_not_gt fun h => no_margin hx hn ⟨Y,hY,fun i j => h.trans_le (hr i j)⟩

/-- Normalized multipliers for the finite hypograph constraints. Box bounds
are kept in the domain of the Lagrangian. -/
def Multiplier (E : Economy ι) (x : Vec ι) (p : Price ι) (z : ℝ) :=
  Monotone p ∧ p 1 = 1 ∧ ∀ Y : Rows ι, (∀ i, Y i ∈ Icc 0 x) → p (E.margin x Y) ≤ z

theorem multiplier_bound {z : ℝ} (hp : E.Multiplier x p z)
    {w : Rows ι × ℝ} (hw : w ∈ E.Primal x) : w.2 ≤ z := by
  have hle : w.2 • (1 : Rows ι) ≤ E.margin x w.1 := fun i j => by simpa using hw.2 i j
  have h := (hp.1 hle).trans (hp.2.2 _ hw.1)
  simpa [hp.2.1] using h

theorem multiplier_exists (hx : x ∈ Box) (hn : ∀ y ∈ Icc 0 x, ¬ ∀ i, E.u x i < E.u y i) :
    ∃ q, E.Multiplier x q 0 := by
  obtain ⟨q,hq⟩ := prices_exist hx hn
  have h1 := hq.1 1 fun _ _ => zero_lt_one
  refine ⟨(q 1)⁻¹ • q,fun _ _ h => mul_le_mul_of_nonneg_left (price_mono hq h)
    (inv_nonneg.mpr h1.le), ?_, fun Y hy => mul_nonpos_of_nonneg_of_nonpos
      (inv_nonneg.mpr h1.le) (hq.2 Y hy)⟩
  exact inv_mul_cancel₀ h1.ne'

variable [Nonempty ι]
theorem multiplier_price (hp : E.Multiplier x p 0) : p ∈ E.Prices x := by
  refine ⟨fun m hm => ?_,hp.2.2⟩
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image (Finset.univ : Finset (ι × ι))
    (fun t => m t.1 t.2) Finset.univ_nonempty
  have hl : m k.1 k.2 • (1 : Rows ι) ≤ m := fun i j => by
    simpa using hk (i,j) (Finset.mem_univ _)
  have hh := hp.1 hl
  rw [map_smul,smul_eq_mul,hp.2.1,mul_one] at hh
  exact (hm _ _).trans_le hh

def simplex (ι : Type) [Fintype ι] : Set (Vec ι) := {w | 0 ≤ w ∧ ∑ i, w i = 1}

def cost (c w : Vec ι) := ∑ i, w i * c i

def vertex (i : ι) : Vec ι := fun j => if j = i then 1 else 0

omit [Nonempty ι] in
theorem simplex_lp (c : Vec ι) (i : ι) :
    (vertex i ∈ simplex ι ∧ IsMinOn (cost c) (simplex ι) (vertex i)) ↔ ∀ j, c i ≤ c j := by
  have hv (j : ι) : vertex j ∈ simplex ι :=
    ⟨fun k => by by_cases he : k = j <;> simp [vertex,he],by simp [vertex]⟩
  have he (j : ι) : cost c (vertex j) = c j := by simp [cost,vertex]
  constructor
  · exact fun h j => by rw [← he i,← he j]; exact h.2 (hv j)
  intro h
  refine ⟨hv i,?_⟩
  intro w hw
  change cost c (vertex i) ≤ cost c w
  rw [he]
  calc
    c i = (∑ j, w j) * c i := by rw [hw.2,one_mul]
    _ ≤ cost c w := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hw.1 j)

end PublicGoods.Economy

