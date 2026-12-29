import PublicGoods.Residual
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace PublicGoods.Economy
variable {ι : Type} [Fintype ι] {S : Finset ι}

/-- Residual LP, with the scalar first and zeros padded to original indices. -/
def packed (S : Finset ι) (x v : Vec S) : ℝ × Vec ι := (mass (x-v), pad S (x-v))
def PackLP (S : Finset ι) (x : Vec S) (p : Price S) := packed S x '' LP x p 0

omit [Fintype ι] in
theorem pack_convex (x : Vec S) (p : Price S) : Convex ℝ (PackLP S x p) := by
  rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ a b ha hb he
  refine ⟨a • v + b • w,(lp_convex _ _ _) hv hw ha hb he,?_⟩
  have he' : x - (a • v + b • w) = a • (x-v) + b • (x-w) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul]
  apply Prod.ext
  · change mass (x - (a • v + b • w)) = a * mass (x-v) + b * mass (x-w)
    rw [he']
    simp only [mass,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,Finset.mul_sum]
  ext i
  by_cases hi : i ∈ S <;> simp [packed,he',pad,hi]

omit [Fintype ι] in
theorem packed_mass (x v : Vec S) : (packed S x v).1 = mass x - mass v := by
  simp [packed,mass,Finset.sum_sub_distrib]

omit [Fintype ι] in
theorem pack_iff {x v : Vec S} {p : Price S} :
    IsMinOn Prod.fst (PackLP S x p) (packed S x v) ↔ IsMaxOn mass (LP x p 0) v := by
  constructor
  · intro h w hw
    have hh : (packed S x v).1 ≤ (packed S x w).1 := h ⟨w,hw,rfl⟩
    rw [packed_mass,packed_mass] at hh
    exact (sub_le_sub_iff_left _).mp hh
  rintro h _ ⟨w,hw,rfl⟩
  change (packed S x v).1 ≤ (packed S x w).1
  rw [packed_mass,packed_mass]
  exact sub_le_sub_left (h hw) _

def PackOut (S : Finset ι) (x : Vec S) (p : Price S) :=
  {w // w ∈ PackLP S x p ∧ IsMinOn Prod.fst (PackLP S x p) w}

def solvePack (S : Finset ι) (x : Vec S) (p : Price S) (hx : 0 ≤ x) : PackOut S x p :=
  let v := linearQuery exactOracle x p ⟨0,lp_zero hx p⟩
  ⟨packed S x v.val,⟨v.val,v.prop.1,rfl⟩,pack_iff.mpr v.prop.2⟩

def positiveSet (r : Vec ι) := Finset.univ.filter (fun i => 0 < r i)

theorem pack_progress {E : Economy ι} {a : Vec ι} (ha : a ∈ Box) (hs : E.Survive a S)
    [Nonempty S] {x : Vec S} {p : Price S}
    (hg : (E.project S).Opt (restrict S a) (restrict S (E.u a)) x)
    (hn : (E.project S).gain (restrict S (E.u a)) x ≤ 0)
    (hp : p ∈ (E.project S).Prices x) (w : PackOut S x p) :
    let T := positiveSet w.val.2
    E.Survive a T ∧ T.card < S.card ∧ (T.Nonempty ↔ 0 < w.val.1) := by
  rcases w with ⟨_,⟨v,hv,rfl⟩,hm⟩
  exact ⟨survive_residual ha hs hg hn hp hv,remaining_lt hp hv (pack_iff.mp hm),
    remaining_pos (sub_nonneg.mpr hv.1.2)⟩

def FloorLP (t : Vec ι) := {z : ℝ | ∀ i, z ≤ t i}
def FloorOut (t : Vec ι) := {z // z ∈ FloorLP t ∧ IsMaxOn id (FloorLP t) z}

omit [Fintype ι] in
theorem floor_convex (t : Vec ι) : Convex ℝ (FloorLP t) := by
  intro r hr s hs a b ha hb he i
  simp only [smul_eq_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hr i) ha)
    (mul_le_mul_of_nonneg_left (hs i) hb)).trans_eq (by rw [← add_mul,he,one_mul])

variable [Nonempty ι]

def solveFloor (t : Vec ι) : FloorOut t := by
  let z := Finset.univ.inf' Finset.univ_nonempty t
  refine ⟨z,fun i => Finset.inf'_le _ (Finset.mem_univ i),fun _ h => ?_⟩
  exact (Finset.le_inf'_iff Finset.univ_nonempty t).mpr (fun i _ => h i)

/-- The objective value is itself the first primal coordinate. -/
def Hypo (E : Economy ι) (a t : Vec ι) :=
  {w : ℝ × Vec ι | w.2 ∈ Icc 0 a ∧ w.1 ≤ E.gain t w.2}

theorem hypo_convex (E : Economy ι) (t : Vec ι) {a : Vec ι} (ha : a ∈ Box) :
    Convex ℝ (E.Hypo a t) := by
  rintro ⟨r,x⟩ ⟨hx,hr⟩ ⟨s,y⟩ ⟨hy,hs⟩ c d hc hd he
  refine ⟨(convex_Icc _ _) hx hy hc hd he,?_⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left hr hc) (mul_le_mul_of_nonneg_left hs hd)).trans
    ((E.gain_concave t ha).2 hx hy hc hd he)

theorem hypo_iff {E : Economy ι} {a t x : Vec ι} {r : ℝ} :
    ((r,x) ∈ E.Hypo a t ∧ IsMaxOn Prod.fst (E.Hypo a t) (r,x)) ↔
      E.Opt a t x ∧ r = E.gain t x := by
  constructor
  · rintro ⟨⟨hx,hr⟩,hm⟩
    have hb (y) (hy : y ∈ Icc 0 a) : E.gain t y ≤ r :=
      hm (show (E.gain t y,y) ∈ E.Hypo a t from ⟨hy,le_rfl⟩)
    exact ⟨⟨hx,fun _ hy => (hb _ hy).trans hr⟩,le_antisymm hr (hb _ hx)⟩
  rintro ⟨h,rfl⟩
  exact ⟨⟨h.1,le_rfl⟩,fun _ hw => hw.2.trans (h.2 hw.1)⟩

end PublicGoods.Economy

