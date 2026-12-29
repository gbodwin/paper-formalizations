import PublicGoods.Scaling
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace PublicGoods.Market
open Economy
variable {ι : Type} [Fintype ι] {E : Economy ι} {L : Jet ι} {a : Vec ι}

def Orthant (ι : Type) := Set.Ici (0 : Vec ι)

/-- On the common part of the domains, a profitable large purchase would
also give a profitable affordable small move towards it. -/
theorem localize {F : Vec ι → Vec ι} (ha : a ∈ Box) (hs : Slack a)
    (hc : ∀ i, ConcaveOn ℝ (Orthant ι) (fun x => F x i))
    (he : Set.EqOn F E.u Box) :
    Lindahl (Orthant ι) F a ↔ Lindahl Box E.u a := by
  rw [tax_iff_posted,tax_iff_posted]
  constructor
  · rintro ⟨_,P,hp,ho⟩
    refine ⟨ha,P,hp,fun i => ⟨(ho i).1,fun x hx hbudget => ?_⟩⟩
    rw [← he hx,← he ha]
    exact (ho i).2 x hx.1 hbudget
  rintro ⟨_,P,hp,ho⟩
  refine ⟨ha.1,P,hp,fun i => ⟨(ho i).1,fun x hx hbudget => ?_⟩⟩
  have hx' : 0 ≤ x := hx
  have ht1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨t,ht,h1,h0⟩ := ((steps ha hs hx').and
    (ht1.and (eventually_mem_nhdsWithin (s := Ioi (0:ℝ))))).exists
  have ht0 : 0 < t := h0
  have hu : 0 ≤ 1-t := sub_nonneg.mpr h1.le
  let y := (1-t) • a + t • x
  have hy : y ∈ Box := ⟨add_nonneg (smul_nonneg hu ha.1) (smul_nonneg ht0.le hx'),
    (add_le_add_left (smul_le_of_le_one_left ha.1 (sub_le_self 1 ht0.le)) _).trans ht.2⟩
  have hpay : row P i y ≤ 0 := by
    unfold y
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,row_eval,row_eval]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu (ho i).1)
      (mul_nonpos_of_nonneg_of_nonpos ht0.le hbudget)
  have hlo : F y i ≤ F a i := by
    rw [he hy,he ha]
    exact (ho i).2 y hy (by rwa [← row_eval])
  have hmix := ((hc i).2 (show a ∈ Orthant ι from ha.1) hx hu ht0.le
    (sub_add_cancel 1 t)).trans hlo
  simp only [smul_eq_mul] at hmix
  exact le_of_not_gt fun hn => by nlinarith [mul_pos ht0 (sub_pos.mpr hn)]

theorem orthant_iff_radial [Nonempty ι] {F : Vec ι → Vec ι}
    (ha : a ∈ Box) (hs : Slack a) (hne : a ≠ 0) (h : E.HasJet a L)
    (hc : ∀ i, ConcaveOn ℝ (Orthant ι) (fun x => F x i))
    (he : Set.EqOn F E.u Box) :
    Lindahl (Orthant ι) F a ↔ Radial L a :=
  (localize ha hs hc he).trans (tax_iff_radial ha hs hne h)

theorem orthant_iff_certified [Nonempty ι] {F : Vec ι → Vec ι}
    (ha : a ∈ Box) (hs : Slack a) (hne : a ≠ 0) (h : E.HasJet a L)
    (hd : E.Smooth) (hc : ∀ i, ConcaveOn ℝ (Orthant ι) (fun x => F x i))
    (he : Set.EqOn F E.u Box) :
    Lindahl (Orthant ι) F a ↔ E.Certified a L :=
  (localize ha hs hc he).trans (tax_iff_certified ha hs hne h hd)
end PublicGoods.Market
