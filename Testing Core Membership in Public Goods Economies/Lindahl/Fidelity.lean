import PublicGoods.MarketBoundary
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open PublicGoods PublicGoods.Market
namespace Direct
variable {ι : Type} [Fintype ι] {E : Economy ι} {a : Vec ι}

/-- Include diagonal terms on both sides and test every strictly preferred
profile against its own income, not income fixed at the proposed outcome. -/
def taxTest (u : Vec ι → Vec ι) (a : Vec ι) :=
  ∃ P : ι → ι → ℝ, ∀ i,
    (∑ j, P i j * a j) ≤ (∑ j, P j i) * a i ∧
    ∀ x : Vec ι, (∀ j, 0 ≤ x j ∧ x j ≤ 1) → u a i < u x i →
      (∑ j, P j i) * x i < ∑ j, P i j * x j

theorem budget (P : ι → ι → ℝ) (i : ι) (x : Vec ι) :
    affordable P i x ↔ (∑ j, P i j * x j) ≤ (∑ j, P j i) * x i := by
  classical
  have h1 := Finset.sum_erase_add (s := Finset.univ) (fun j => P i j * x j) (Finset.mem_univ i)
  have h2 := Finset.sum_erase_add (s := Finset.univ) (fun j => P j i) (Finset.mem_univ i)
  unfold affordable
  rw [← h1,← h2]
  constructor <;> intro h <;> linarith

theorem direct (ha : a ∈ Box) (u : Vec ι → Vec ι) :
    taxTest u a ↔ Lindahl Box u a := by
  constructor
  · rintro ⟨P,hp⟩
    refine ⟨ha,P,fun i => ⟨(budget P i a).mpr (hp i).1,fun x hx hb => ?_⟩⟩
    exact le_of_not_gt fun hg =>
      ((hp i).2 x (fun j => ⟨hx.1 j,hx.2 j⟩) hg).not_ge ((budget P i x).mp hb)
  rintro ⟨_,P,hp⟩
  refine ⟨P,fun i => ⟨(budget P i a).mp (hp i).1,fun x hx hg => ?_⟩⟩
  exact lt_of_not_ge fun hb => hg.not_ge ((hp i).2 x
    ⟨fun j => (hx j).1,fun j => (hx j).2⟩ ((budget P i x).mpr hb))

theorem theorem15_repaired [Nonempty ι] (ha : ∀ i, 0 ≤ a i ∧ a i < 1)
    (hne : ∃ i, 0 < a i) (L : ι → (Vec ι →L[ℝ] ℝ))
    (hd : ∀ i, HasFDerivAt (fun x => E.u x i) (L i) a) :
    taxTest E.u a ↔ ∀ i, Tendsto
      (fun t : ℝ => (E.u (a+t • a) i - E.u a i)/t) (𝓝[>] 0) (𝓝 0) := by
  have hb : a ∈ Box := ⟨fun i => (ha i).1,fun i => (ha i).2.le⟩
  obtain ⟨i,hi⟩ := hne
  have hz : a ≠ 0 := fun he => hi.ne (congrFun he i).symm
  have h : E.HasJet a L := hd
  have ht (j : ι) : Tendsto (fun t : ℝ => (E.u (a+t • a) j-E.u a j)/t)
      (𝓝[>] 0) (𝓝 (L j a)) := by
    simpa only [smul_eq_mul,div_eq_inv_mul] using ((hd j).hasLineDerivAt a).tendsto_slope_zero_right
  rw [direct hb,tax_iff_radial hb (fun j => (ha j).2) hz h]
  exact ⟨fun hr j => hr j ▸ ht j,fun hv j => tendsto_nhds_unique (ht j) (hv j)⟩

open PublicGoods.Market.Example in
theorem endpoints :
    (taxTest U 1 ∧ ¬ Radial (J 1) 1) ∧
    (Radial (J 0) 0 ∧ ¬ taxTest U 0) ∧
    (∀ i, U 1 i < U ((3/2:ℝ) • (1 : V)) i) := by
  rw [direct (show (1:V) ∈ Box from ⟨zero_le_one,le_rfl⟩),direct Economy.zero_box]
  exact ⟨⟨capped_market,cap_violates_radial⟩,origin_not_market,fun i => by norm_num [U]⟩
end Direct
