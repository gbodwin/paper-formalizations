import PublicGoods.Corner
set_option autoImplicit false
noncomputable section
open Set
namespace PublicGoods.Economy
variable {ι : Type} [Fintype ι] [Nonempty ι] {E : Economy ι} {a : Vec ι} {L : Jet ι}

theorem core_path_iff (ha : a ∈ Box) :
    E.Core a ↔ E.WeakPareto a ∧ JoinedIn (E.D a) a 0 :=
  ⟨fun h => ⟨h.weak,(lemma26 h).joinedIn _ ⟨ha,le_rfl⟩ _ h.ir.zero⟩,
    fun h => core_of_path ha h.1 h.2⟩

theorem radial_positive (ha : a ∈ Box) (hp : ∀ i, 0 < a i) (h : E.HasJet a L)
    (hr : Radial L a) : E.Core a := by
  refine core_of_path ha ((h.weak_iff ha).mpr ?_) (h.radial_path ha (fun i => (hr i).ge))
  rintro ⟨y,hy,hg⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => y j / a j) Finset.univ_nonempty
  let r := y i / a i
  have hl : y ≤ r • a := fun j => (div_le_iff₀ (hp j)).mp (hi j (Finset.mem_univ _))
  have hgi := hg i
  rw [map_sub,hr i,sub_zero] at hgi
  have ha' : 0 ≤ r := div_nonneg (hy.1 i) (hp i).le
  rcases ha'.eq_or_lt with he|ht
  · rw [← he,zero_smul] at hl
    rw [le_antisymm hl hy.1,map_zero] at hgi
    exact lt_irrefl _ hgi
  have hle : r⁻¹ • y ≤ a := fun j => (inv_mul_le_iff₀ ht).mpr (hl j)
  have hbox : r⁻¹ • y ∈ Box := ⟨smul_nonneg (inv_nonneg.mpr ht.le) hy.1,hle.trans ha.2⟩
  have heq : (r⁻¹ • y) i = a i := by
    change r⁻¹ * y i = a i
    have he : r * a i = y i := div_mul_cancel₀ _ (hp i).ne'
    rw [← he,inv_mul_cancel_left₀ ht.ne']
  have hc := h.otherWeak ha hbox ha hle i heq
  rw [sub_self,map_zero,map_sub,map_smul,hr i,sub_zero] at hc
  exact (mul_pos (inv_pos.mpr ht) hgi).not_ge hc

theorem radial_positive_certified (ha : a ∈ Box) (hp : ∀ i, 0 < a i) (h : E.HasJet a L)
    (hr : Radial L a) : E.Certified a L :=
  ⟨radial_positive ha hp h hr,fun _ _ _ hf => radial_positive ha hp hf hr⟩
end PublicGoods.Economy

namespace PublicGoods.Counterexamples
open Economy

def edge (r s : ℝ) : Vec Bool := fun i => if i then s else r
def swapJet : Jet Bool := fun i => ContinuousLinearMap.proj (!i)

theorem edge_box {r s : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    edge r s ∈ Box := by
  constructor <;> intro i <;> cases i <;> first | exact hr.1 | exact hs.1 | exact hr.2 | exact hs.2

theorem edge_result {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) :
    edge r 1 ∈ Box ∧ swap.Core (edge r 1) ∧ ¬ swap.Pareto (edge r 1) ∧
    swap.BudgetSupported (edge r 1) ∧ swap.Certified (edge r 1) swapJet ∧
    ¬ Radial swapJet (edge r 1) := by
  have ha := edge_box ⟨hr,hu.le⟩ ⟨zero_le_one,le_rfl⟩
  have hb : swap.BudgetSupported (edge r 1) := by
    let f : Vec Bool →L[ℝ] ℝ := ContinuousLinearMap.proj false - r • ContinuousLinearMap.proj true
    refine ⟨fun i => if i then f else -f,fun x => by simp,
      fun i => by cases i <;> simp [f,edge],?_⟩
    intro i x hx hc
    cases i
    · exact hx.2 true
    simp [f] at hc
    exact hc.trans (mul_le_of_le_one_right hr (hx.2 true))
  have hj : swap.HasJet (edge r 1) swapJet := fun i => (swapJet i).hasFDerivAt
  have hc := budget_certificate ha hj (fun i => (swapJet i).differentiable) hb
  refine ⟨ha,hc.1,?_,hb,hc,fun hh => one_ne_zero (hh false : (1:ℝ) = 0)⟩
  intro he
  apply he 1 ⟨zero_le_one,le_rfl⟩
  exact ⟨fun i => ha.2 (!i),fun hn => hu.not_ge (hn true)⟩

theorem below_edge {r s : ℝ} (hr : r < 1) (hs : s < 1) : ¬ swap.Core (edge r s) := by
  intro h
  apply h.weak 1 ⟨zero_le_one,le_rfl⟩
  intro i
  cases i
  · exact hs
  exact hr

theorem zero_endpoint :
    let J : Jet Unit := fun i => ContinuousLinearMap.proj i
    identity.HasJet 0 J ∧ Radial J 0 ∧ ¬ identity.BudgetSupported 0 ∧ ¬ identity.Certified 0 J := by
  intro J
  refine ⟨fun i => (J i).hasFDerivAt,fun _ => rfl,?_,fun h => identity_zero_not_core h.1⟩
  exact fun h => budget_weak h 1 ⟨zero_le_one,le_rfl⟩ (fun _ => zero_lt_one)

end PublicGoods.Counterexamples

