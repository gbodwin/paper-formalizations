import PublicGoods.Machine
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace PublicGoods.Economy
variable {ι : Type} [Fintype ι] {S : Finset ι} {a x v : Vec ι} {E : Economy ι} {p : Price ι}

theorem lp_zero (hx : 0 ≤ x) (p : Price ι) : 0 ∈ LP x p 0 := by
  refine ⟨⟨le_rfl,hx⟩,fun _ _ => rfl,fun i => ?_⟩
  have hf : flow i (0 : Vec ι) = 0 := by ext; simp [flow]
  simp [hf]

theorem hits_even_zero (hp : p ∈ E.Prices x) (hv : v ∈ LP x p 0)
    (hm : IsMaxOn mass (LP x p 0) v) : ∃ i, v i = x i := by
  by_cases h : ∀ i, 0 < x i
  · exact lp_optimal_hits hp h hv hm
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact ⟨i,le_antisymm (hv.1.2 i) (hi.trans (hv.1.1 i))⟩

/-- All binding indices can be removed together. -/
def remaining (S : Finset ι) (r : Vec S) : Finset ι :=
  Finset.univ.filter fun i => 0 < pad S r i

theorem remaining_sub (S : Finset ι) (r : Vec S) : remaining S r ⊆ S := by
  intro i hi
  by_contra h
  exact (Finset.mem_filter.mp hi).2.ne (pad_sup S r i h).symm

theorem remaining_lt {x v : Vec S} {p : Price S} {F : Economy S}
    (hp : p ∈ F.Prices x) (hv : v ∈ LP x p 0) (hm : IsMaxOn mass (LP x p 0) v) :
    (remaining S (x-v)).card < S.card := by
  obtain ⟨i,hi⟩ := hits_even_zero hp hv hm
  apply Finset.card_lt_card
  refine ⟨remaining_sub _ _,fun h => ?_⟩
  have hh := (Finset.mem_filter.mp (h i.prop)).2
  rw [pad_val,Pi.sub_apply,hi,sub_self] at hh
  exact lt_irrefl _ hh

theorem remaining_pos {r : Vec S} (hr : 0 ≤ r) :
    (remaining S r).Nonempty ↔ 0 < mass r := by
  constructor
  · rintro ⟨i,hi⟩
    let j : S := ⟨i,remaining_sub S r hi⟩
    have hj := (Finset.mem_filter.mp hi).2
    have ht : 0 < r j := by simpa using (show 0 < pad S r j.val from hj)
    rw [← mass_zero (ι := S)]
    exact mass_strict (lt_of_le_not_ge hr fun hn => ht.not_ge (hn j))
  intro h
  by_contra hn
  have he : r = 0 := by
    ext i
    exact le_antisymm (le_of_not_gt fun hi =>
      hn ⟨i.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using hi⟩⟩) (hr i)
  simp [he] at h

theorem survive_residual (ha : a ∈ Box) (hs : E.Survive a S) [Nonempty S]
    {x v : Vec S} {p : Price S}
    (hg : (E.project S).Opt (restrict S a) (restrict S (E.u a)) x)
    (hn : (E.project S).gain (restrict S (E.u a)) x ≤ 0)
    (hp : p ∈ (E.project S).Prices x) (hv : v ∈ LP x p 0) :
    E.Survive a (remaining S (x-v)) := by
  have hc := restrict_box S ha
  have hd := (lemma18 hc (E.project_bound S ha) hg hn).1
  have hx : x ∈ Box := ⟨hg.1.1,hg.1.2.trans hc.2⟩
  intro C b hb
  obtain ⟨hg',hs'⟩ := hs C b hb
  have hi := project_possible S hg' hs'
  refine ⟨hg',fun j hj => ?_⟩
  by_cases he : j ∈ S
  · let k : S := ⟨j,he⟩
    have hz : v k = x k := by
      apply le_antisymm (hv.1.2 k)
      exact le_of_not_gt fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        show 0 < pad S (x-v) k.val by rw [pad_val]; exact sub_pos.mpr h⟩)
    exact lemma21 hp hx hv hz ⟨hi.1.1,lemma19 hc hg hn hi.1 hi.2⟩
      (fun i h => (hd i).trans_lt (hi.2 i h))
  exact hs' j he

end PublicGoods.Economy

