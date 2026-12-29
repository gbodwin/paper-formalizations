import VFTEmulators.FanLegal
namespace VFTEmulators.Online
open Finset Node Job
noncomputable section
variable {m d : ℕ} {c : Tape m d} {i : Fin m}

theorem counted (c : Tape m d) (i : Fin m) :
    (leaf i,t) ∈ (plan m).psi (record c) bridge := by
  classical
  have left : s(a,leaf i) ∈ priorEdges c bridge :=
    prior_iff.mpr ⟨root i,trivial,by simp [time]; omega,.inr rfl⟩
  have right : s(b,t) ∈ priorEdges c bridge :=
    prior_iff.mpr ⟨stem,trivial,by simp [time],.inl rfl⟩
  apply mem_filter.mpr
  exact ⟨mem_univ _,by simp,by simp [record,faults],by simp [record,faults],
    by simp [plan,ends],by simp [plan,ends],
    ⟨by simp [plan,ends],left⟩,⟨by simp [plan,ends],right⟩⟩

theorem eligible (miss : ¬ success c i) :
    (leaf i,t) ∈ (plan m).psi (record c) test := by
  classical
  have left : s(u,leaf i) ∈ priorEdges c test :=
    prior_iff.mpr ⟨spoke i,miss,by simp [time]; omega,.inr rfl⟩
  have right : s(v,t) ∈ priorEdges c test :=
    prior_iff.mpr ⟨lastLeg,trivial,by simp [time]; omega,.inl rfl⟩
  apply mem_filter.mpr
  exact ⟨mem_univ _,by simp,by simp [record,faults],by simp [record,faults],
    by simp [plan,ends],by simp [plan,ends],
    ⟨by simp [plan,ends],left⟩,⟨by simp [plan,ends],right⟩⟩

def hits (c : Tape m d) := univ.filter fun i => (c (bridge,leaf i,t)).val = 0
def misses (c : Tape m d) := univ \ hits c

theorem selected (c : Tape m d) :
    (misses c).card ≤ (plan m).mass (record c) test := by
  let f : Fin m → Node m × Node m := fun i : Fin m => (leaf i,t)
  have sub : (misses c).image f ⊆ (plan m).psi (record c) test := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact eligible (by simpa [misses,hits,success] using hi)
  have inj : Function.Injective f := by intro x y eq; simpa [f] using eq
  rw [← card_image_of_injective _ inj,card_eq_sum_ones]
  apply le_trans _ (sum_le_sum_of_subset (f := (plan m).counter (record c) test) sub)
  apply sum_le_sum
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact card_pos.mpr ⟨bridge,mem_filter.mpr ⟨((plan m).past_iff (record c)).mpr
    ⟨trivial,by simp [plan,time]; omega⟩,counted c i⟩⟩

theorem mass_lower (c : Tape m d) :
    m ≤ (plan m).mass (record c) test + (hits c).card := by
  have eq : (misses c).card + (hits c).card = m := by
    simpa [misses] using card_sdiff_add_card_eq_card (subset_univ (hits c))
  exact eq.ge.trans (Nat.add_le_add_right (selected c) _)

end
end VFTEmulators.Online
