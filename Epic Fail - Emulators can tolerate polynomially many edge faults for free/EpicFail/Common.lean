import EpicFail.SmallCycles

noncomputable section
namespace EpicFail.Three
variable {V : Type*} [DecidableEq V] {H : Edges V} {B : Blocks V}
  {r : Sym2 V → ℕ} {m : ℕ} {a b u v : V}

theorem Clean.ne (h : Clean H r B m) (e : s(a,b) ∈ H) : a ≠ b := by
  rintro rfl
  exact h.simple a e

theorem Clean.latest (h : Clean H r B m) {C : Edges V} {e : Sym2 V}
    (hs : C ⊆ H) (he : e ∈ C) (hmax : ∀ a ∈ C, r a ≤ r e) : Last C r e := by
  refine ⟨he,?_⟩
  intro a ha
  obtain ⟨hne,ha⟩ := Finset.mem_erase.mp ha
  exact lt_of_le_of_ne (hmax _ ha) (fun eq => hne (h.inj (hs ha) (hs he) eq))

theorem pair_hit (h : Clean H r B m) (hab : a ≠ b) (huv : u ≠ v)
    (au : s(a,u) ∈ H) (bu : s(b,u) ∈ H) (av : s(a,v) ∈ H) (bv : s(b,v) ∈ H)
    (h1 : r s(b,u) ≤ r s(a,u)) (h2 : r s(a,v) ≤ r s(a,u))
    (h3 : r s(b,v) ≤ r s(a,u)) :
    s(a,v) ∈ row B s(a,u) ∨ s(b,v) ∈ row B s(a,u) := by
  have hc := square_cycle (a := a) (b := u) (c := b) (d := v)
    (by simp; have := h.ne au; have := h.ne bu; have := h.ne av; have := h.ne bv; grind)
  rw [Sym2.eq_swap (a := u) (b := b), Sym2.eq_swap (a := v) (b := a)] at hc
  have hs : ({s(a,u),s(b,u),s(b,v),s(a,v)} : Edges V) ⊆ H := by
    simp [Finset.insert_subset_iff,au,bu,av,bv]
  have hl := h.latest hs (Finset.mem_insert_self _ _)
    (by simp only [Finset.mem_insert,Finset.mem_singleton]; grind)
  obtain ⟨x,hx,hn,hn',hr⟩ := h.short (g := s(b,u)) hs hc hl card4
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  grind

variable [Fintype V]
def common (H : Edges V) (a b : V) :=
  Finset.univ.filter fun z => s(a,z) ∈ H ∧ s(b,z) ∈ H

@[simp] theorem mem_common : u ∈ common H a b ↔ s(a,u) ∈ H ∧ s(b,u) ∈ H := by
  simp [common]

theorem common_max (h : Clean H r B m) (hab : a ≠ b) (hu : u ∈ common H a b)
    (hmax : ∀ v ∈ common H a b, max (r s(a,v)) (r s(b,v)) ≤ r s(a,u)) :
    (common H a b).card ≤ m+1 := by
  obtain ⟨au,bu⟩ := mem_common.mp hu
  let charge := fun v => if s(a,v) ∈ row B s(a,u) then s(a,v) else s(b,v)
  have hit : ∀ v ∈ (common H a b).erase u, charge v ∈ row B s(a,u) := by
    intro v hv
    obtain ⟨hne,hv⟩ := Finset.mem_erase.mp hv
    obtain ⟨av,bv⟩ := mem_common.mp hv
    have hh := pair_hit h hab (Ne.symm hne) au bu av bv
      (max_le_iff.mp (hmax u hu)).2 (max_le_iff.mp (hmax v hv)).1 (max_le_iff.mp (hmax v hv)).2
    unfold charge
    split <;> tauto
  have inj : Set.InjOn charge (↑((common H a b).erase u) : Set V) := by
    intro v hv z hz eq
    obtain ⟨av,bv⟩ := mem_common.mp (Finset.mem_erase.mp hv).2
    have na := h.ne av
    have nb := h.ne bv
    unfold charge at eq
    split at eq <;> split at eq <;> rw [Sym2.eq_iff] at eq <;> grind
  have bound := (Finset.card_le_card_of_injOn charge (fun v hv => hit v hv) inj).trans
    (h.sparse _ au)
  rw [Finset.card_erase_of_mem hu] at bound
  omega

/-- Lemma 5.3. -/
theorem common_bound (h : Clean H r B m) (hab : a ≠ b) :
    (common H a b).card ≤ m+1 := by
  by_cases hn : (common H a b).Nonempty
  · obtain ⟨u,hu,hm⟩ := Finset.exists_max_image _ (fun z => max (r s(a,z)) (r s(b,z))) hn
    rcases le_total (r s(b,u)) (r s(a,u)) with hb|ha
    · exact common_max h hab hu (fun v hv => (hm v hv).trans (max_le le_rfl hb))
    · have eq : common H a b = common H b a := by ext; simp [and_comm]
      rw [eq] at hu ⊢
      apply common_max h (Ne.symm hab) hu
      intro v hv
      rw [max_comm]
      rw [← eq] at hv
      exact (hm v hv).trans (max_le ha le_rfl)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]; simp

end EpicFail.Three
