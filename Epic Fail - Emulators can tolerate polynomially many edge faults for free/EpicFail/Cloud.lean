import EpicFail.Short

noncomputable section
open scoped ENNReal
namespace EpicFail.Cloud
open Short
variable {V A : Type*} [DecidableEq V] [Fintype V] [DecidableEq A]
  {E H : Edges V} {c : V → A} {u v x y : V} {d f : ℕ}

def fiber (c : V → A) (u : V) := Finset.univ.filter fun x => c x = c u

/-- Any two vertices from different clouds share neighbors in at most one cloud. -/
def Thin (E : Edges V) (c : V → A) :=
  ∀ u x v y, c u ≠ c x → s(u,v) ∈ E → s(x,v) ∈ E → s(u,y) ∈ E → s(x,y) ∈ E → c v = c y

def charge (E H : Edges V) (c : V → A) (u v : V) :=
  Finset.univ.filter fun x => s(u,v) ∈ E ∧ s(u,x) ∈ H ∧ s(x,v) ∈ E ∧ c u ≠ c x

@[simp] theorem mem_charge : x ∈ charge E H c u v ↔
    s(u,v) ∈ E ∧ s(u,x) ∈ H ∧ s(x,v) ∈ E ∧ c u ≠ c x := by simp [charge]

def side (E H : Edges V) (c : V → A) (u v : V) :=
  ((fiber c u).erase u ∪ charge E H c u v).image fun x => s(x,v)

def faults (E H : Edges V) (c : V → A) (u v : V) :=
  E ∩ (side E H c u v ∪ side E H c v u).erase s(u,v)

theorem survives (he : s(u,v) ∈ E) : s(u,v) ∈ E \ faults E H c u v := by
  simp [faults,he]

theorem swap (E H : Edges V) (c : V → A) (u v : V) :
    faults E H c v u = faults E H c u v := by
  unfold faults
  rw [Finset.union_comm,Sym2.eq_swap (a := v)]

theorem survivor (he : s(u,v) ∈ E) (hx : x ≠ u) (h : s(x,v) ∈ E \ faults E H c u v) :
    c u ≠ c x ∧ s(u,x) ∉ H := by
  obtain ⟨hex,hn⟩ := Finset.mem_sdiff.mp h
  have hnot : x ∉ (fiber c u).erase u ∪ charge E H c u v := by
    intro hmem
    exact hn (Finset.mem_inter.mpr ⟨hex,Finset.mem_erase.mpr
      ⟨fun eq => hx (Sym2.congr_left.mp eq),
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,hmem,rfl⟩)⟩⟩)
  have ne : c u ≠ c x := fun eq => hnot (Finset.mem_union_left _
    (Finset.mem_erase.mpr ⟨hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm⟩⟩))
  exact ⟨ne,fun hh => hnot (Finset.mem_union_right _ (mem_charge.mpr ⟨he,hh,hex,ne⟩))⟩

theorem survivor' (he : s(u,v) ∈ E) (hx : x ≠ v) (h : s(u,x) ∈ E \ faults E H c u v) :
    c v ≠ c x ∧ s(x,v) ∉ H := by
  rw [Sym2.eq_swap (a := x)]
  exact survivor (by rw [Sym2.eq_swap]; exact he) hx
    (by rw [swap,Sym2.eq_swap (a := x)]; exact h)

/-- Claim 8.3, with symmetric restrictions on the charged shortcuts. -/
theorem obstruction (hs : ∀ x, s(x,x) ∉ H) (ht : Thin E c) (hne : u ≠ v)
    (he : s(u,v) ∈ E) (hn : s(u,v) ∉ H) :
    4 ≤ dist H (update (E \ faults E H c u v) unit) u v := by
  refine four hs hne hn (fun _ hx h => (survivor' he hx h).2)
    (fun _ hx h => (survivor he hx h).2) ?_
  intro a b ha hb hua hab hbv
  have n1 := (survivor' he ha hua).1
  have n2 := (survivor he hb hbv).1
  exact n1 (ht u b v a n2 he (Finset.mem_sdiff.mp hbv).1 (Finset.mem_sdiff.mp hua).1
    (by rw [Sym2.eq_swap]; exact (Finset.mem_sdiff.mp hab).1))

/-- Claim 8.4. -/
theorem dichotomy (hs : ∀ x, s(x,x) ∉ H) (ht : Thin E c) (hne : u ≠ v)
    (he : s(u,v) ∈ E) (hsize : ∀ x, (fiber c x).card ≤ d) (hf : 4*d ≤ f)
    (hh : EFT E H unit f 3) :
    s(u,v) ∈ H ∨ d < (charge E H c u v).card ∨ d < (charge E H c v u).card := by
  by_contra! h
  obtain ⟨h0,h1,h2⟩ := h
  have cap : ∀ a b, (charge E H c a b).card ≤ d → (side E H c a b).card ≤ d+d :=
    fun a b ha => Finset.card_image_le.trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_le_card (Finset.erase_subset _ _)).trans (hsize a)) ha))
  have small : (faults E H c u v).card ≤ f := by
    refine (Finset.card_le_card Finset.inter_subset_right).trans
      ((Finset.card_le_card (Finset.erase_subset _ _)).trans
        ((Finset.card_union_le _ _).trans ((Nat.add_le_add (cap _ _ h1) (cap _ _ h2)).trans ?_)))
    omega
  have le := (hh _ Finset.inter_subset_left small u v).2
  have high := obstruction hs ht hne he h0
  have bad : (4:ℝ≥0∞) ≤ ↑(3:ℕ)*1 := (high.trans le).trans
    (mul_le_mul_of_nonneg_left (direct (w := unit) (survives he)) bot_le)
  norm_num at bad

/-- Refined form that covers even the single-copy case. -/
theorem dichotomy_refined (hs : ∀ x, s(x,x) ∉ H) (ht : Thin E c) (hne : u ≠ v)
    (he : s(u,v) ∈ E) (hsize : ∀ x, (fiber c x).card ≤ d) (hf : 4*(d-1) ≤ f)
    (hh : EFT E H unit f 3) :
    s(u,v) ∈ H ∨ d ≤ (charge E H c u v).card ∨ d ≤ (charge E H c v u).card := by
  by_contra! h
  obtain ⟨h0,h1,h2⟩ := h
  have cap : ∀ a b, (charge E H c a b).card < d → (side E H c a b).card ≤ (d-1)+(d-1) :=
    fun a b ha => Finset.card_image_le.trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (by
        rw [Finset.card_erase_of_mem (by simp [fiber])]
        exact Nat.sub_le_sub_right (hsize a) 1) (by omega)))
  have small : (faults E H c u v).card ≤ f := by
    refine (Finset.card_le_card Finset.inter_subset_right).trans
      ((Finset.card_le_card (Finset.erase_subset _ _)).trans
        ((Finset.card_union_le _ _).trans ((Nat.add_le_add (cap _ _ h1) (cap _ _ h2)).trans ?_)))
    omega
  have le := (hh _ Finset.inter_subset_left small u v).2
  have high := obstruction hs ht hne he h0
  have bad : (4:ℝ≥0∞) ≤ ↑(3:ℕ)*1 := (high.trans le).trans
    (mul_le_mul_of_nonneg_left (direct (w := unit) (survives he)) bot_le)
  norm_num at bad

end EpicFail.Cloud
