import VFTEmulators.FanProcess
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

def early (q : Coin (N m p)) := ∀ a ∈ legs q, block J a < 6
def untouched (i : N m p) := ∀ q ∈ R, i ∉ link q
def free (i : N m p) := ∀ q ∈ R, early J q → i ∉ link q
theorem isolated {i j : N m p} (F : Finset (N m p)) (sz : F.card ≤ 3) (ni : i ∉ F)
    (nj : j ∉ F) (pos : 0 < tag J i j) (lt : tag J i j < 8)
    (adj : ∀ l, s(i,l) ∈ prior J R s(i,j) → l ∈ F)
    (none : ∀ q ∈ R, legs q ⊆ prior J R s(i,j) → i ∉ link q) :
    Force J R i j F := by
  have ne := simple J i j ((mem J i j).mpr pos)
  apply isolate sz ni nj ne (by simp [costW,lt.ne])
  intro l e
  rcases mem_union.mp e.2 with a|a
  · exact adj l a
  obtain ⟨q,hq,eq⟩ := mem_image.mp a
  obtain ⟨h,g⟩ := mem_filter.mp hq
  exact (none q h g (by rw [eq];simp)).elim

theorem first (i j : N m p) (pos : 0 < tag J i j) (lt : tag J i j < 8)
    (first : ∀ l, 0 < tag J i l → tag J i l ≤ tag J i j → l = j) :
    s(i,j) ∈ span J R := by
  have no (l) (a : s(i,l) ∈ prior J R s(i,j)) : False := by
    have b := old J R a
    have eq := first l b.1 b.2
    subst l
    exact (lt_irrefl _ ((prior_mem J R).mp a).2)
  refine (accept J R i j).mpr ⟨pos,_,isolated J R ∅ (by simp) (by simp) (by simp)
    pos lt (fun l a => (no l a).elim) ?_⟩
  rintro ⟨s,t',a,_|b⟩ _ h g <;> simp [link] at g <;> rcases g with rfl|rfl
  · exact no a (h (by simp [legs]))
  · exact no a (h (by simp [legs,Sym2.eq_swap (a := a) (b := i)]))
  · exact no a (h (by simp [legs]))
  exact no b (h (by simp [legs,Sym2.eq_swap (a := b) (b := i)]))

def Seeded :=
  (∀ l ∈ ({w,r,t,z} : Finset (N m p)), s(l,u) ∈ span J R) ∧
  ∀ i : Fin m, s(x i,w) ∈ span J R ∧ s(a i,w) ∈ span J R ∧ s(y i,z) ∈ span J R

set_option maxHeartbeats 800000 in
theorem seed : Seeded J R := by
  constructor
  · intro l h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;>
      apply first J R _ _ (by simp [tag]) (by simp [tag]) <;>
      intro j <;> cases j <;> simp [tag]
  intro i
  refine ⟨?_,?_,?_⟩ <;> apply first J R _ _ (by simp [tag]) (by simp [tag]) <;>
    intro j <;> cases j <;> simp [tag] <;> split <;> simp

end
end VFTEmulators.Gadget
