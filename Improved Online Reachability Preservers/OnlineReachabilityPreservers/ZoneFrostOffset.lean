import OnlineReachabilityPreservers.ZoneFrostGrid

/-! One score at a time, retain a common offset and remove conflicts between occupied cells and shifted cells. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankMesh
open WindowPair Finset
variable {p q T L G : ℕ} {s u : Finset (Fin p)} {a : Fin q → Fin p → ℕ} {b : Fin p → ℕ}
structure Metric (s u : Finset (Fin p)) (a b : Fin p → ℕ) (f F : ℕ → ℕ) : Prop where
  mono : Monotone F
  refines : ∀ x y, f x = f y → F x = F y
  size : ∀ i ∈ u, F (b i) ≤ F (a i) + 3
  exact_on : ∀ i ∈ u, F (b i) = F (a i) → f (b i) = f (a i)

def Clear (s v : Finset (Fin p)) (a b : Fin p → ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i ∈ v, ∀ z ∈ v, ∀ R ∈ v, f (b i) = f (b z) →
    a z ≤ rank s R → rank s R ≤ a i → f (rank s R) = f (b i)

variable {f F : ℕ → ℕ} {v : Finset (Fin p)} {d : Fin p → ℕ}

theorem Clear.restrict (h : Clear s u d b f) (sub : v ⊆ u) : Clear s v d b f :=
  fun i hi z hz R hr => h i (sub hi) z (sub hz) R (sub hr)

theorem one (order : Ordered s d b) (mono : Monotone f)
    (m : Metric s u d b f F) (sub : v ⊆ u) :
    ∃ w ⊆ v, v.card ≤ 20*w.card ∧ Clear s w d b f := by
  let group (k : ℕ) := v.filter fun i => F (b i) = F (d i)+k
  obtain ⟨k,_,best⟩ := exists_max_image (range 4) (fun k => (group k).card)
    (nonempty_range_iff.mpr (by decide))
  have cover : v ⊆ (range 4).biUnion group := by
    intro i hi
    have := m.size _ (sub hi)
    have := m.mono (order i).1
    exact mem_biUnion.mpr ⟨F (b i) - F (d i),mem_range.mpr (by omega),mem_filter.mpr ⟨hi,by omega⟩⟩
  have large : v.card ≤ 4*(group k).card :=
    (card_le_card cover).trans (card_biUnion_le.trans
      ((sum_le_sum best).trans_eq (by rw [sum_const,card_range,smul_eq_mul])))
  have part : group k ⊆ v := filter_subset ..
  have off (i) (hi : i ∈ group k) := (mem_filter.mp hi).2
  by_cases zero : k = 0
  · refine ⟨group k,part,by omega,?_⟩
    have exactAt (i) (hi : i ∈ group k) :=
      m.exact_on i (sub (part hi)) (by simpa [zero] using off i hi)
    intro i hi z hz R _ eq left right
    exact le_antisymm ((mono right).trans_eq (exactAt i hi).symm)
      ((eq.trans (exactAt z hz)).trans_le (mono left))
  let cell (x : ℕ) (le : x ≤ s.card) : Fin (F s.card+1) := ⟨F x,Nat.lt_succ_of_le (m.mono le)⟩
  let actual (i) := cell (rank s i) (rank_le ..)
  let low (i) := cell (d i) (((order i).1.trans (order i).2).trans (rank_le ..))
  obtain ⟨w,wv,cost,cut⟩ := exists_fifth_equal_or_cut (group k) actual low
  refine ⟨w,wv.trans part,by omega,?_⟩
  intro i hi z hz R hr eq left right
  have shift := off i (wv hi)
  rcases cut with same|apart
  · have eq : F (rank s i) = F (d i) := congrArg Fin.val (same i hi)
    have := m.mono (order i).2
    omega
  have := m.refines _ _ eq
  have := off z (wv hz)
  have := m.mono left
  have := m.mono right
  exact (apart R hr i hi (Fin.ext (show F (rank s R) = F (d i) by omega))).elim

end OnlineReachabilityPreservers.RankMesh
