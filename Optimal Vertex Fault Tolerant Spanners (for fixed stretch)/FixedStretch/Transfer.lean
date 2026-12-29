import FixedStretch.Diagonal

namespace FixedStretch.Transfer
open Finset
attribute [local instance] Classical.propDecidable
variable {Y X I : Type} [DecidableEq Y] [DecidableEq X] [Fintype I]

/-- The role is one of the four edge positions. Buckets enforce upper
bounds on the number of surviving cycles of different incidence types. -/
structure Stage (Y X I : Type) where
  pool : Finset Y
  role : Y → X
  cell : I → Finset Y
  cap : I → ℕ

variable (s : Stage Y X I)

noncomputable def avail (U : Finset Y) : Finset Y :=
  (s.pool \ U).filter fun y => ∀ i, y ∈ s.cell i → 2*(U ∩ s.cell i).card < s.cap i

noncomputable def star (U : Finset Y) (x : X) : Finset Y :=
  (avail s U).filter fun y => s.role y = x

def ok (U : Finset Y) := ∀ i, (U ∩ s.cell i).card ≤ s.cap i

omit [DecidableEq X] in
theorem antitone {U V : Finset Y} (hu : U ⊆ V) : avail s V ⊆ avail s U := by
  intro y hy
  obtain ⟨h,k⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun e => (mem_sdiff.mp h).2 (hu e)⟩,?_⟩
  exact fun i hi => lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card
    (inter_subset_inter hu (Subset.refl _)))) (k i hi)

theorem star_sub {U V : Finset Y} (hu : U ⊆ V) (x : X) :
    star s V x ⊆ star s U x := fun _ hy =>
  mem_filter.mpr ⟨antitone s hu (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩

theorem step_ok (h : ∀ x i, 2*((s.pool.filter fun y => s.role y = x) ∩ s.cell i).card
    ≤ s.cap i) {U : Finset Y} (hu : ok s U) (x : X) :
    ok s (U ∪ star s U x) := by
  intro i
  rw [union_inter_distrib_right]
  by_cases he : (star s U x ∩ s.cell i).Nonempty
  · obtain ⟨y,hy⟩ := he
    obtain ⟨ha,hb⟩ := mem_inter.mp hy
    have ha' := (mem_filter.mp (mem_filter.mp ha).1).2 i hb
    have hsub : star s U x ⊆ s.pool.filter (fun z => s.role z = x) := by
      intro z hz
      obtain ⟨hz',hr⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hz').1).1,hr⟩
    have hz := card_le_card (inter_subset_inter hsub (Subset.refl (s.cell i)))
    have := h x i
    apply (card_union_le _ _).trans
    omega
  rw [not_nonempty_iff_eq_empty.mp he,union_empty]
  exact hu i

/-- Reconstruct using just the chosen set of positive positions. The order
is public. No sequence of labels has to be sent. -/
noncomputable def run : List X → Finset Y → Finset X → Finset Y
  | [], U, _ => U
  | x::l, U, F => run l (if x ∈ F then U ∪ star s U x else U) F

theorem run_eq (l : List X) (U : Finset Y) {F G : Finset X}
    (h : ∀ x ∈ l, x ∈ F ↔ x ∈ G) :
    run s l U F = run s l U G := by
  induction l generalizing U with
  | nil => rfl
  | cons a l ih =>
    rw [run,run,if_congr (h a (by simp)) rfl rfl]
    exact ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem scan (h : ∀ x i, 2*((s.pool.filter fun y => s.role y = x) ∩ s.cell i).card
    ≤ s.cap i) (H : Finset X) (t : ℕ) (ht : 0 < t)
    (l : List X) (hl : l.Nodup) (U : Finset Y) (hu : ok s U) (hs : U ⊆ s.pool) :
    ∃ F : Finset X, F ⊆ H ∧ (∀ x ∈ F, x ∈ l) ∧
      let V := run s l U F
      U ⊆ V ∧ V ⊆ s.pool ∧ ok s V ∧ U.card + t*F.card ≤ V.card ∧
      (∀ y ∈ V, y ∈ U ∨ s.role y ∈ F) ∧
      ∀ x ∈ l, x ∈ H → (star s V x).card < t := by
  induction l generalizing U with
  | nil => exact ⟨∅,empty_subset _,by simp,Subset.refl _,hs,hu,by simp [run],
        by simp [run],by simp⟩
  | cons x l ih =>
    obtain ⟨hx,hnd⟩ := List.nodup_cons.mp hl
    by_cases hz : x ∈ H ∧ t ≤ (star s U x).card
    · have sub : U ∪ star s U x ⊆ s.pool := union_subset hs fun y hy =>
        (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hy).1).1).1
      obtain ⟨F,hF,hlF,h₁,h₂,h₃,h₄,h₅,h₆⟩ := ih hnd _ (step_ok s h hu x) sub
      have hf : x ∉ F := fun he => hx (hlF _ he)
      refine ⟨insert x F,insert_subset hz.1 hF,?_,?_⟩
      · intro a ha
        rcases mem_insert.mp ha with rfl|hb
        · simp
        exact List.mem_cons_of_mem _ (hlF a hb)
      rw [run,ite_eq_left (mem_insert_self _ _),run_eq s l _ (G := F) (by
        intro a ha
        have hn : a ≠ x := by rintro rfl; contradiction
        simp [hn])]
      refine ⟨Subset.trans subset_union_left h₁,h₂,h₃,?_,?_,?_⟩
      · have hd : Disjoint U (star s U x) := disjoint_left.mpr fun _ hu' hy =>
          (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hy).1).1).2 hu'
        rw [card_insert_of_notMem hf,Nat.mul_succ]
        rw [card_union_of_disjoint hd] at h₄
        omega
      · intro y hy
        rcases h₅ y hy with hmem|he
        · rcases mem_union.mp hmem with hb|hb
          · exact Or.inl hb
          exact Or.inr (mem_insert.mpr (Or.inl (mem_filter.mp hb).2))
        exact Or.inr (mem_insert_of_mem he)
      · intro a ha he
        rcases List.mem_cons.mp ha with rfl|hb
        · have hzero : star s (run s l (U ∪ star s U a) F) a = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro y hy
            have hm := star_sub s (Subset.trans subset_union_left h₁) a hy
            exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hy).1).1).2
              (h₁ (mem_union_right _ hm))
          rw [hzero,card_empty]
          exact ht
        exact h₆ _ hb he
    obtain ⟨F,hF,hlF,h₁,h₂,h₃,h₄,h₅,h₆⟩ := ih hnd _ hu hs
    have hf : x ∉ F := fun he => hx (hlF _ he)
    refine ⟨F,hF,fun a ha => List.mem_cons_of_mem _ (hlF a ha),?_⟩
    rw [run,ite_eq_right hf]
    refine ⟨h₁,h₂,h₃,h₄,h₅,?_⟩
    intro a ha he
    rcases List.mem_cons.mp ha with rfl|hb
    · exact lt_of_le_of_lt (card_le_card (star_sub s h₁ a))
        (lt_of_not_ge fun h' => hz ⟨he,h'⟩)
    exact h₆ _ hb he

end FixedStretch.Transfer
