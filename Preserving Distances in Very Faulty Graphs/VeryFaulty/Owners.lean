import VeryFaulty.Rates
namespace VeryFaulty.Unit
open Finset
variable {V I J R : Type} [DecidableEq V] [DecidableEq R]
  {E : Edges V} {s t : V} {L g β : ℕ}

omit [DecidableEq R] in
theorem support_walk (p : Walk E one s t L) :
    ∃ H ⊆ E, H.card ≤ L ∧ Walk H one s t L := by
  induction p with
  | nil => exact ⟨∅,empty_subset _,le_rfl,.nil⟩
  | @forward x y n _ he ih =>
    obtain ⟨H,h,c,q⟩ := ih
    exact ⟨insert (x,y) H,insert_subset he h,(card_insert_le _ _).trans (Nat.succ_le_succ c),
      (q.mono (subset_insert _ _)).forward (mem_insert_self _ _)⟩
  | @backward x y n _ he ih =>
    obtain ⟨H,h,c,q⟩ := ih
    exact ⟨insert (x,y) H,insert_subset he h,(card_insert_le _ _).trans (Nat.succ_le_succ c),
      (q.mono (subset_insert _ _)).backward (mem_insert_self _ _)⟩

/-- Each chosen witness meets at most d blocks, including its own.
At least a 1/(2d-1) fraction can be selected without interference. -/
theorem thin (A : R → Finset R) (d : ℕ) (self : ∀ r, r ∈ A r)
    (size : ∀ r, (A r).card ≤ d) (S : Finset R) :
    ∃ U ⊆ S, S.card ≤ (2*d-1)*U.card ∧ ∀ i ∈ U, ∀ j ∈ U, j ∈ A i → j = i := by
  induction S using strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · let B := fun r => S.filter (fun i => r ∈ A i)
      have bound : ∑ i ∈ S, (B i).card ≤ ∑ _i ∈ S, d := by
        simp only [B,card_filter]
        rw [sum_comm]
        apply sum_le_sum
        intro i _
        rw [← card_filter]
        exact (card_le_card (show S.filter (fun j => j ∈ A i) ⊆ A i from
          fun j hj => (mem_filter.mp hj).2)).trans (size i)
      obtain ⟨r,hr,hb⟩ := exists_le_of_sum_le h bound
      let D := (A r ∪ B r) ∩ S
      have hd : D ⊆ S := inter_subset_right
      have hrD : r ∈ D := mem_inter.mpr ⟨mem_union_left _ (self r),hr⟩
      have hd' : D.card ≤ 2*d-1 := by
        have one : 1 ≤ (A r ∩ B r).card :=
          card_pos.mpr ⟨r,mem_inter.mpr ⟨self r,mem_filter.mpr ⟨hr,self r⟩⟩⟩
        have h₁ := card_union_add_card_inter (A r) (B r)
        have h₂ := card_le_card (show D ⊆ A r ∪ B r from inter_subset_left)
        have h₃ := size r
        omega
      obtain ⟨U,hu,uc,ok⟩ := ih _ (sdiff_ssubset hd ⟨r,hrD⟩)
      have nr : r ∉ U := fun m => (mem_sdiff.mp (hu m)).2 hrD
      refine ⟨insert r U,insert_subset hr (hu.trans sdiff_subset),?_,?_⟩
      · rw [card_insert_of_notMem nr,Nat.mul_add,mul_one]
        have := card_sdiff_add_card_eq_card hd
        omega
      intro i hi j hj he
      rcases mem_insert.mp hi with rfl|hiU <;> rcases mem_insert.mp hj with rfl|hjU
      · rfl
      · obtain ⟨hj,hj'⟩ := mem_sdiff.mp (hu hjU)
        exact (hj' (mem_inter.mpr ⟨mem_union_left _ he,hj⟩)).elim
      · obtain ⟨hi,hi'⟩ := mem_sdiff.mp (hu hiU)
        exact (hi' (mem_inter.mpr ⟨mem_union_right _ (mem_filter.mpr ⟨hi,he⟩),hi⟩)).elim
      exact ok i hiU j hjU he
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅,Subset.refl _,by simp,by simp⟩

/-- The local metric and disjointness requirements of B.8. -/
structure Ownership (E : Edges V) (X : I → V) (Y : J → V) (x : R → I) (y : R → J)
    (L g : ℕ) (B : R → Edges V) : Prop where
  clean : Clean E
  sep : Separated E X Y L
  disjoint : ∀ i j e, e ∈ B i → e ∈ B j → i = j
  path : ∀ r, Walk E one (X (x r)) (Y (y r)) L
  gap : ∀ r, Far (E \ B r) (X (x r)) (Y (y r)) (L+g)

omit [DecidableEq V] [DecidableEq R] in
theorem pruning_iff (B : R → Edges V) (b : R → Bool) (e : V × V) :
    e ∈ pruning E B b ↔ e ∈ E ∧ ∀ i, e ∈ B i → b i = true := by
  classical
  exact mem_filter

variable [Fintype R] {X : I → V} {Y : J → V} {x : R → I} {y : R → J}
  {B : R → Edges V}

def owners (B : R → Edges V) (H : Edges V) :=
  H.biUnion fun e => univ.filter fun i => e ∈ B i

theorem owners_card (h : Ownership E X Y x y L g B) (H : Edges V) :
    (owners B H).card ≤ H.card := by
  unfold owners
  apply (card_biUnion_le).trans
  calc
    _ ≤ ∑ _e ∈ H, 1 := sum_le_sum fun e _ => card_le_one.mpr fun i hi j hj =>
      h.disjoint i j e (mem_filter.mp hi).2 (mem_filter.mp hj).2
    _ = _ := by simp

theorem owners_mem {H : Edges V} {r : R} :
    r ∈ owners B H ↔ ∃ e ∈ H, e ∈ B r := by simp [owners]

theorem thin_code (h : Ownership E X Y x y L g B) (hg : 0 < g) :
    ∃ U : Finset R, Fintype.card R ≤ (2*L-1)*U.card ∧
      Code (pruning E (fun r : U => B r.val)) X Y
        (fun r => x r.val) (fun r => y r.val) L g := by
  choose H sub bound p using fun r => support_walk (h.path r)
  have self (r : R) : r ∈ owners B (H r) := by
    by_contra hn
    have incl : H r ⊆ E \ B r :=
      fun e he => mem_sdiff.mpr ⟨sub r he,fun m => hn (owners_mem.mpr ⟨e,he,m⟩)⟩
    have := h.gap r _ ((p r).mono incl)
    omega
  obtain ⟨U,_,sz,ok⟩ := thin (fun r => owners B (H r)) L self
    (fun r => (owners_card h _).trans (bound r)) univ
  refine ⟨U,by simpa using sz,owned_code _ _ _ _ _ _ _ _ h.clean h.sep ?_ (fun r => h.gap r.val)⟩
  intro r
  apply (p r.val).mono
  intro e he
  rw [pruning_iff]
  refine ⟨sub r.val he,?_⟩
  intro i hi
  exact decide_eq_true (Subtype.ext (ok r.val r.property i.val i.property
    (owners_mem.mpr ⟨e,he,hi⟩)))
end VeryFaulty.Unit
