import LoopPrefix
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Loops
open Calibrated GraphRegularity.Dynamic
variable {V : Type} [Fintype V] {A : Mat V}

def active (A : Mat V) := univ.filter fun i => ∃ j, A (i,j) = 1

theorem few (h : Binary A) : ((active A).card:ℝ) ≤ 2 * m A := by
  rw [m,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),total,Fintype.sum_prod_type]
  calc
    _ = ∑ i ∈ active A, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ active A, ∑ j, A (i,j) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
      exact hj.ge.trans (single_le_sum (f := fun x => A (i,x)) (fun x _ => h.nn _) (mem_univ j))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sum_nonneg fun _ _ => h.nn _)

theorem on_active (h : Binary A) {S T : Finset V}
    (he : ∀ i ∈ active A, i ∈ S ↔ i ∈ T) : Dynamic.score A S = Dynamic.score A T := by
  apply sum_congr rfl
  rintro ⟨i,j⟩ _
  rcases h.2 (i,j) with a|a
  · simp [a]
  have hi : i ∈ active A := mem_filter.mpr ⟨mem_univ _,j,a⟩
  have hj : j ∈ active A := mem_filter.mpr ⟨mem_univ _,i,(h.1 (i,j)).trans a⟩
  simp [cutOf,inside,he i hi,he j hj]

def pad (A : Mat V) (S : Finset V) (k : ℕ) :=
  if h : k ≤ (active A)ᶜ.card then S ∪ (exists_subset_card_eq h).choose else S

def pool (A : Mat V) := (active A).powerset.biUnion fun S =>
  (range (Fintype.card V + 1)).image (pad A S)

theorem pad_ok (h : Binary A) (S : Finset V) :
    ∃ T ∈ pool A, T.card = S.card ∧ Dynamic.score A T = Dynamic.score A S := by
  let U := active A
  let k := (S \ U).card
  have hk : k ≤ Uᶜ.card := card_le_card (by
    intro i hi
    exact mem_compl.mpr (mem_sdiff.mp hi).2)
  have hu : k ≤ Fintype.card V := hk.trans (card_le_univ _)
  refine ⟨pad A (S ∩ U) k,mem_biUnion.mpr ⟨S ∩ U,mem_powerset.mpr inter_subset_right,
    mem_image.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le hu),rfl⟩⟩,?_⟩
  unfold pad
  rw [dite_eq_left hk]
  obtain ⟨hz,sz⟩ := (exists_subset_card_eq hk).choose_spec
  have dis : Disjoint (S ∩ U) (exists_subset_card_eq hk).choose :=
    disjoint_left.mpr fun _ hi hi' => (mem_compl.mp (hz hi')) (mem_inter.mp hi).2
  refine ⟨by rw [card_union_of_disjoint dis,sz]; exact card_inter_add_card_sdiff S U,?_⟩
  apply on_active h
  intro i hi
  have notin : i ∉ (exists_subset_card_eq hk).choose := fun hx => (mem_compl.mp (hz hx)) hi
  simp [hi,notin,U]

theorem size (A : Mat V) : (pool A).card ≤ 2^(active A).card * (Fintype.card V + 1) := by
  apply card_biUnion_le.trans
  apply le_trans (b := ∑ _ ∈ (active A).powerset, (Fintype.card V + 1))
  · exact sum_le_sum fun _ _ => card_image_le.trans_eq (card_range _)
  · simp

theorem exact_support (h : Binary A) (ok : ℕ → Prop) (b : Bool)
    (S : Finset V) (hs : ok S.card) :
    let T := bestSide A (pool A) ok b
    ok T.card ∧ signed b (Dynamic.score A S) ≤ signed b (Dynamic.score A T) := by
  obtain ⟨R,hr,hc,he⟩ := pad_ok h S
  let U := (pool A).filter fun X => ok X.card
  have hm : R ∈ U := mem_filter.mpr ⟨hr,hc.symm ▸ hs⟩
  have hn : U.Nonempty := ⟨R,hm⟩
  have hb := (U.exists_max_image (fun X => signed b (Dynamic.score A X)) hn).choose_spec
  unfold bestSide
  dsimp only
  rw [dite_eq_left hn,← he]
  exact ⟨(mem_filter.mp hb.1).2,hb.2 _ hm⟩

end GraphRegularity.Loops
