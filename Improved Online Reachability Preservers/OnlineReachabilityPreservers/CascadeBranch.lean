import OnlineReachabilityPreservers.DiamondPred
import OnlineReachabilityPreservers.SpanSplit

/-! A forward tree of depth three. The rows in a fan are distinct
original paths, even when the incidences are counted in split paths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cascade
open Detour Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p D L : ℕ} {J : Type*} [Fintype J] [LinearOrder J]

def Fan (E : Fin p → Fin n → Fin n → Prop) (D L : ℕ) (P : Fin n → Prop) (x : Fin n) :=
  ∀ i : Fin p, ∃ g : Fin D ↪ Fin p, ∀ d, i ≠ g d ∧
    ∃ f : Fin L ↪ Fin n, ∀ l, E (g d) x (f l) ∧ P (f l)

theorem advance (pieces : J → List (Fin n)) (ss : ∀ i, (pieces i).Nodup)
    (parent : J → Fin p)
    (dis : ∀ ⦃i j x⦄, parent i = parent j → x ∈ pieces i → x ∈ pieces j → i = j)
    (E : Fin p → Fin n → Fin n → Prop)
    (leg : ∀ ⦃j x y⦄, Before pieces j x y → E (parent j) x y)
    (P : Fin n → Prop) (all : ∀ i x, x ∈ pieces i → P x) (D L : ℕ) :
    ∃ next : J → List (Fin n), (∀ i, (next i).Sublist (pieces i)) ∧
      (∑ i, (pieces i).length) ≤ (∑ i, (next i).length) + Fintype.card J*L + n*D ∧
      ∀ j x, x ∈ next j → Fan E D L P x := by
  classical
  let pre (i : J) := (pieces i).take ((pieces i).length-L)
  have sub (i) : (pre i).Sublist (pieces i) := List.take_sublist ..
  have charge : (∑ i, (pieces i).length) ≤ (∑ i, (pre i).length) + Fintype.card J*L := by
    have one (i : J) (_ : i ∈ univ) : (pieces i).length ≤ (pre i).length + L := by
      simp only [pre,List.length_take]; omega
    simpa [sum_add_distrib] using sum_le_sum one
  let choices (x : Fin n) := univ.filter fun i => x ∈ pre i
  let low (x : Fin n) := if (choices x).card ≤ D then
    (choices x).image (fun i => (i,x)) else ∅
  let mask := univ.biUnion low
  have pay : mask.card ≤ n*D := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (g := fun _ => D) ?_).trans (by simp)
    intro x _
    unfold low
    split
    · exact card_image_le.trans (by assumption)
    simp
  have count := erasePieceIncidences_mass_add_loss (fun i => (sub i).nodup (ss i)) univ mask
  have cost := (card_le_card (inter_subset_right (s₁ := pieceIncidences pre univ) (s₂ := mask))).trans pay
  refine ⟨erasePieceIncidences pre mask,fun i =>
    (erasePieceIncidences_sublist pre mask i).trans (sub i),by omega,?_⟩
  intro j x mem i
  obtain ⟨on,off⟩ := mem_erasePieceIncidences.mp mem
  have big : D < (choices x).card := by
    by_contra! small
    apply off
    refine mem_biUnion.mpr ⟨x,mem_univ _,?_⟩
    simp only [low,small,↓reduceIte]
    exact mem_image_of_mem _ (show j ∈ choices x from mem_filter.mpr ⟨mem_univ _,on⟩)
  have use {b} (m : b ∈ choices x) : x ∈ pieces b := (sub b).subset (mem_filter.mp m).2
  have inj : Set.InjOn parent (choices x : Set J) :=
    fun _ left _ right e => dis e (use left) (use right)
  let A := (choices x).image parent
  have size : D ≤ (A.erase i).card := by
    have more : D < A.card := by unfold A; rwa [card_image_of_injOn inj]
    have diff := card_le_card (show A ⊆ insert i (A.erase i) from fun b hb =>
      mem_insert.mpr (or_iff_not_imp_left.mpr fun h => mem_erase.mpr ⟨h,hb⟩))
    have := card_insert_le i (A.erase i)
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin D) (β := ↥(A.erase i)) (by simpa only [Fintype.card_fin,Fintype.card_coe] using size)
  refine ⟨g.trans (Function.Embedding.subtype _),fun d => ?_⟩
  obtain ⟨ne,valid⟩ := mem_erase.mp (g d).property
  obtain ⟨b,hb,eq⟩ := mem_image.mp valid
  have start := use hb
  have index := (List.mem_take_iff_idxOf_lt start).mp (mem_filter.mp hb).2
  obtain ⟨f,hf⟩ := interval_embedding (S := L) (pieces b) (ss b)
    (a := (pieces b).idxOf x + 1) (by omega)
  refine ⟨Ne.symm ne,f,fun l => ⟨?_,all b _ (hf l).1⟩⟩
  change E (g d).val x (f l)
  rw [← eq]
  exact leg ⟨start,(hf l).1,by rw [(hf l).2]; omega⟩

end OnlineReachabilityPreservers.Cascade
