import OnlineReachabilityPreservers.DiamondPred
import OnlineReachabilityPreservers.SpanSplit

/-! A forward tree of depth three. The rows in a fan are distinct
original paths. The next path must precede the current one. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.OrderedExpansion
open Detour Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p D L : ℕ} {J : Type*} [Fintype J] [LinearOrder J]

def Fan (E : Fin p → Fin n → Fin n → Prop) (D L : ℕ) (P : Fin p → Fin n → Prop) (i : Fin p) (x : Fin n) :=
  ∃ g : Fin D ↪ Fin p, ∀ d, g d < i ∧
    ∃ f : Fin L ↪ Fin n, ∀ l, E (g d) x (f l) ∧ P (g d) (f l)

theorem advance (pieces : J → List (Fin n)) (ss : ∀ i, (pieces i).Nodup)
    (parent : J → Fin p) (mono : Monotone parent)
    (dis : ∀ ⦃i j x⦄, parent i = parent j → x ∈ pieces i → x ∈ pieces j → i = j)
    (E : Fin p → Fin n → Fin n → Prop)
    (leg : ∀ ⦃j x y⦄, Before pieces j x y → E (parent j) x y)
    (P : Fin p → Fin n → Prop) (all : ∀ i x, x ∈ pieces i → P (parent i) x) (D L : ℕ) :
    ∃ next : J → List (Fin n), (∀ i, (next i).Sublist (pieces i)) ∧
      (∑ i, (pieces i).length) ≤ (∑ i, (next i).length) + Fintype.card J*L + n*D ∧
      ∀ j x, x ∈ next j → Fan E D L P (parent j) x := by
  classical
  let pre (i : J) := (pieces i).take ((pieces i).length-L)
  have sub (i) : (pre i).Sublist (pieces i) := List.take_sublist ..
  have charge : (∑ i, (pieces i).length) ≤ (∑ i, (pre i).length) + Fintype.card J*L := by
    have one (i : J) (_ : i ∈ univ) : (pieces i).length ≤ (pre i).length + L := by
      simp only [pre,List.length_take]; omega
    simpa [sum_add_distrib] using sum_le_sum one
  let choices (x : Fin n) := univ.filter fun i => x ∈ pre i
  let few (x : Fin n) := (choices x).filter fun j => (predecessors (choices x) j).card < D
  let low (x : Fin n) := (few x).image fun i => (i,x)
  let mask := univ.biUnion low
  have pay : mask.card ≤ n*D := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (g := fun _ => D) ?_).trans (by simp)
    intro x _
    refine card_image_le.trans ((le_trans ?_ (card_range D).le) : (few x).card ≤ D)
    exact card_le_card_of_injOn (fun j => (predecessors (choices x) j).card)
      (fun _ m => mem_range.mpr (mem_filter.mp m).2)
      (fun _ ha _ hb eq => predecessor_count_injective _ (mem_filter.mp ha).1 (mem_filter.mp hb).1 eq)
  have count := erasePieceIncidences_mass_add_loss (fun i => (sub i).nodup (ss i)) univ mask
  have cost := (card_le_card (inter_subset_right (s₁ := pieceIncidences pre univ) (s₂ := mask))).trans pay
  refine ⟨erasePieceIncidences pre mask,fun i =>
    (erasePieceIncidences_sublist pre mask i).trans (sub i),by omega,?_⟩
  intro j x mem
  obtain ⟨on,off⟩ := mem_erasePieceIncidences.mp mem
  let A := predecessors (choices x) j
  have size : D ≤ A.card := by
    by_contra! small
    apply off
    have here : j ∈ choices x := mem_filter.mpr ⟨mem_univ _,on⟩
    exact mem_biUnion.mpr ⟨x,mem_univ _,mem_image_of_mem _ (show j ∈ few x from mem_filter.mpr ⟨here,small⟩)⟩
  have use {b} (m : b ∈ choices x) : x ∈ pieces b := (sub b).subset (mem_filter.mp m).2
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin D) (β := ↥A) (by simpa only [Fintype.card_fin,Fintype.card_coe] using size)
  have get (d) : (g d).val ∈ choices x ∧ (g d).val < j := mem_filter.mp (g d).property
  let row : Fin D ↪ Fin p := ⟨fun d => parent (g d).val,fun a b eq =>
    g.injective (Subtype.ext (dis eq (use (get a).1) (use (get b).1)))⟩
  refine ⟨row,fun d => ?_⟩
  obtain ⟨hb,lt⟩ := get d
  let b := (g d).val
  change b ∈ choices x at hb
  have ne : parent b ≠ parent j := fun eq => lt.ne (dis eq (use hb) ((sub j).subset on))
  have start := use hb
  have index := (List.mem_take_iff_idxOf_lt start).mp (mem_filter.mp hb).2
  obtain ⟨f,hf⟩ := interval_embedding (S := L) (pieces b) (ss b)
    (a := (pieces b).idxOf x + 1) (by omega)
  refine ⟨(mono lt.le).lt_of_ne ne,f,fun l => ⟨?_,all b _ (hf l).1⟩⟩
  change E (parent b) x (f l)
  exact leg ⟨start,(hf l).1,by rw [(hf l).2]; omega⟩

end OnlineReachabilityPreservers.OrderedExpansion
