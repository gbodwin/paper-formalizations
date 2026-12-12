import LightEFTSpanners.CorrectedPackingDescent

/-! Prune the projected key list to a forest. A rejected edge already
has its endpoints connected. Every original connection survives. -/
namespace LightEFTSpanners.Pack
open Finset
variable {E V : Type*} [DecidableEq E]

def prune (can : Test E) (es : List E) : Finset E :=
  es.foldr (fun e T => if can T e then T else insert e T) ∅

theorem prune_spec {G : Net V E} {can : Test E} (hc : Tests G can) (es : List E) :
    Forest G (prune can es) ∧ (∀ e ∈ prune can es, e ∈ es) ∧
      ∀ e ∈ es, Spans G (prune can es) e := by
  induction es with
  | nil => exact ⟨empty_forest _,by simp [prune]⟩
  | cons e es ih =>
    let T := prune can es
    have he : prune can (e::es) = if can T e then T else insert e T := rfl
    rw [he]
    split
    · rename_i h
      refine ⟨ih.1,fun f hf => List.mem_cons_of_mem _ (ih.2.1 f hf),?_⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hm
      · exact (hc _ _).mp h
      · exact ih.2.2 f hm
    · rename_i h
      refine ⟨ih.1.grow (mt (hc _ _).mpr h),?_,?_⟩
      · intro f hf
        rcases mem_insert.mp hf with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih.2.1 f hm)
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hm
        · exact mem_spans (mem_insert_self ..)
        · exact (ih.2.2 f hm).mono (subset_insert _ _)

end LightEFTSpanners.Pack
