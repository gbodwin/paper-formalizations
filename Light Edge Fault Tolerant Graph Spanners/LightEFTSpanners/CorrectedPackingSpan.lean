import LightEFTSpanners.CorrectedCompactOptimizer

/-! The graphic matroid on a fixed set of edge identifiers. Parallel
edges and loops are allowed. The span test uses only endpoint cuts. -/
namespace LightEFTSpanners.Pack
open Finset HalfSupport
variable {V E : Type*}

abbrev Net (V E : Type*) := E → V × V
def Across (G : Net V E) (e : E) (S : Finset V) := Cross S (G e).1 (G e).2

def Spans (G : Net V E) (T : Finset E) (e : E) : Prop :=
  ∀ S, Across G e S → ∃ f ∈ T, Across G f S

variable {G : Net V E} {T U W : Finset E} {e f : E}

theorem mem_spans (h : e ∈ T) : Spans G T e := fun _ hc => ⟨e,h,hc⟩

theorem Spans.mono (h : Spans G T e) (ht : T ⊆ U) : Spans G U e := by
  intro S hs
  obtain ⟨f,hf,hc⟩ := h S hs
  exact ⟨f,ht hf,hc⟩

theorem Spans.trans (h : Spans G T e) (ht : ∀ f ∈ T, Spans G U f) : Spans G U e := by
  intro S hs
  obtain ⟨f,hf,hc⟩ := h S hs
  exact ht f hf S hc

theorem fails_span (h : ¬ Spans G T e) :
    ∃ S, Across G e S ∧ ∀ f ∈ T, ¬ Across G f S := by
  unfold Spans at h
  push Not at h
  exact h

variable [DecidableEq E]

theorem spans_exchange (h : Spans G (insert f T) e) (hn : ¬ Spans G T e) :
    Spans G (insert e T) f := by
  classical
  obtain ⟨S,hs,hS⟩ := fails_span hn
  have hsf : Across G f S := by
    obtain ⟨g,hg,hc⟩ := h S hs
    rcases mem_insert.mp hg with rfl | hm
    · exact hc
    · exact False.elim (hS _ hm hc)
  by_contra hnot
  obtain ⟨R,hr,hR⟩ := fails_span hnot
  let D := (S \ R) ∪ (R \ S)
  have xor (i : E) : Across G i D ↔ (Across G i S ↔ ¬ Across G i R) := by
    simp only [D,Across,Cross,mem_union,mem_sdiff]
    grind
  have her := hR _ (mem_insert_self ..)
  have hed : Across G e D := (xor _).mpr (iff_of_true hs her)
  obtain ⟨g,hg,hc⟩ := h D hed
  have hiff := (xor _).mp hc
  rcases mem_insert.mp hg with rfl | hm
  · exact hiff.mp hsf hr
  · exact hS _ hm (hiff.mpr (hR _ (mem_insert_of_mem hm)))

def Forest (G : Net V E) (T : Finset E) := ∀ e ∈ T, ¬ Spans G (T.erase e) e

theorem empty_forest (G : Net V E) : Forest G ∅ := by simp [Forest]

theorem Forest.subset (h : Forest G U) (hs : T ⊆ U) : Forest G T :=
  fun e he hn => h e (hs he) (hn.mono (erase_subset_erase e hs))

theorem Forest.grow (h : Forest G T) (hn : ¬ Spans G T e) : Forest G (insert e T) := by
  intro f hf hs
  rcases mem_insert.mp hf with rfl | hm
  · exact hn (hs.mono (by simpa using erase_subset f T))
  · have hle : (insert e T).erase f ⊆ insert e (T.erase f) := by
      intro g hg
      obtain ⟨hne,hg'⟩ := mem_erase.mp hg
      exact mem_insert.mpr ((mem_insert.mp hg').imp_right fun u => mem_erase.mpr ⟨hne,u⟩)
    exact hn ((spans_exchange (hs.mono hle) (h _ hm)).mono (by simp [hm]))

/-- If the high edges fail to span e, but the full forest spans it,
a lower edge can be exchanged for e without shrinking the span. -/
theorem pivot (h : Forest G T) (hs : Spans G T e) (hn : ¬ Spans G U e) :
    ∃ f ∈ T, f ∉ U ∧ ¬ Spans G (T.erase f) e := by
  classical
  let C := T.powerset.filter (fun D => Spans G D e)
  obtain ⟨D,hd,hmin⟩ := exists_min_image C card
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hs⟩⟩
  obtain ⟨hdt,he⟩ := mem_filter.mp hd
  have hdT := mem_powerset.mp hdt
  have hh : ¬ D ⊆ U := fun h => hn (he.mono h)
  obtain ⟨f,hf,hf'⟩ := not_subset.mp hh
  have hd' : ¬ Spans G (D.erase f) e := by
    intro hg
    exact not_lt_of_ge (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans hdT),hg⟩)) (card_erase_lt_of_mem hf)
  have hh' : Spans G (insert e (D.erase f)) f :=
    spans_exchange (by rwa [insert_erase hf]) hd'
  have htf := hdT hf
  refine ⟨f,htf,hf',?_⟩
  intro hc
  apply h f htf
  refine hh'.trans fun g hg => ?_
  rcases mem_insert.mp hg with rfl | hm
  · exact hc
  · exact mem_spans (erase_subset_erase _ hdT hm)

end LightEFTSpanners.Pack
