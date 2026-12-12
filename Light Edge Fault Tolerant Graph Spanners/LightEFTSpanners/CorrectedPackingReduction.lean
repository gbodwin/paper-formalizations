import LightEFTSpanners.CorrectedSplitRestore

/-! Select a contracting block or find a valid splice by scanning
vertex and edge triples. Either operation decreases the number of
active edge identities, and supplies an executable coloring lift. -/
namespace LightEFTSpanners.Pack
open Finset
variable {n k : ℕ} {E : Type*} [DecidableEq E]

abbrev Triple (n : ℕ) (E : Type*) := Fin n × E × E

def splits (n : ℕ) (es : List E) : List (Triple n E) :=
  (List.finRange n) ×ˢ (es ×ˢ es)

omit [DecidableEq E] in
theorem splits_length (n : ℕ) (es : List E) :
    (splits n es).length = n*(es.length*es.length) := by
  simp [splits,List.length_product]

def works (G : Net (Fin n) E) (D : Finset E) (k : ℕ) (t : Triple n E) :=
  let L := incident G D t.1
  decide (t.2.1 ∈ L ∧ t.2.2 ∈ L ∧ t.2.1 ≠ t.2.2) && safeTest G D k t.1 t.2.1 t.2.2

structure Reduction (n : ℕ) (E : Type*) (k : ℕ) where
  net : Net (Fin n) E
  edges : Finset E
  lift : Colors E k → Colors E k

def Smaller (G : Net (Fin n) E) (D : Finset E) (s : Reduction n E k) :=
  s.edges ⊆ D ∧ s.edges.card < D.card ∧ EvenNet s.net s.edges ∧
  ∀ A, Connects s.net s.edges A → Connects G D (s.lift A)

def doSplit (G : Net (Fin n) E) (D : Finset E) (es : List E) (k : ℕ) : Reduction n E k :=
  match (splits n es).find? (works G D k) with
  | some (z,i,j) => ⟨splice G z i j,D.erase j,restore i j⟩
  | none => ⟨G,D,id⟩

def reduce (G : Net (Fin n) E) (D : Finset E) (es : List E) (k : ℕ) : Reduction n E k :=
  let p := paint D es (canSpan G) k
  let B := block D p
  if B.Nonempty then ⟨contract G B,D \ B,combine (inside p B)⟩
  else doSplit G D es k

variable {G : Net (Fin n) E} {D : Finset E} {es : List E}

theorem doSplit_spec (h : EvenNet G D) (hes : ∀ e ∈ D, e ∈ es)
    (hl : ∃ z, 0 < (incident G D z).card ∧ (incident G D z).card < 2*k) :
    Smaller G D (doSplit G D es k) := by
  unfold doSplit
  cases ht : (splits n es).find? (works G D k) with
  | none =>
    obtain ⟨z,hp,hl⟩ := hl
    obtain ⟨i,hi⟩ := card_pos.mp hp
    obtain ⟨j,hj,hn,hs⟩ := safe_partner h hl hi
    have hm : (z,i,j) ∈ splits n es :=
      List.mem_product.mpr ⟨by simp,List.mem_product.mpr
        ⟨hes i (mem_filter.mp hi).1,hes j (mem_filter.mp hj).1⟩⟩
    exact False.elim (List.find?_eq_none.mp ht _ hm
      (by simp [works,hi,hj,hn,safeTest_spec,hs]))
  | some t =>
    obtain ⟨z,i,j⟩ := t
    have hh := List.find?_some ht
    simp only [works,Bool.and_eq_true,decide_eq_true_eq,safeTest_spec] at hh
    obtain ⟨⟨hi,hj,hn⟩,hs⟩ := hh
    exact ⟨erase_subset _ _,card_erase_lt_of_mem (mem_filter.mp hj).1,
      h.splice_even hi hj hn,fun _ => restore_spec hi hj hs⟩

theorem reduce_spec (h : EvenNet G D) (hes : ∀ e ∈ D, e ∈ es)
    (hd : D.Nonempty) (hk : 0 < k) : Smaller G D (reduce G D es k) := by
  let p := paint D es (canSpan G) k
  let B := block D p
  have hp := (paint_spec (canSpan_spec G) hes k).1
  have hsub : B ⊆ D := filter_subset _ _
  unfold reduce
  dsimp only
  split
  · rename_i hb
    have hlt : (D \ B).card < D.card := by
      obtain ⟨e,he⟩ := hb
      exact card_lt_card (ssubset_iff_of_subset sdiff_subset |>.mpr
        ⟨e,hsub he,fun hh => (mem_sdiff.mp hh).2 he⟩)
    exact ⟨sdiff_subset,hlt,h.contract_even B,fun _ => combine_spec hsub (block_common hp)⟩
  · rename_i hb
    exact doSplit_spec h hes ((block_or_low (canSpan_spec G) hes hd hk).resolve_left
      (fun hh => hb hh.1))

end LightEFTSpanners.Pack
