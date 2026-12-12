import OnlineReachabilityPreservers.ArcRecover

/-! Choose starts and later rows with long suffixes. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Arc
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {V : Type*} [LinearOrder V] {p S D L : ℕ} {rows : Fin p → List V}
  {i : Fin p} {x y : V}

def wide (rows : Fin p → List V) (L : ℕ) (y : V) :=
  univ.filter fun i => y ∈ (rows i).take ((rows i).length-L)

def later (rows : Fin p → List V) (L : ℕ) (i : Fin p) (y : V) :=
  (wide rows L y).filter fun j => i < j

theorem interval (s : List (V)) (ss : s.Nodup) {a : ℕ} (fit : a+S ≤ s.length) :
    ∃ f : Fin S ↪ V, ∀ t, f t ∈ s ∧ s.idxOf (f t) = a+t.val := by
  let g (t : Fin S) := s.get ⟨a+t.val,by omega⟩
  have eq (t : Fin S) : s.idxOf (g t) = a+t.val := by
    unfold g
    exact ss.idxOf_getElem (a+t.val) (by omega)
  exact ⟨⟨g,fun x y e => Fin.ext (Nat.add_left_cancel
    ((eq x).symm.trans ((congrArg s.idxOf e).trans (eq y))))⟩,fun t => ⟨List.get_mem ..,eq t⟩⟩

theorem starts (ss : (rows i).Nodup) (xy : Before rows i x y)
    (gap : (rows i).idxOf x + S ≤ (rows i).idxOf y) :
    ∃ g : Fin S ↪ V, ∀ t, Before rows i (g t) y ∧ (x = g t ∨ Before rows i x (g t)) := by
  obtain ⟨g,h⟩ := interval _ ss (gap.trans (List.idxOf_le_length ..))
  refine ⟨g,fun t => ?_⟩
  obtain ⟨m,e⟩ := h t
  refine ⟨⟨m,xy.2.1,by omega⟩,?_⟩
  by_cases eq : x = g t
  · exact .inl eq
  have := mt (List.idxOf_inj xy.1).mp eq
  exact .inr ⟨xy.1,m,by omega⟩

theorem choose (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (big : D+3 ≤ (later rows L i y).card) (B : Finset (Fin p)) (cost : B.card ≤ 2) :
    ∃ g : Fin D ↪ Fin p, ∀ k, g k ∉ B ∧ i < g k ∧ Clear rows i (g k) y ∧
      ∃ u : Fin L ↪ V, ∀ l, Before rows (g k) y (u l) := by
  obtain ⟨E,small,ok⟩ := exception free i y
  let A := later rows L i y \ (B ∪ E)
  have size : D ≤ A.card := by
    have b : (later rows L i y).card ≤ A.card+(B ∪ E).card := card_le_card_sdiff_add_card
    have := card_union_le B E
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin D) (β := ↥A) (by simpa using size)
  refine ⟨f.trans (Function.Embedding.subtype _),fun k => ?_⟩
  obtain ⟨m,out⟩ := mem_sdiff.mp (f k).property
  simp only [mem_union,not_or] at out
  obtain ⟨good,lt⟩ := mem_filter.mp m
  let j := (f k).val
  have hit : y ∈ (rows j).take ((rows j).length-L) := (mem_filter.mp good).2
  have mem : y ∈ rows j := List.mem_of_mem_take hit
  have bound := (List.mem_take_iff_idxOf_lt mem).mp hit
  obtain ⟨u,e⟩ := interval (S := L) (rows j) (ss _)
    (a := (rows j).idxOf y + 1) (by omega)
  exact ⟨out.1,lt,ok j lt out.2,u,fun l => ⟨mem,(e l).1,show (rows j).idxOf y <
    (rows j).idxOf (u l) by rw [(e l).2]; omega⟩⟩

end OnlineReachabilityPreservers.Detour.Arc
